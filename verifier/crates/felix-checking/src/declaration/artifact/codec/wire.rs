use super::*;

#[derive(Default)]
pub(super) struct Encoder {
    pub(super) bytes: Vec<u8>,
    pub(super) stream_limit: Option<u64>,
    pub(super) slots: Option<HashMap<u32, u32>>,
    pub(super) terms: HashMap<*const CanonicalTerm<GlobalId>, (usize, u64)>,
    pub(super) last_term_height: u64,
    pub(super) depth: u64,
    pub(super) failure: Option<ModuleArtifactCodecError>,
}

pub(super) struct Decoder<'a> {
    pub(super) bytes: &'a [u8],
    pub(super) position: usize,
    pub(super) budget: DecoderBudget,
    pub(super) depth: u64,
    pub(super) terms: Vec<(CanonicalTerm<GlobalId>, u64)>,
    pub(super) last_term_height: u64,
    pub(super) typing: GlobalTyping<GlobalId>,
    pub(super) imports: Option<verified::Imports<'a>>,
    pub(super) imported_objects: HashMap<GlobalId, &'a GlobalObjectInfo>,
    pub(super) local_objects: BTreeMap<GlobalId, GlobalObjectInfo>,
    pub(super) references: BTreeSet<GlobalId>,
    pub(super) owner: u32,
}

pub(super) trait Wire: Sized {
    fn put(&self, out: &mut Encoder);
    fn get(input: &mut Decoder<'_>) -> Result<Self>;
}

impl Encoder {
    fn encode_owner(&mut self, owner: u32) -> u32 {
        match &self.slots {
            Some(slots) if owner != BUILTIN_MODULE_ID => {
                slots.get(&owner).copied().unwrap_or_else(|| {
                    self.failure = Some(invalid("owner is not in the import closure"));
                    0
                })
            }
            _ => owner,
        }
    }

    pub(super) fn write<T: Wire>(&mut self, value: &T) {
        if self.failure.is_some() {
            return;
        }
        let limits = DecoderLimits::standard();
        if self.depth >= limits.maximum_depth {
            self.failure = Some(invalid("artifact encoding exceeds cache nesting limit"));
            return;
        }
        self.depth += 1;
        value.put(self);
        self.depth -= 1;
        if self.bytes.len() as u128
            > u128::from(self.stream_limit.unwrap_or(limits.maximum_input_bytes))
        {
            self.failure = Some(invalid("artifact encoding exceeds cache size limit"));
        }
    }
}

impl<'a> Decoder<'a> {
    fn decode_owner(&self, slot: u32) -> Result<u32> {
        match &self.imports {
            Some(imports) if slot as usize == imports.slots.len() => Ok(self.owner),
            Some(imports) if slot != BUILTIN_MODULE_ID => imports
                .slots
                .get(slot as usize)
                .map(|a| a.owner)
                .ok_or_else(|| invalid("unknown import slot")),
            _ => Ok(slot),
        }
    }

    pub(super) fn read<T: Wire>(&mut self) -> Result<T> {
        self.budget.charge_nodes(1)?;
        let saved = self.budget.enter_nesting()?;
        self.depth = saved + 1;
        let result = T::get(self);
        self.budget.restore_nesting(saved);
        self.depth = saved;
        result
    }

    pub(super) fn take(&mut self, count: usize) -> Result<&'a [u8]> {
        let end = self
            .position
            .checked_add(count)
            .ok_or_else(|| invalid("length overflow"))?;
        let bytes = self
            .bytes
            .get(self.position..end)
            .ok_or_else(|| invalid("truncated artifact"))?;
        self.position = end;
        Ok(bytes)
    }

    pub(super) fn width(&mut self) -> Result<usize> {
        let count = self.read::<u64>()?;
        self.budget.admit_list_width(count.into())?;
        self.budget.charge_elements(count.into())?;
        usize::try_from(count).map_err(|_| invalid("list length does not fit this platform"))
    }

    pub(super) fn checked(
        &mut self,
        context: &CoreContext,
        expected: &CoreType,
        term: &CanonicalTerm<GlobalId>,
    ) -> Result<ScopedCheckedCore<GlobalId>> {
        let remaining = self.budget.limits().maximum_nodes - self.budget.usage().used_nodes;
        let (result, after) =
            counted_check_scoped_canonical_core(&self.typing, remaining, context, term);
        self.budget.charge_nodes(remaining - after)?;
        let checked =
            result.map_err(|err| invalid(format!("cached term admission failed: {err:?}")))?;
        if checked.core_type() != expected {
            return Err(invalid("cached term type changed"));
        }
        Ok(checked)
    }

    pub(super) fn local_owner(&self, owner: u32) -> Result<()> {
        if owner == self.owner || owner == BUILTIN_MODULE_ID {
            Ok(())
        } else {
            Err(invalid("artifact contains another module's export"))
        }
    }

    #[inline]
    pub(super) fn lookup_object(&self, id: &GlobalId) -> Option<&GlobalObjectInfo> {
        self.local_objects
            .get(id)
            .or_else(|| self.imported_objects.get(id).copied())
            .or_else(|| self.imports.as_ref()?.lookup(id))
    }

    #[inline]
    pub(super) fn contains_object(&self, id: &GlobalId) -> bool {
        self.lookup_object(id).is_some()
    }
}

macro_rules! integer_wire {
    ($($ty:ty),* $(,)?) => {$ (
        impl Wire for $ty {
            fn put(&self, out: &mut Encoder) { out.bytes.extend_from_slice(&self.to_be_bytes()); }
            fn get(input: &mut Decoder<'_>) -> Result<Self> {
                Ok(<$ty>::from_be_bytes(input.take(std::mem::size_of::<$ty>())?.try_into().map_err(|_| invalid("integer width"))?))
            }
        }
    )*};
}
integer_wire!(u8, u64, i128);

// Every u32 field in durable_fields is a module owner (scope buckets, field
// keys, rule origins, etc.). Counts and indices use usize. Builtins have a
// reserved identity, while user modules travel as positions in the caller's
// stable, ordered import closure followed by the module itself.
impl Wire for u32 {
    fn put(&self, out: &mut Encoder) {
        let slot = out.encode_owner(*self);
        out.bytes.extend_from_slice(&slot.to_be_bytes());
    }
    fn get(input: &mut Decoder<'_>) -> Result<Self> {
        let slot = u32::from_be_bytes(input.take(4)?.try_into().unwrap());
        input.decode_owner(slot)
    }
}

impl Wire for usize {
    fn put(&self, out: &mut Encoder) {
        out.write(&(*self as u64));
    }
    fn get(input: &mut Decoder<'_>) -> Result<Self> {
        usize::try_from(input.read::<u64>()?)
            .map_err(|_| invalid("index does not fit this platform"))
    }
}
impl Wire for bool {
    fn put(&self, out: &mut Encoder) {
        out.write(&u8::from(*self));
    }
    fn get(input: &mut Decoder<'_>) -> Result<Self> {
        match input.read::<u8>()? {
            0 => Ok(false),
            1 => Ok(true),
            _ => Err(invalid("invalid boolean")),
        }
    }
}
impl Wire for String {
    fn put(&self, out: &mut Encoder) {
        out.write(&self.len());
        out.bytes.extend_from_slice(self.as_bytes());
    }
    fn get(input: &mut Decoder<'_>) -> Result<Self> {
        let len = input.read::<usize>()?;
        input.budget.admit_byte_field(len as u128)?;
        String::from_utf8(input.take(len)?.to_vec()).map_err(|_| invalid("invalid UTF-8"))
    }
}
impl<T: Wire> Wire for Vec<T> {
    fn put(&self, out: &mut Encoder) {
        out.write(&self.len());
        for value in self {
            out.write(value);
        }
    }
    fn get(input: &mut Decoder<'_>) -> Result<Self> {
        let count = input.width()?;
        // Do not allocate based only on an encoded length: truncated inputs fail
        // while growing incrementally within the aggregate element budget.
        let mut values = Vec::new();
        for _ in 0..count {
            values.push(input.read()?);
        }
        Ok(values)
    }
}
impl<T: Wire> Wire for Option<T> {
    fn put(&self, out: &mut Encoder) {
        out.write(&self.is_some());
        if let Some(value) = self {
            out.write(value);
        }
    }
    fn get(input: &mut Decoder<'_>) -> Result<Self> {
        if input.read::<bool>()? {
            Ok(Some(input.read()?))
        } else {
            Ok(None)
        }
    }
}
impl<T: Wire> Wire for Arc<T> {
    fn put(&self, out: &mut Encoder) {
        out.write(self.as_ref());
    }
    fn get(input: &mut Decoder<'_>) -> Result<Self> {
        Ok(Arc::new(input.read()?))
    }
}
impl<K: Wire + Ord, V: Wire> Wire for BTreeMap<K, V> {
    fn put(&self, out: &mut Encoder) {
        out.write(&self.len());
        for (key, value) in self {
            out.write(key);
            out.write(value);
        }
    }
    fn get(input: &mut Decoder<'_>) -> Result<Self> {
        let count = input.width()?;
        let mut map = BTreeMap::new();
        for _ in 0..count {
            let key = input.read()?;
            let value = input.read()?;
            if map.insert(key, value).is_some() {
                return Err(invalid("duplicate map key"));
            }
        }
        Ok(map)
    }
}
impl<T: Wire + Ord> Wire for BTreeSet<T> {
    fn put(&self, out: &mut Encoder) {
        out.write(&self.len());
        for value in self {
            out.write(value);
        }
    }
    fn get(input: &mut Decoder<'_>) -> Result<Self> {
        let count = input.width()?;
        let mut set = BTreeSet::new();
        for _ in 0..count {
            if !set.insert(input.read()?) {
                return Err(invalid("duplicate set entry"));
            }
        }
        Ok(set)
    }
}
impl Wire for [u8; 32] {
    fn put(&self, out: &mut Encoder) {
        out.bytes.extend_from_slice(self);
    }
    fn get(input: &mut Decoder<'_>) -> Result<Self> {
        input
            .take(32)?
            .try_into()
            .map_err(|_| invalid("digest width"))
    }
}
macro_rules! tuple_wire {
    ($($ty:ident:$index:tt),+) => {
        impl<$($ty: Wire),+> Wire for ($($ty,)+) {
            fn put(&self, out: &mut Encoder) { $(out.write(&self.$index);)+ }
            fn get(input: &mut Decoder<'_>) -> Result<Self> { Ok(($(input.read::<$ty>()?,)+)) }
        }
    };
}
tuple_wire!(A:0, B:1);
tuple_wire!(A:0, B:1, C:2);
tuple_wire!(A:0, B:1, C:2, D:3);
tuple_wire!(A:0, B:1, C:2, D:3, E:4);

macro_rules! record_wire {
    ($ty:ty { $($field:ident),* $(,)? }) => {
        impl Wire for $ty {
            fn put(&self, out: &mut Encoder) { $(out.write(&self.$field);)* }
            fn get(input: &mut Decoder<'_>) -> Result<Self> { Ok(Self { $($field: input.read()?,)* }) }
        }
    };
}

impl Wire for GlobalId {
    fn put(&self, out: &mut Encoder) {
        let mut id = self.0;
        if id >> 63 == 0 {
            let slot = out.encode_owner((id >> 32) as u32);
            id = (u64::from(slot) << 32) | (id & u64::from(u32::MAX));
        }
        out.write(&id);
    }
    fn get(input: &mut Decoder<'_>) -> Result<Self> {
        let raw = input.read::<u64>()?;
        let id = if raw >> 63 == 0 {
            let owner = input.decode_owner((raw >> 32) as u32)?;
            Self((u64::from(owner) << 32) | (raw & u64::from(u32::MAX)))
        } else {
            Self(raw)
        };
        input.references.insert(id);
        Ok(id)
    }
}
impl Wire for CoreType {
    fn put(&self, out: &mut Encoder) {
        out.write(&self.tag());
        if let Self::Arrow(a, b) = self {
            out.write(a);
            out.write(b);
        }
    }
    fn get(input: &mut Decoder<'_>) -> Result<Self> {
        match input.read::<u8>()? {
            0 => Ok(Self::Prop),
            1 => Ok(Self::Set),
            2 => Ok(Self::Arrow(input.read()?, input.read()?)),
            _ => Err(invalid("invalid core type tag")),
        }
    }
}

// Height of the type's wire grammar, including its tags and Arc wrappers.
// Include this in term-reference heights so a cached term carrying a deep type
// cannot evade the nesting budget when reused farther down another term.
pub(super) fn type_wire_height(ty: &CoreType) -> u64 {
    let mut maximum = 2;
    let mut pending = vec![(ty, 2u64)];
    while let Some((ty, depth)) = pending.pop() {
        maximum = maximum.max(depth);
        if let CoreType::Arrow(a, b) = ty {
            pending.push((a, depth.saturating_add(2)));
            pending.push((b, depth.saturating_add(2)));
        }
    }
    maximum
}

impl Wire for CanonicalTerm<GlobalId> {
    fn put(&self, out: &mut Encoder) {
        use CanonicalTerm::*;
        let limits = DecoderLimits::standard();
        let pointer = self as *const _;
        if let Some((index, height)) = out.terms.get(&pointer).copied() {
            if out.depth.saturating_add(height).saturating_sub(1) > limits.maximum_depth {
                out.failure = Some(invalid("shared term exceeds cache nesting limit"));
                return;
            }
            out.last_term_height = height;
            out.write(&0u8);
            out.write(&index);
            return;
        }
        out.write(&(self.tag() + 1));
        let mut height = 2u64;
        macro_rules! put_child {
            ($term:expr) => {{
                out.write($term.as_ref());
                if out.failure.is_some() {
                    return;
                }
                height = height.max(out.last_term_height.saturating_add(1));
            }};
        }
        macro_rules! put_type {
            ($ty:expr) => {{
                out.write($ty);
                if out.failure.is_some() {
                    return;
                }
                height = height.max(type_wire_height($ty).saturating_add(1));
            }};
        }
        match self {
            Bound(index) => {
                height = 3;
                out.write(index);
            }
            Global(global) => {
                height = 3;
                out.write(global);
            }
            Intrinsic(tag) => out.write(&tag.code()),
            LogicalSelect(ty) => put_type!(ty),
            OpaqueInteger(integer) => out.write(&integer.0),
            Falsum | Truth => {}
            App(a, b) | And(a, b) | Or(a, b) | Imp(a, b) => {
                put_child!(a);
                put_child!(b);
            }
            Not(term) => put_child!(term),
            Lam(ty, term) | Forall(ty, term) | Exists(ty, term) => {
                put_type!(ty);
                put_child!(term);
            }
            Eq(ty, a, b) => {
                put_type!(ty);
                put_child!(a);
                put_child!(b);
            }
        }
        if out.failure.is_some() {
            return;
        }
        if out.depth.saturating_add(height).saturating_sub(1) > limits.maximum_depth {
            out.failure = Some(invalid("term exceeds cache nesting limit"));
            return;
        }
        let next_idx = out.terms.len();
        out.terms.insert(pointer, (next_idx, height));
        out.last_term_height = height;
    }
    fn get(input: &mut Decoder<'_>) -> Result<Self> {
        use CanonicalTerm::*;
        let tag = input.read::<u8>()?;
        if tag == 0 {
            let index = input.read::<usize>()?;
            let (term, height) = input
                .terms
                .get(index)
                .ok_or_else(|| invalid("invalid or forward term reference"))?;
            if input.depth.saturating_add(*height).saturating_sub(1)
                > input.budget.limits().maximum_depth
            {
                return Err(invalid("shared term exceeds decoder depth"));
            }
            input.last_term_height = *height;
            return Ok(term.clone());
        }
        let mut height = 2;
        macro_rules! child {
            () => {{
                let term = input.read::<CanonicalTerm<GlobalId>>()?;
                height = height.max(input.last_term_height.saturating_add(1));
                Arc::new(term)
            }};
        }
        macro_rules! core_type {
            () => {{
                let ty = input.read::<CoreType>()?;
                height = height.max(type_wire_height(&ty).saturating_add(1));
                ty
            }};
        }
        let term = match tag - 1 {
            0 => {
                height = 3;
                Bound(input.read()?)
            }
            1 => {
                height = 3;
                Global(input.read()?)
            }
            2 => Intrinsic(
                CoreIntrinsicTag::from_code(input.read()?)
                    .map_err(|_| invalid("invalid intrinsic"))?,
            ),
            3 => LogicalSelect(core_type!()),
            4 => {
                input.budget.admit_magnitude(16)?;
                OpaqueInteger(OpaqueInt(input.read()?))
            }
            5 => App(child!(), child!()),
            6 => Lam(core_type!(), child!()),
            7 => Falsum,
            8 => Truth,
            9 => Not(child!()),
            10 => And(child!(), child!()),
            11 => Or(child!(), child!()),
            12 => Imp(child!(), child!()),
            13 => Eq(core_type!(), child!(), child!()),
            14 => Forall(core_type!(), child!()),
            15 => Exists(core_type!(), child!()),
            _ => return Err(invalid("invalid term tag")),
        };
        if input.depth.saturating_add(height).saturating_sub(1)
            > input.budget.limits().maximum_depth
        {
            return Err(invalid("term exceeds decoder depth"));
        }
        input.terms.push((term.clone(), height));
        input.last_term_height = height;
        Ok(term)
    }
}
impl Wire for FrozenCheckedCore<GlobalId> {
    fn put(&self, out: &mut Encoder) {
        out.write(self.core_type());
        out.write(self.term());
    }
    fn get(input: &mut Decoder<'_>) -> Result<Self> {
        let ty = input.read()?;
        let term = input.read()?;
        input
            .checked(&CoreContext::empty(), &ty, &term)?
            .close()
            .ok_or_else(|| invalid("cached frozen term is open"))
    }
}
impl Wire for ScopedCheckedCore<GlobalId> {
    fn put(&self, out: &mut Encoder) {
        out.write(&self.context().to_vec());
        out.write(self.core_type());
        out.write(self.term());
    }
    fn get(input: &mut Decoder<'_>) -> Result<Self> {
        let context = CoreContext::from_nearest_first(&input.read::<Vec<CoreType>>()?);
        let ty = input.read()?;
        let term = input.read()?;
        input.checked(&context, &ty, &term)
    }
}

impl<K: Wire + Ord, V: Wire> Wire for ScopedTable<K, V> {
    fn put(&self, out: &mut Encoder) {
        out.write(&self.entries);
    }
    fn get(input: &mut Decoder<'_>) -> Result<Self> {
        let entries: BTreeMap<K, Vec<(u32, V)>> = input.read()?;
        for bucket in entries.values() {
            let mut owners = BTreeSet::new();
            if bucket.is_empty() {
                return Err(invalid("empty scoped entry"));
            }
            for (owner, _) in bucket {
                input.local_owner(*owner)?;
                if !owners.insert(*owner) {
                    return Err(invalid("duplicate scoped owner"));
                }
            }
        }
        Ok(Self {
            entries,
            current_module: input.owner,
            visible_modules: None,
        })
    }
}

impl Wire for Marker {
    fn put(&self, out: &mut Encoder) {
        out.write(&self.0);
    }
    fn get(input: &mut Decoder<'_>) -> Result<Self> {
        Ok(Self(input.read()?))
    }
}
impl Wire for Location {
    fn put(&self, out: &mut Encoder) {
        out.write(&self.source.label.to_string());
        out.write(&self.line);
        out.write(&self.column);
    }
    fn get(input: &mut Decoder<'_>) -> Result<Self> {
        Ok(Self::new(
            SourceDescriptor::new(input.read::<String>()?),
            input.read()?,
            input.read()?,
        ))
    }
}

impl<K: Wire + Ord> Wire for ScopedSet<K> {
    fn put(&self, out: &mut Encoder) {
        out.write(&self.entries);
    }
    fn get(input: &mut Decoder<'_>) -> Result<Self> {
        let entries: BTreeMap<K, Vec<u32>> = input.read()?;
        for owners in entries.values() {
            let mut unique = BTreeSet::new();
            if owners.is_empty() {
                return Err(invalid("empty scoped set entry"));
            }
            for owner in owners {
                input.local_owner(*owner)?;
                if !unique.insert(*owner) {
                    return Err(invalid("duplicate scoped set owner"));
                }
            }
        }
        Ok(Self {
            entries,
            current_module: input.owner,
            visible_modules: None,
        })
    }
}

macro_rules! simple_enum_wire {
    ($ty:ty { $($variant:ident = $tag:literal),+ $(,)? }) => {
        impl Wire for $ty {
            fn put(&self, out: &mut Encoder) { out.write(&match self { $(Self::$variant => $tag as u8,)+ }); }
            fn get(input: &mut Decoder<'_>) -> Result<Self> {
                match input.read::<u8>()? { $($tag => Ok(Self::$variant),)+ _ => Err(invalid(concat!("invalid ", stringify!($ty), " tag"))) }
            }
        }
    };
}
simple_enum_wire!(EscapeKind { SourceAxiom = 0, Omitted = 1 });
simple_enum_wire!(NotionRegistrationFamily {
    NotionView = 0, NullaryProvider = 1, ProviderResult = 2, BackwardNotion = 3,
    FiniteEvidence = 4, GraphDomain = 5, WholeConclusion = 6,
});
impl Wire for AuthoritySafety {
    fn put(&self, out: &mut Encoder) {
        out.write(&self.escapes().bits());
    }
    fn get(input: &mut Decoder<'_>) -> Result<Self> {
        let bits = input.read::<u8>()?;
        if bits & !3 != 0 {
            return Err(invalid("invalid escape flags"));
        }
        let mut escapes = EscapeKinds::EMPTY;
        if bits & 1 != 0 {
            escapes = escapes.union(EscapeKinds::SOURCE_AXIOM);
        }
        if bits & 2 != 0 {
            escapes = escapes.union(EscapeKinds::OMITTED);
        }
        Ok(Self::from_escapes(escapes))
    }
}
impl Wire for PreparedRequestId {
    fn put(&self, out: &mut Encoder) {
        out.write(&self.0);
    }
    fn get(input: &mut Decoder<'_>) -> Result<Self> {
        Ok(Self(input.read()?))
    }
}
impl Wire for Arc<[PreparedRequestId]> {
    fn put(&self, out: &mut Encoder) {
        out.write(&self.len());
        for id in self.iter() {
            out.write(id);
        }
    }
    fn get(input: &mut Decoder<'_>) -> Result<Self> {
        Vec::<PreparedRequestId>::get(input).map(Into::into)
    }
}
impl Wire for PreparedRequestSet {
    fn put(&self, out: &mut Encoder) {
        self.0.put(out);
    }
    fn get(input: &mut Decoder<'_>) -> Result<Self> {
        // Retain the old set decoder's duplicate check and support for entries
        // in any order. An artifact always writes the IDs in canonical order.
        <BTreeSet<PreparedRequestId> as Wire>::get(input).map(Self::from)
    }
}
impl Wire for KernelConstructionDescriptor {
    fn put(&self, out: &mut Encoder) {
        use KernelConstructionDescriptor::*;
        out.write(&match self {
            FoundationLeaf => 0u8,
            GuardedFoundationRules => 1,
            CheckedDefinitionEquation => 2,
            CheckedDefinitionProjection => 3,
            CheckedSetConstructionExtensionality => 4,
            CheckedStructureLaw(_) => 5,
            CheckedImplementationDefinition => 6,
            CheckedDerivedConstruction => 7,
        });
        if let CheckedStructureLaw(kind) = self {
            out.write(kind);
        }
    }
    fn get(input: &mut Decoder<'_>) -> Result<Self> {
        Ok(match input.read::<u8>()? {
            0 => Self::FoundationLeaf,
            1 => Self::GuardedFoundationRules,
            2 => Self::CheckedDefinitionEquation,
            3 => Self::CheckedDefinitionProjection,
            4 => Self::CheckedSetConstructionExtensionality,
            5 => Self::CheckedStructureLaw(input.read()?),
            6 => Self::CheckedImplementationDefinition,
            7 => Self::CheckedDerivedConstruction,
            _ => return Err(invalid("invalid kernel authorization descriptor")),
        })
    }
}
impl Wire for DirectAuthorization {
    fn put(&self, out: &mut Encoder) {
        match self {
            Self::CheckedKernelConstruction(kind) => {
                out.write(&0u8);
                out.write(kind);
            }
            Self::CheckedSourceProof { external_requests } => {
                out.write(&1u8);
                out.write(external_requests);
            }
            Self::SourceAxiomAuthorization => out.write(&2u8),
            Self::OmittedAuthorization => out.write(&3u8),
        }
    }
    fn get(input: &mut Decoder<'_>) -> Result<Self> {
        match input.read::<u8>()? {
            0 => Ok(Self::CheckedKernelConstruction(input.read()?)),
            1 => Ok(Self::CheckedSourceProof {
                external_requests: input.read()?,
            }),
            2 => Ok(Self::SourceAxiomAuthorization),
            3 => Ok(Self::OmittedAuthorization),
            _ => Err(invalid("invalid direct authorization")),
        }
    }
}
record_wire!(FactAuthority {
    marker,
    safety,
    authorization
});
record_wire!(FieldKey {
    owner_module,
    origin_struct,
    name,
});
record_wire!(FieldResources {
    key,
    digest,
    selector_id,
    selector_def,
    projection_id,
    projection_def,
    projection_mem,
    projection_entry,
    projection_agree,
});
record_wire!(StructureSchema {
    marker,
    fields,
    positional_fields,
    field_owners,
    parents,
    param_count,
    pred_id,
    pred_def,
    requirements,
    admissibility_count,
    agg_exact,
    agg_projs,
    reduct_projs,
    ext_law_name,
});
record_wire!(DatatypeBasisResources {
    kuratowski_id,
    kuratowski_def,
    kuratowski_inj,
    bit_ineq,
    univ_empty,
    univ_pair,
    univ_kuratowski,
});
record_wire!(DatatypeClause {
    case_name,
    ctor_name,
    constructor,
    argument_slots,
    premises
});
record_wire!(DatatypeDescriptor {
    marker,
    carrier_id,
    param_count,
    clauses,
    intro_law_names,
    inj_law_names,
    disjoint_law_names,
    cases_law_name,
    induct_law_name,
    pred_induct_law_name,
});
record_wire!(RecursivePrecondition {
    arity,
    requirements
});
impl Wire for RuleOrigin {
    fn put(&self, out: &mut Encoder) {
        match self {
            Self::Definition => out.write(&0u8),
            Self::Classification => out.write(&1u8),
        }
    }
    fn get(input: &mut Decoder<'_>) -> Result<Self> {
        match input.read::<u8>()? {
            0 => Ok(Self::Definition),
            1 => Ok(Self::Classification),
            _ => Err(invalid("invalid notion rule origin")),
        }
    }
}
impl Wire for FormationRule {
    fn put(&self, out: &mut Encoder) {
        out.write(&self.owner);
        out.write(&self.family);
        out.write(&self.conclusion_head);
        out.write(&self.theorem_name);
        out.write(&self.statement);
        out.write(&self.forall_count);
        out.write(&self.premise_count);
        out.write(&self.origin);
    }
    fn get(input: &mut Decoder<'_>) -> Result<Self> {
        Ok(Self {
            owner: input.read()?,
            family: input.read()?,
            conclusion_head: input.read()?,
            theorem_name: input.read()?,
            statement: input.read()?,
            forall_count: input.read()?,
            premise_count: input.read()?,
            origin: input.read()?,
            compiled: None,
            key_hash: None,
        })
    }
}
impl Wire for NotionHeadKey {
    fn put(&self, out: &mut Encoder) {
        out.write(&self.0);
    }
    fn get(input: &mut Decoder<'_>) -> Result<Self> {
        Ok(Self(input.read()?))
    }
}
impl Wire for DatatypePremise {
    fn put(&self, out: &mut Encoder) {
        match self {
            Self::Recursive => out.write(&0u8),
            Self::FixedDomain(domain) => {
                out.write(&1u8);
                out.write(domain);
            }
        }
    }
    fn get(input: &mut Decoder<'_>) -> Result<Self> {
        match input.read::<u8>()? {
            0 => Ok(Self::Recursive),
            1 => Ok(Self::FixedDomain(input.read()?)),
            _ => Err(invalid("invalid datatype premise")),
        }
    }
}
impl Wire for SealedFinalPrelude {
    fn put(&self, out: &mut Encoder) {
        out.write(self.numeral_basis.suc_id());
        out.write(&self.validated_roles);
    }
    fn get(input: &mut Decoder<'_>) -> Result<Self> {
        let id = input.read::<GlobalId>()?;
        let roles = input.read::<Vec<String>>()?;
        if roles.iter().map(String::as_str).ne(PRELUDE_PUBLIC_ROLES) {
            return Err(invalid("invalid final prelude roles"));
        }
        let body = input
            .lookup_object(&id)
            .and_then(|object| object.definition.as_ref())
            .ok_or_else(|| invalid("missing final prelude successor"))?;
        let numeral_basis = NaturalNumeralBasis::validate(id, body)
            .ok_or_else(|| invalid("invalid final prelude successor"))?;
        Ok(Self {
            numeral_basis,
            validated_roles: roles,
        })
    }
}

pub(super) struct RawObject {
    pub(super) id: GlobalId,
    pub(super) name: String,
    pub(super) core_type: CoreType,
    pub(super) definition: Option<(CoreType, CanonicalTerm<GlobalId>)>,
    pub(super) owner: u32,
}
record_wire!(RawObject {
    id,
    name,
    core_type,
    definition,
    owner
});

pub(super) fn write_object(object: &GlobalObjectInfo, out: &mut Encoder) {
    out.write(&object.id);
    out.write(&object.name);
    out.write(&object.core_type);
    out.write(&object.definition.is_some());
    if let Some(definition) = &object.definition {
        // Borrow the stable stored term, so term-sharing IDs never refer
        // to a temporary clone whose address could later be reused.
        out.write(definition.core_type());
        out.write(definition.term());
    }
    out.write(&object.owner);
}
impl Wire for ObjectClosure {
    fn put(&self, out: &mut Encoder) {
        out.write(&self.objects().len());
        for object in self.objects().values() {
            write_object(object, out);
        }
        out.write(self.by_name());
    }
    fn get(input: &mut Decoder<'_>) -> Result<Self> {
        let raw: Vec<RawObject> = input.read()?;
        let mut types: HashMap<GlobalId, CoreType> = HashMap::with_capacity(
            input.imported_objects.len() + input.local_objects.len() + raw.len(),
        );
        for (&id, info) in &input.imported_objects {
            types.insert(id, info.core_type.clone());
        }
        for (&id, info) in &input.local_objects {
            types.insert(id, info.core_type.clone());
        }
        let mut ids = BTreeSet::new();
        for object in &raw {
            input.local_owner(object.owner)?;
            if !ids.insert(object.id) {
                return Err(invalid("duplicate global object"));
            }
            if let Some(existing) = types.insert(object.id, object.core_type.clone()) {
                if existing != object.core_type {
                    return Err(invalid("global type conflicts with import"));
                }
            }
        }
        let imported = input.imports.as_ref().map(|i| Arc::clone(&i.by_owner));
        input.typing = GlobalTyping::from_lookup(move |id| {
            types.get(id).cloned().or_else(|| {
                let dep = imported.as_ref()?.get(&((id.0 >> 32) as u32))?;
                Some(dep.state.closure.lookup_id(*id)?.core_type.clone())
            })
        });
        // Reject self-referential or mutually cyclic global definitions before admitting
        // any definition body (H6: prevents `g : Prop := ~g` in crafted module caches).
        let mut raw_deps: BTreeMap<GlobalId, Vec<GlobalId>> = BTreeMap::new();
        for object in &raw {
            let mut deps = Vec::new();
            if let Some((_, term)) = &object.definition {
                let mut seen = std::collections::HashSet::new();
                let mut stack = vec![term];
                while let Some(cur) = stack.pop() {
                    if !seen.insert(cur as *const CanonicalTerm<GlobalId> as usize) {
                        continue;
                    }
                    match cur {
                        CanonicalTerm::Global(g) => {
                            if ids.contains(g) {
                                deps.push(*g);
                            }
                        }
                        CanonicalTerm::App(l, r)
                        | CanonicalTerm::And(l, r)
                        | CanonicalTerm::Or(l, r)
                        | CanonicalTerm::Imp(l, r)
                        | CanonicalTerm::Eq(_, l, r) => {
                            stack.push(l);
                            stack.push(r);
                        }
                        CanonicalTerm::Lam(_, b)
                        | CanonicalTerm::Not(b)
                        | CanonicalTerm::Forall(_, b)
                        | CanonicalTerm::Exists(_, b) => stack.push(b),
                        CanonicalTerm::Bound(_)
                        | CanonicalTerm::Intrinsic(_)
                        | CanonicalTerm::LogicalSelect(_)
                        | CanonicalTerm::OpaqueInteger(_)
                        | CanonicalTerm::Truth
                        | CanonicalTerm::Falsum => {}
                    }
                }
            }
            raw_deps.insert(object.id, deps);
        }
        let mut color: BTreeMap<GlobalId, u8> = BTreeMap::new();
        for &start in &ids {
            if color.get(&start).copied().unwrap_or(0) != 0 {
                continue;
            }
            let mut dfs: Vec<(GlobalId, usize)> = vec![(start, 0)];
            color.insert(start, 1);
            while let Some((node, next_idx)) = dfs.last_mut() {
                let deps = raw_deps.get(node).map(Vec::as_slice).unwrap_or(&[]);
                if *next_idx < deps.len() {
                    let dep = deps[*next_idx];
                    *next_idx += 1;
                    match color.get(&dep).copied().unwrap_or(0) {
                        1 => return Err(invalid("cyclic global definition")),
                        0 => {
                            color.insert(dep, 1);
                            dfs.push((dep, 0));
                        }
                        _ => {}
                    }
                } else {
                    let done = *node;
                    color.insert(done, 2);
                    dfs.pop();
                }
            }
        }
        let mut objects = BTreeMap::new();
        for object in raw {
            let definition = match object.definition {
                Some((ty, term)) => {
                    if ty != object.core_type {
                        return Err(invalid("definition type mismatch"));
                    }
                    Some(
                        input
                            .checked(&CoreContext::empty(), &ty, &term)?
                            .close()
                            .ok_or_else(|| invalid("open global definition"))?,
                    )
                }
                None => None,
            };
            let info = GlobalObjectInfo {
                id: object.id,
                name: object.name,
                core_type: object.core_type,
                definition,
                owner: object.owner,
            };
            if let Some(existing) = input.lookup_object(&info.id) {
                if existing != &info {
                    return Err(invalid("global object conflicts with import"));
                }
            }
            input.local_objects.insert(info.id, info.clone());
            objects.insert(info.id, info);
        }
        let names: ScopedTable<String, GlobalId> = input.read()?;
        for entries in names.entries.values() {
            for (_, id) in entries {
                if !input.contains_object(id) {
                    return Err(invalid("alias targets absent global"));
                }
            }
        }
        ObjectClosure::from_cache_parts(objects, names, input.owner, None)
            .map_err(|err| invalid(format!("invalid cached object closure: {err:?}")))
    }
}

impl Wire for NotionRegistry {
    fn put(&self, out: &mut Encoder) {
        out.write(&self.rules);
        out.write(&self.subseteq_elim);
    }
    fn get(input: &mut Decoder<'_>) -> Result<Self> {
        let rules = input.read::<Vec<FormationRule>>()?;
        let subseteq_elim: Vec<(u32, GlobalId, FrozenCheckedCore<GlobalId>)> = input.read()?;
        let mut registry = Self::new();
        for rule in rules {
            input.local_owner(rule.owner)?;
            if rule.statement.core_type() != &CoreType::Prop {
                return Err(invalid("notion rule is not a proposition"));
            }
            registry.set_current_module(rule.owner);
            // Recompute all rule metadata and every search index from the
            // original ordered registration log, preserving bounded search order.
            match rule.origin {
                RuleOrigin::Definition => registry.classify_and_register_definition(
                    rule.theorem_name.clone(),
                    rule.statement.clone(),
                ),
                RuleOrigin::Classification => registry
                    .classify_and_register(rule.theorem_name.clone(), rule.statement.clone()),
            }
            if registry.rules.last() != Some(&rule) {
                return Err(invalid("notion rule metadata mismatch"));
            }
        }
        for (owner, _, fact) in &subseteq_elim {
            input.local_owner(*owner)?;
            if fact.core_type() != &CoreType::Prop {
                return Err(invalid("subset rule is not a proposition"));
            }
        }
        registry.subseteq_elim = subseteq_elim;
        registry.set_current_module(input.owner);
        Ok(registry)
    }
}
impl Wire for StructureRegistry {
    fn put(&self, out: &mut Encoder) {
        out.write(&self.schemas);
        out.write(&self.field_resources);
        out.write(&self.field_modules);
        out.write(&self.selector_distinct);
        out.write(&self.ext_by_selectors);
    }
    fn get(input: &mut Decoder<'_>) -> Result<Self> {
        let schemas = input.read()?;
        let field_resources = input.read()?;
        let field_modules: BTreeMap<FieldKey, Vec<u32>> = input.read()?;
        for owners in field_modules.values() {
            if owners.is_empty() {
                return Err(invalid("empty field owner list"));
            }
            let mut unique = BTreeSet::new();
            for owner in owners {
                input.local_owner(*owner)?;
                if !unique.insert(*owner) {
                    return Err(invalid("duplicate field owner"));
                }
            }
        }
        let mut out = Self {
            schemas,
            field_resources,
            field_modules,
            selector_distinct: input.read()?,
            ext_by_selectors: input.read()?,
            pred_id_index: std::collections::HashMap::new(),
            field_name_index: std::collections::HashMap::new(),
            boundary_globals: std::collections::HashSet::new(),
            current_module: input.owner,
            visible_modules: None,
            boundary_epoch: 1,
        };
        out.rebuild_indices();
        Ok(out)
    }
}

// This is the complete durable state selected by export_owned_state. Runtime
// requests, pending claims/scopes, prover handles and failed-state flags are
// deliberately absent. Classification search indices are rebuilt below.
macro_rules! durable_fields {
    ($action:ident, $state:ident, $stream:ident) => {
        $action!($state, $stream;
            closure, notions, structures, facts, authorities,
            abbreviation_facts, inline_abbreviations, contextual_abbreviations,
            definition_facts, compositions, classifications, struct_ext_laws,
            struct_parent_laws, struct_admissibility_laws, struct_construction_laws,
            struct_construction_proj_laws, set_construction_ext_facts, pred_forward_views,
            struct_field_spec_laws, struct_globals, struct_adjectives, struct_nouns,
            current_module_lemmas, datatype_basis, datatypes, recursive_equation_laws,
            recursive_datatype_carriers, recursive_preconditions, formation_contracts, direct_escapes,
            direct_escape_owners, requests_by_fact, safety_by_fact, final_prelude, final_prelude_owner,
            saw_prelude, builtin_structures_installed
        );
    };
}
macro_rules! write_fields {
    ($state:ident, $stream:ident; $($field:ident),*) => { $($stream.write(&$state.$field);)* };
}

pub(super) use {durable_fields, write_fields};
