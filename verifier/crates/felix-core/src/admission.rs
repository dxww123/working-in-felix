//! Deterministic untrusted-value decoder resource admission limits
//! (`Felix.Codec.Admission`).

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct DecoderLimits {
    pub maximum_input_bytes: u64,
    pub maximum_nodes: u64,
    pub maximum_elements: u64,
    pub maximum_depth: u64,
    pub maximum_integer_bytes: u64,
    pub maximum_byte_field_bytes: u64,
    pub maximum_list_elements: u64,
}

impl DecoderLimits {
    pub const fn standard() -> Self {
        Self {
            maximum_input_bytes: 16 * 1024 * 1024,
            maximum_nodes: 1024 * 1024,
            maximum_elements: 512 * 1024,
            maximum_depth: 256,
            maximum_integer_bytes: 4 * 1024,
            maximum_byte_field_bytes: 8 * 1024 * 1024,
            maximum_list_elements: 64 * 1024,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum DecoderResource {
    InputBytes,
    Nodes,
    Elements,
    Depth,
    IntegerBytes,
    ByteFieldBytes,
    ListElements,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct DecoderLimitFailure {
    pub resource: DecoderResource,
    pub requested: u128,
    pub limit: u64,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct DecoderUsage {
    pub used_nodes: u64,
    pub used_elements: u64,
    pub peak_depth: u64,
    pub largest_input_bytes: u64,
    pub largest_integer_bytes: u64,
    pub largest_byte_field_bytes: u64,
    pub largest_list_elements: u64,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DecoderBudget {
    limits: DecoderLimits,
    remaining_nodes: u64,
    remaining_elements: u64,
    current_depth: u64,
    peak_depth: u64,
    used_input: u64,
    largest_input: u64,
    largest_magnitude: u64,
    largest_byte_field: u64,
    largest_list: u64,
}

impl DecoderBudget {
    pub fn new(limits: DecoderLimits) -> Self {
        Self {
            limits,
            remaining_nodes: limits.maximum_nodes,
            remaining_elements: limits.maximum_elements,
            current_depth: 0,
            peak_depth: 0,
            used_input: 0,
            largest_input: 0,
            largest_magnitude: 0,
            largest_byte_field: 0,
            largest_list: 0,
        }
    }

    pub fn limits(&self) -> DecoderLimits {
        self.limits
    }

    pub fn usage(&self) -> DecoderUsage {
        DecoderUsage {
            used_nodes: self.limits.maximum_nodes - self.remaining_nodes,
            used_elements: self.limits.maximum_elements - self.remaining_elements,
            peak_depth: self.peak_depth,
            largest_input_bytes: self.largest_input,
            largest_integer_bytes: self.largest_magnitude,
            largest_byte_field_bytes: self.largest_byte_field,
            largest_list_elements: self.largest_list,
        }
    }

    pub fn magnitude_limit(&self) -> u64 {
        self.limits
            .maximum_integer_bytes
            .min((isize::MAX as u64) / 16)
    }

    fn bounded(
        resource: DecoderResource,
        limit: u64,
        amount: u128,
    ) -> Result<u64, DecoderLimitFailure> {
        if amount > u128::from(limit) {
            Err(DecoderLimitFailure {
                resource,
                requested: amount,
                limit,
            })
        } else {
            Ok(amount as u64)
        }
    }

    pub fn admit_input(&mut self, amount: u128) -> Result<(), DecoderLimitFailure> {
        let cumulative = u128::from(self.used_input).saturating_add(amount);
        let total = Self::bounded(
            DecoderResource::InputBytes,
            self.limits.maximum_input_bytes,
            cumulative,
        )?;
        self.used_input = total;
        self.largest_input = self.largest_input.max(amount as u64);
        Ok(())
    }

    pub fn admit_magnitude(&mut self, amount: u128) -> Result<(), DecoderLimitFailure> {
        let count = Self::bounded(
            DecoderResource::IntegerBytes,
            self.magnitude_limit(),
            amount,
        )?;
        self.largest_magnitude = self.largest_magnitude.max(count);
        Ok(())
    }

    pub fn admit_byte_field(&mut self, amount: u128) -> Result<(), DecoderLimitFailure> {
        let limit = self.limits.maximum_byte_field_bytes.min(isize::MAX as u64);
        let count = Self::bounded(DecoderResource::ByteFieldBytes, limit, amount)?;
        self.largest_byte_field = self.largest_byte_field.max(count);
        Ok(())
    }

    pub fn admit_list_width(&mut self, amount: u128) -> Result<(), DecoderLimitFailure> {
        let limit = self.limits.maximum_list_elements.min(isize::MAX as u64);
        let count = Self::bounded(DecoderResource::ListElements, limit, amount)?;
        self.largest_list = self.largest_list.max(count);
        Ok(())
    }

    pub fn charge_nodes(&mut self, amount: u64) -> Result<(), DecoderLimitFailure> {
        if amount > self.remaining_nodes {
            let used = self.limits.maximum_nodes - self.remaining_nodes;
            Err(DecoderLimitFailure {
                resource: DecoderResource::Nodes,
                requested: u128::from(used) + u128::from(amount),
                limit: self.limits.maximum_nodes,
            })
        } else {
            self.remaining_nodes -= amount;
            Ok(())
        }
    }

    pub fn charge_elements(&mut self, amount: u128) -> Result<(), DecoderLimitFailure> {
        if amount > u128::from(self.remaining_elements) {
            let used = self.limits.maximum_elements - self.remaining_elements;
            Err(DecoderLimitFailure {
                resource: DecoderResource::Elements,
                requested: u128::from(used).saturating_add(amount),
                limit: self.limits.maximum_elements,
            })
        } else {
            self.remaining_elements -= amount as u64;
            Ok(())
        }
    }

    pub fn enter_nesting(&mut self) -> Result<u64, DecoderLimitFailure> {
        if self.current_depth >= self.limits.maximum_depth {
            Err(DecoderLimitFailure {
                resource: DecoderResource::Depth,
                requested: u128::from(self.current_depth) + 1,
                limit: self.limits.maximum_depth,
            })
        } else {
            let saved = self.current_depth;
            self.current_depth += 1;
            self.peak_depth = self.peak_depth.max(self.current_depth);
            Ok(saved)
        }
    }

    pub fn restore_nesting(&mut self, saved_depth: u64) {
        self.current_depth = saved_depth;
    }
}
