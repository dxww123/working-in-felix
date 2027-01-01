/* felix-docgen interactive viewer & arbitrary-depth recursive popover stack */
(() => {
  'use strict';

  const rootMeta = document.querySelector('meta[name="flx-root"]');
  const modMeta = document.querySelector('meta[name="flx-module"]');
  const ROOT = rootMeta ? rootMeta.content : './';
  const CURRENT_MOD = modMeta ? modMeta.content : '';

  // -------------------------------------------------------------------------
  // Theme toggle (persisted in localStorage)
  // -------------------------------------------------------------------------
  const applyTheme = (theme) => {
    document.documentElement.setAttribute('data-theme', theme);
  };
  try {
    const saved = localStorage.getItem('flx-theme');
    if (saved === 'dark' || saved === 'light') {
      applyTheme(saved);
    } else if (window.matchMedia && window.matchMedia('(prefers-color-scheme: dark)').matches) {
      applyTheme('dark');
    }
  } catch (_) {}

  const themeBtn = document.getElementById('flx-theme-toggle');
  if (themeBtn) {
    themeBtn.addEventListener('click', () => {
      const next = document.documentElement.getAttribute('data-theme') === 'dark' ? 'light' : 'dark';
      applyTheme(next);
      try { localStorage.setItem('flx-theme', next); } catch (_) {}
    });
  }

  // Mobile sidebar drawer
  const navToggle = document.getElementById('flx-nav-toggle');
  const sidebar = document.getElementById('flx-sidebar');
  if (navToggle && sidebar) {
    navToggle.addEventListener('click', () => sidebar.classList.toggle('is-open'));
  }

  // Declaration TeX source toggle (on main page)
  document.addEventListener('click', (ev) => {
    const btn = ev.target instanceof Element ? ev.target.closest('[data-toggle-tex]') : null;
    if (!btn) return;
    const card = btn.closest('.flx-decl');
    const pre = card ? card.querySelector(':scope > .flx-source-tex') : null;
    if (!pre) return;
    pre.hidden = !pre.hidden;
    btn.classList.toggle('is-on', !pre.hidden);
  });

  // -------------------------------------------------------------------------
  // Lazy manifest + sharded chunk loader (in-memory cache)
  // -------------------------------------------------------------------------
  let manifestPromise = null;
  let manifestData = null;
  const chunkPromises = new Map();
  const chunkCache = new Map();

  const loadManifest = () => {
    if (manifestData) return Promise.resolve(manifestData);
    if (!manifestPromise) {
      manifestPromise = fetch(`${ROOT}data/manifest.json`)
        .then((res) => {
          if (!res.ok) throw new Error(`HTTP ${res.status}`);
          return res.json();
        })
        .then((data) => {
          manifestData = data;
          return data;
        })
        .catch((err) => {
          manifestPromise = null;
          throw err;
        });
    }
    return manifestPromise;
  };

  const loadChunk = (chunkName) => {
    if (chunkCache.has(chunkName)) return Promise.resolve(chunkCache.get(chunkName));
    if (chunkPromises.has(chunkName)) return chunkPromises.get(chunkName);
    const p = fetch(`${ROOT}data/chunks/${encodeURIComponent(chunkName)}.json`)
      .then((res) => {
        if (!res.ok) throw new Error(`HTTP ${res.status}`);
        return res.json();
      })
      .then((data) => {
        chunkCache.set(chunkName, data);
        chunkPromises.delete(chunkName);
        return data;
      })
      .catch((err) => {
        chunkPromises.delete(chunkName);
        throw err;
      });
    chunkPromises.set(chunkName, p);
    return p;
  };

  const loadDecl = async (declId) => {
    const manifest = await loadManifest();
    const meta = manifest.decls ? manifest.decls[declId] : null;
    if (!meta) return null;
    const chunkName = meta[0];
    const chunk = await loadChunk(chunkName);
    const decl = chunk[declId];
    if (!decl) return null;
    return meta[5] ? { ...decl, titleHtml: meta[5] } : decl;
  };

  const loadVarCard = async (varKey) => {
    const sep = varKey.lastIndexOf('::');
    if (sep === -1) return null;
    const declId = varKey.slice(0, sep);
    const vid = varKey.slice(sep + 2);
    const decl = await loadDecl(declId);
    if (!decl || !decl.vars || !decl.vars[vid]) return null;
    const v = decl.vars[vid];
    return {
      id: `var:${varKey}`,
      marker: v.name,
      kind: v.role || 'Variable',
      slug: 'definition',
      title: `in ${decl.marker}`,
      module: decl.module,
      path: decl.path,
      line: decl.line,
      isVar: true,
      ownerDeclId: declId,
      stmt: v.desc || 'Variable of type <span class="flx-ref flx-type" data-ref="builtin#set" tabindex="0">Set</span>.',
      proof: null,
      tex: '',
      refs: [],
      used_by: [],
      used_by_count: 0,
    };
  };

  const triggerKeyOf = (el) => {
    if (!el) return null;
    const varKey = el.getAttribute('data-var');
    if (varKey) return { type: 'var', key: `var:${varKey}`, raw: varKey };
    const refId = el.getAttribute('data-ref');
    if (refId) {
      const sh = el.getAttribute('data-self-head');
      return { type: 'ref', key: refId, raw: refId, selfHead: sh === 'true' || sh === '1' };
    }
    if (el.hasAttribute('data-actual') || el.hasAttribute('data-call-source')) {
      return { type: 'call', key: '', raw: 'Expression' };
    }
    return null;
  };

  const closestTrigger = (el) => (el instanceof Element ? el.closest('[data-ref], [data-var], [data-actual], [data-call-source]') : null);

  const declHref = (declId) => {
    const hashIdx = declId.indexOf('#');
    if (hashIdx === -1) return `${ROOT}library/${declId}.html`;
    const mod = declId.slice(0, hashIdx);
    const marker = declId.slice(hashIdx + 1);
    return `${ROOT}library/${mod}.html#${encodeURIComponent(marker)}`;
  };

  const escHtml = (s) => String(s)
    .replaceAll('&', '&amp;')
    .replaceAll('<', '&lt;')
    .replaceAll('>', '&gt;')
    .replaceAll('"', '&quot;');

  // -------------------------------------------------------------------------
  // Sidebar module tree hydration + filter
  // -------------------------------------------------------------------------
  const modTreeEl = document.getElementById('flx-mod-tree');
  const modFilterEl = document.getElementById('flx-mod-filter');

  const buildTreeStructure = (modules) => {
    const root = { dirs: new Map(), files: [] };
    for (const entry of modules) {
      const id = entry[0];
      const count = entry[2];
      const parts = id.split('/');
      let cur = root;
      for (let i = 0; i < parts.length - 1; i++) {
        const seg = parts[i];
        if (!cur.dirs.has(seg)) cur.dirs.set(seg, { dirs: new Map(), files: [] });
        cur = cur.dirs.get(seg);
      }
      cur.files.push({ id, name: parts[parts.length - 1], count });
    }
    return root;
  };

  const renderTreeDom = (node, prefixPath = '') => {
    const frag = document.createDocumentFragment();
    const dirKeys = Array.from(node.dirs.keys()).sort((a, b) => a.localeCompare(b));
    for (const dir of dirKeys) {
      const fullPrefix = prefixPath ? `${prefixPath}/${dir}` : dir;
      const details = document.createElement('details');
      details.className = 'flx-tree-dir';
      if (CURRENT_MOD && CURRENT_MOD.startsWith(`${fullPrefix}/`)) {
        details.open = true;
      }
      const summary = document.createElement('summary');
      summary.textContent = dir;
      details.appendChild(summary);
      const childWrap = document.createElement('div');
      childWrap.className = 'flx-tree-children';
      childWrap.appendChild(renderTreeDom(node.dirs.get(dir), fullPrefix));
      details.appendChild(childWrap);
      frag.appendChild(details);
    }
    const files = node.files.slice().sort((a, b) => a.name.localeCompare(b.name));
    for (const f of files) {
      const a = document.createElement('a');
      a.className = 'flx-mod-link' + (f.id === CURRENT_MOD ? ' is-active' : '');
      a.href = `${ROOT}library/${f.id}.html`;
      a.title = `${f.id}.tex`;
      const nameSpan = document.createElement('span');
      nameSpan.textContent = f.name;
      const countEl = document.createElement('small');
      countEl.textContent = String(f.count);
      a.append(nameSpan, countEl);
      frag.appendChild(a);
    }
    return frag;
  };

  const hydrateSidebar = async () => {
    if (!modTreeEl) return;
    try {
      const manifest = await loadManifest();
      const modules = manifest.modules || [];
      const tree = buildTreeStructure(modules);
      const renderFull = () => {
        modTreeEl.replaceChildren();
        const home = document.createElement('a');
        home.className = 'flx-mod-link' + (CURRENT_MOD === '' ? ' is-active' : '');
        home.href = `${ROOT}index.html`;
        home.textContent = 'Overview';
        modTreeEl.appendChild(home);
        modTreeEl.appendChild(renderTreeDom(tree));
        const active = modTreeEl.querySelector('.flx-mod-link.is-active');
        if (active && CURRENT_MOD) active.scrollIntoView({ block: 'center' });
      };
      renderFull();

      if (modFilterEl) {
        modFilterEl.addEventListener('input', () => {
          const q = modFilterEl.value.trim().toLowerCase();
          if (!q) {
            renderFull();
            return;
          }
          modTreeEl.replaceChildren();
          let shown = 0;
          for (const m of modules) {
            const id = m[0];
            const title = (m[1] || '').toLowerCase();
            if (id.toLowerCase().includes(q) || title.includes(q)) {
              const a = document.createElement('a');
              a.className = 'flx-mod-link' + (id === CURRENT_MOD ? ' is-active' : '');
              a.href = `${ROOT}library/${id}.html`;
              const span = document.createElement('span');
              span.textContent = id;
              const small = document.createElement('small');
              small.textContent = String(m[2]);
              a.append(span, small);
              modTreeEl.appendChild(a);
              shown += 1;
              if (shown >= 200) break;
            }
          }
          if (shown === 0) {
            const p = document.createElement('p');
            p.className = 'flx-muted';
            p.style.padding = '8px';
            p.textContent = 'No matching modules.';
            modTreeEl.appendChild(p);
          }
        });
      }
    } catch (_) {
      // Leave static fallback link intact when opened under file://
    }
  };
  hydrateSidebar();

  // -------------------------------------------------------------------------
  // Page TOC filter & scroll-spy
  // -------------------------------------------------------------------------
  const tocList = document.getElementById('flx-toc-list');
  const tocFilter = document.getElementById('flx-toc-filter');
  if (tocList) {
    const items = Array.from(tocList.querySelectorAll('li'));
    if (tocFilter) {
      tocFilter.addEventListener('input', () => {
        const q = tocFilter.value.trim().toLowerCase();
        for (const li of items) {
          li.hidden = q !== '' && !(li.textContent || '').toLowerCase().includes(q);
        }
      });
    }
    const links = Array.from(tocList.querySelectorAll('a[href^="#"]'));
    const linkMap = new Map(links.map((a) => [decodeURIComponent(a.hash.slice(1)), a]));
    const targets = Array.from(document.querySelectorAll('.flx-content > *[id]'));
    let activeId = null;
    let raf = 0;
    const syncToc = () => {
      raf = 0;
      if (!targets.length) return;
      let candidate = targets[0].id;
      const line = 120;
      for (const el of targets) {
        if (el.getBoundingClientRect().top <= line) candidate = el.id;
        else break;
      }
      if (candidate === activeId) return;
      if (activeId && linkMap.has(activeId)) linkMap.get(activeId).classList.remove('is-active');
      activeId = candidate;
      const next = linkMap.get(activeId);
      if (next) {
        next.classList.add('is-active');
        next.scrollIntoView({ block: 'nearest' });
      }
    };
    window.addEventListener('scroll', () => {
      if (!raf) raf = requestAnimationFrame(syncToc);
    }, { passive: true });
    syncToc();
  }

  // -------------------------------------------------------------------------
  // Recursive Popover Stack Engine (single global event delegation)
  // -------------------------------------------------------------------------
  const HOVER_OPEN_DELAY_MS = 320;
  const HOVER_CLOSE_DELAY_MS = 230;
  const BASE_Z_INDEX = 10000;
  const MARGIN = 12;

  /** @type {Array<{ id: string, declId: string, depth: number, anchorEl: Element, frozen: boolean, el: HTMLDivElement }>} */
  const stack = [];
  let seq = 0;
  let openTimer = 0;
  let closeTimer = 0;
  let pendingTrigger = null;
  let hoveredRefEl = null;
  let activeVarPeers = [];

  const clearOpenTimer = () => {
    if (openTimer) { clearTimeout(openTimer); openTimer = 0; }
    pendingTrigger = null;
  };
  const clearCloseTimer = () => {
    if (closeTimer) { clearTimeout(closeTimer); closeTimer = 0; }
  };

  const clearVarPeers = () => {
    for (const p of activeVarPeers) p.classList.remove('is-var-peer');
    activeVarPeers = [];
  };

  const setHoveredRef = (el) => {
    if (hoveredRefEl === el) return;
    if (hoveredRefEl) hoveredRefEl.classList.remove('is-hovered');
    clearVarPeers();
    hoveredRefEl = el;
    if (hoveredRefEl) {
      hoveredRefEl.classList.add('is-hovered');
      const varKey = hoveredRefEl.getAttribute('data-var');
      if (varKey) {
        const scopeRoot = hoveredRefEl.closest('.flx-popover, .flx-decl') || document;
        const peers = scopeRoot.querySelectorAll(`[data-var="${CSS.escape(varKey)}"]`);
        peers.forEach((p) => {
          if (p !== hoveredRefEl) {
            p.classList.add('is-var-peer');
            activeVarPeers.push(p);
          }
        });
      }
    }
  };

  const popoverDepthOf = (node) => {
    if (!(node instanceof Element)) return -1;
    const pop = node.closest('.flx-popover');
    if (!pop) return -1;
    const d = Number(pop.getAttribute('data-depth'));
    return Number.isFinite(d) ? d : -1;
  };

  const closeFromDepth = (minDepth, includeFrozen = true) => {
    for (let i = stack.length - 1; i >= minDepth; i--) {
      if (!includeFrozen && stack[i].frozen) break;
      const entry = stack.pop();
      if (entry.anchorEl) entry.anchorEl.classList.remove('is-anchor-open');
      entry.el.remove();
    }
  };

  const popTopLayer = () => {
    if (!stack.length) return false;
    const top = stack[stack.length - 1];
    const restore = top.el.contains(document.activeElement);
    closeFromDepth(stack.length - 1, true);
    if (restore && top.anchorEl.isConnected) top.anchorEl.focus();
    return true;
  };

  const freezeUpTo = (maxDepth) => {
    for (let i = 0; i <= maxDepth && i < stack.length; i++) {
      stack[i].frozen = true;
      stack[i].el.setAttribute('data-frozen', 'true');
      const pinBtn = stack[i].el.querySelector('[data-pop-pin]');
      if (pinBtn) {
        pinBtn.classList.add('is-pinned');
        pinBtn.textContent = 'Pinned';
      }
    }
  };

  const scheduleCloseAbove = (keepDepth) => {
    clearCloseTimer();
    closeTimer = setTimeout(() => {
      closeTimer = 0;
      closeFromDepth(keepDepth + 1, false);
    }, HOVER_CLOSE_DELAY_MS);
  };

  const positionPopover = (popEl, anchorEl, depth) => {
    const rect = anchorEl.getBoundingClientRect();
    const vw = window.innerWidth;
    const vh = window.innerHeight;
    const width = Math.min(680, Math.max(260, vw - MARGIN * 2));
    popEl.style.width = `${width}px`;

    const spaceBelow = vh - rect.bottom - MARGIN - 8;
    const spaceAbove = rect.top - MARGIN - 8;
    const placeBelow = spaceBelow >= 210 || spaceBelow >= spaceAbove;
    const availHeight = Math.max(150, Math.min(520, placeBelow ? spaceBelow : spaceAbove));
    popEl.style.maxHeight = `${availHeight}px`;

    const cascade = Math.min(depth * 14, 70);
    let left = rect.left + cascade;
    if (left + width + MARGIN > vw) left = vw - width - MARGIN;
    if (left < MARGIN) left = MARGIN;
    popEl.style.left = `${Math.round(left)}px`;

    if (placeBelow) {
      popEl.style.top = `${Math.round(rect.bottom + 8)}px`;
      popEl.style.bottom = 'auto';
    } else {
      popEl.style.top = 'auto';
      popEl.style.bottom = `${Math.round(vh - rect.top + 8)}px`;
    }
  };

  const buildChipListHtml = (ids) => ids.map((id) => {
    const hash = id.indexOf('#');
    const lbl = hash >= 0 ? id.slice(hash + 1) : id;
    return `<span class="flx-ref flx-cite" data-ref="${escHtml(id)}" data-ref-kind="cite" tabindex="0"><code>${escHtml(lbl)}</code></span>`;
  }).join(' ');

  // Older exports carry the original declaration, without per-use spans.
  // Only quote a call when its complete literal spelling occurs in that source.
  const literalCall = (anchor, owner) => {
    const name = anchor.getAttribute('data-call-name');
    if (!name || !owner) return null;
    const args = anchor.getAttribute('data-actual').split('\n');
    let text = '\\' + name;
    for (let i = 0; i < args.length; i += 1) {
      const prefix = '#' + (i + 1) + '  ';
      if (!args[i].startsWith(prefix)) return null;
      text += '{' + args[i].slice(prefix.length) + '}';
    }
    for (const line of owner.split('\n')) {
      const code = line.split('%', 1)[0];
      const start = code.indexOf(text);
      if (start >= 0) return code.slice(start, start + text.length);
    }
    return null;
  };

  const renderPopoverContent = (entry, decl) => {
    const el = entry.el;
    entry.tex = decl?.tex;
    const anchor = entry.anchorEl;
    const actual = anchor.getAttribute('data-actual');
    // v1 exports may only provide the original TeX of the containing statement.
    const owner = anchor.closest('.flx-decl')?.querySelector(':scope > .flx-source-tex')?.textContent
      || stack[entry.depth - 1]?.tex;
    const source = anchor.getAttribute('data-call-source') || literalCall(anchor, owner);
    const callSummary = source ? 'Call arguments and source' : 'Call arguments';
    const call = actual || source
      ? `<details class="flx-call"><summary>${callSummary}</summary>
          ${actual ? `<pre class="flx-source-tex"><code>${escHtml(actual)}</code></pre>` : ''}
          ${source ? `<small>Source expression</small>
            <pre class="flx-source-tex"><code>${escHtml(source)}</code></pre>` : ''}
        </details>` : '';
    if (!decl) {
      el.innerHTML = `
        <div class="flx-pop-head">
          <span class="flx-pop-depth">L${entry.depth + 1}</span>
          <code class="flx-pop-marker">${escHtml(entry.declId)}</code>
          <span class="flx-pop-controls">
            <button type="button" class="flx-pop-btn" data-pop-close aria-label="Close">×</button>
          </span>
        </div>
        ${call}
        ${entry.declId ? '<div class="flx-pop-missing">Declaration preview unavailable. Serve the site over HTTP.</div>' : ''}`;
      el.querySelector('[data-pop-close]').addEventListener('click', () => closeFromDepth(entry.depth, true));
      return;
    }

    el.className = `flx-popover flx-kind-${decl.slug || 'other'} is-visible`;
    const titleHtml = decl.title ? `<span class="flx-pop-title">(${decl.titleHtml || escHtml(decl.title)})</span>` : '';
    const selfBadge = entry.selfHead ? `<span class="flx-badge flx-badge-verified">Defined here</span>` : '';
    const modLinkHtml = decl.builtin
      ? `<span class="flx-pop-mod" title="Felix / HOTG built-in">foundation</span>`
      : decl.isVar
        ? `<a class="flx-pop-mod" href="${escHtml(declHref(decl.ownerDeclId))}" title="Owner declaration">${escHtml(decl.module)} ↗</a>`
        : `<a class="flx-pop-mod" href="${escHtml(declHref(decl.id))}" title="Jump to ${escHtml(decl.path)}:${decl.line}">${escHtml(decl.module)} ↗</a>`;
    const pinClass = entry.frozen ? 'flx-pop-btn is-pinned' : 'flx-pop-btn';
    const pinLabel = entry.frozen ? 'Pinned' : 'Pin';

    const footBtns = [];
    if (decl.proof) {
      footBtns.push(`<button type="button" class="flx-pop-btn" data-pop-tab="proof">Proof</button>`);
    }
    if (decl.tex) {
      footBtns.push(`<button type="button" class="flx-pop-btn" data-pop-tab="tex">TeX</button>`);
    }
    if (decl.refs && decl.refs.length) {
      footBtns.push(`<button type="button" class="flx-pop-btn" data-pop-tab="refs">Uses (${decl.refs.length})</button>`);
    }
    if (decl.used_by_count > 0) {
      footBtns.push(`<button type="button" class="flx-pop-btn" data-pop-tab="used">Used by (${decl.used_by_count})</button>`);
    }

    el.innerHTML = `
      <div class="flx-pop-head">
        <span class="flx-pop-depth" title="Trace depth ${entry.depth + 1}">L${entry.depth + 1}</span>
        <span class="flx-kind-pill flx-kind-${escHtml(decl.slug || 'other')}">${escHtml(decl.kind)}</span>
        <code class="flx-pop-marker">${escHtml(decl.marker)}</code>
        ${titleHtml}
        ${selfBadge}
        <span class="flx-pop-controls">
          ${modLinkHtml}
          <button type="button" class="${pinClass}" data-pop-pin>${pinLabel}</button>
          <button type="button" class="flx-pop-btn" data-pop-close aria-label="Close">×</button>
        </span>
      </div>
      <div class="flx-pop-body">${decl.stmt}</div>
      ${call}
      <div class="flx-pop-extra" data-pop-extra hidden></div>
      <div class="flx-pop-foot">
        ${footBtns.join('')}
        <span class="flx-pop-hint">Hover/click inside to trace deeper · Esc closes top</span>
      </div>`;

    // Wire popover header/footer controls without blocking nested [data-ref] delegation
    const extraEl = el.querySelector('[data-pop-extra]');
    let activeTab = null;
    el.addEventListener('click', (ev) => {
      const target = ev.target instanceof Element ? ev.target : null;
      if (!target) return;
      if (target.closest('[data-pop-close]')) {
        ev.stopPropagation();
        closeFromDepth(entry.depth, true);
        return;
      }
      const pinBtn = target.closest('[data-pop-pin]');
      if (pinBtn) {
        ev.stopPropagation();
        entry.frozen = !entry.frozen;
        el.setAttribute('data-frozen', entry.frozen ? 'true' : 'false');
        pinBtn.classList.toggle('is-pinned', entry.frozen);
        pinBtn.textContent = entry.frozen ? 'Pinned' : 'Pin';
        if (entry.frozen) freezeUpTo(entry.depth);
        return;
      }
      const tabBtn = target.closest('[data-pop-tab]');
      if (tabBtn && extraEl) {
        ev.stopPropagation();
        const tab = tabBtn.getAttribute('data-pop-tab');
        if (activeTab === tab) {
          activeTab = null;
          extraEl.hidden = true;
          extraEl.replaceChildren();
          tabBtn.classList.remove('is-pinned');
          return;
        }
        el.querySelectorAll('[data-pop-tab]').forEach((b) => b.classList.remove('is-pinned'));
        tabBtn.classList.add('is-pinned');
        activeTab = tab;
        if (tab === 'proof') {
          extraEl.innerHTML = `<div class="flx-proof-body">${decl.proof || ''}</div>`;
        } else if (tab === 'tex') {
          extraEl.innerHTML = `<pre class="flx-source-tex" style="margin:0"><code>${escHtml(decl.tex || '')}</code></pre>`;
        } else if (tab === 'refs') {
          extraEl.innerHTML = `<div class="flx-chip-list">${buildChipListHtml(decl.refs || [])}</div>`;
        } else if (tab === 'used') {
          const more = decl.used_by_count > (decl.used_by || []).length
            ? ` <span class="flx-muted">+${decl.used_by_count - decl.used_by.length} more</span>`
            : '';
          extraEl.innerHTML = `<div class="flx-chip-list">${buildChipListHtml(decl.used_by || [])}${more}</div>`;
        }
        extraEl.hidden = false;
        freezeUpTo(entry.depth);
      }
    });
  };

  const openPopover = async (triggerEl, pinned) => {
    const info = triggerKeyOf(triggerEl);
    if (!info) return;
    const declId = info.key;

    clearCloseTimer();
    const parentDepth = popoverDepthOf(triggerEl);
    const nextDepth = parentDepth + 1;

    // Duplicate / cycle guard: pulse existing open popover if already in stack
    // Two sibling calls to one declaration may differ in hidden arguments.
    const existingIdx = !declId ? -1 : stack.findIndex((s) =>
      s.depth < nextDepth && s.declId === declId &&
      s.anchorEl.getAttribute('data-actual') === triggerEl.getAttribute('data-actual') &&
      s.anchorEl.getAttribute('data-call-source') === triggerEl.getAttribute('data-call-source'));
    if (existingIdx !== -1) {
      if (pinned) freezeUpTo(existingIdx);
      closeFromDepth(existingIdx + 1, false);
      const ex = stack[existingIdx].el;
      ex.classList.remove('is-pulsing');
      void ex.offsetWidth;
      ex.classList.add('is-pulsing');
      return;
    }

    // If this exact anchor already owns the layer at nextDepth, just update pin state
    if (stack[nextDepth] && stack[nextDepth].anchorEl === triggerEl) {
      if (pinned) freezeUpTo(nextDepth);
      if (document.activeElement === triggerEl) stack[nextDepth].el.querySelector('.flx-call summary')?.focus();
      return;
    }

    // Replace any sibling layers at or above `nextDepth`
    closeFromDepth(nextDepth, true);
    if (pinned && parentDepth >= 0) {
      freezeUpTo(parentDepth);
    }

    seq += 1;
    const popId = `flx-popover-${seq}`;
    const el = document.createElement('div');
    el.className = 'flx-popover';
    el.setAttribute('role', 'dialog');
    el.setAttribute('data-popover-id', popId);
    el.setAttribute('data-depth', String(nextDepth));
    el.setAttribute('data-decl-id', declId);
    el.setAttribute('data-frozen', pinned ? 'true' : 'false');
    el.style.zIndex = String(BASE_Z_INDEX + nextDepth);
    el.innerHTML = `<div class="flx-pop-loading">Loading <code>${escHtml(info.raw)}</code>…</div>`;

    document.body.appendChild(el);
    positionPopover(el, triggerEl, nextDepth);
    triggerEl.classList.add('is-anchor-open');

    const entry = {
      id: popId,
      declId,
      depth: nextDepth,
      anchorEl: triggerEl,
      frozen: pinned,
      selfHead: Boolean(info.selfHead),
      el,
    };
    stack.push(entry);
    requestAnimationFrame(() => el.classList.add('is-visible'));

    try {
      const decl = info.type === 'call' ? null :
        info.type === 'var' ? await loadVarCard(info.raw) : await loadDecl(info.raw);
      // Verify entry wasn't closed while fetching
      if (stack[entry.depth] !== entry) return;
      renderPopoverContent(entry, decl);
      positionPopover(el, triggerEl, nextDepth);
      if (pinned && document.activeElement === triggerEl) el.querySelector('.flx-call summary')?.focus();
    } catch (_) {
      if (stack[entry.depth] !== entry) return;
      renderPopoverContent(entry, null);
    }
  };

  // Global delegated hover / click / keyboard listeners — works at ANY stack depth
  document.addEventListener('pointerover', (ev) => {
    const target = ev.target instanceof Element ? ev.target : null;
    if (!target) return;

    const refEl = closestTrigger(target);
    setHoveredRef(refEl);

    const insideDepth = popoverDepthOf(target);
    if (insideDepth >= 0) {
      clearCloseTimer();
      if (!refEl) {
        clearOpenTimer();
        if (stack.length > insideDepth + 1) {
          scheduleCloseAbove(insideDepth);
        }
        return;
      }
    }

    if (!refEl) {
      clearOpenTimer();
      if (stack.length > 0) scheduleCloseAbove(-1);
      return;
    }

    clearCloseTimer();
    const triggerDepth = popoverDepthOf(refEl);
    const childDepth = triggerDepth + 1;
    if (stack[childDepth] && stack[childDepth].anchorEl === refEl) {
      return;
    }
    if (pendingTrigger === refEl) return;
    clearOpenTimer();
    pendingTrigger = refEl;
    openTimer = setTimeout(() => {
      openTimer = 0;
      const trig = pendingTrigger;
      pendingTrigger = null;
      if (trig && trig.isConnected) {
        openPopover(trig, false);
      }
    }, HOVER_OPEN_DELAY_MS);
  });

  document.addEventListener('pointerout', (ev) => {
    const target = ev.target instanceof Element ? ev.target : null;
    const related = ev.relatedTarget instanceof Element ? ev.relatedTarget : null;
    if (!related) {
      setHoveredRef(null);
      clearOpenTimer();
      if (stack.length > 0) scheduleCloseAbove(-1);
      return;
    }
    if (target && closestTrigger(target) && !closestTrigger(related)) {
      setHoveredRef(null);
      clearOpenTimer();
    }
    const relDepth = popoverDepthOf(related);
    if (relDepth === -1 && !closestTrigger(related) && stack.length > 0) {
      scheduleCloseAbove(-1);
    }
  });

  document.addEventListener('click', (ev) => {
    const target = ev.target instanceof Element ? ev.target : null;
    if (!target) return;

    const refEl = closestTrigger(target);
    if (refEl) {
      const declId = refEl.getAttribute('data-ref');
      if (declId && !declId.startsWith('builtin#') && (ev.metaKey || ev.ctrlKey || ev.shiftKey || ev.button === 1)) {
        window.location.href = declHref(declId);
        return;
      }
      ev.preventDefault();
      ev.stopPropagation();
      clearOpenTimer();
      openPopover(refEl, true);
      return;
    }

    if (stack.length > 0 && !target.closest('.flx-popover')) {
      closeFromDepth(0, true);
    }
  });

  window.addEventListener('resize', () => {
    for (const entry of stack) {
      if (entry.anchorEl.isConnected) {
        positionPopover(entry.el, entry.anchorEl, entry.depth);
      }
    }
  });

  // -------------------------------------------------------------------------
  // Global Search Modal (Ctrl+K / Cmd+K / '/')
  // -------------------------------------------------------------------------
  const modal = document.getElementById('flx-search-modal');
  const searchInput = document.getElementById('flx-search-input');
  const searchResults = document.getElementById('flx-search-results');
  const openSearchBtns = [
    document.getElementById('flx-open-search'),
    document.getElementById('flx-hero-search'),
  ].filter(Boolean);

  let flatIndex = null;
  let selectedIdx = 0;

  const ensureSearchIndex = async () => {
    if (flatIndex) return flatIndex;
    const manifest = await loadManifest();
    const entries = [];
    for (const m of manifest.modules || []) {
      entries.push({
        type: 'mod',
        id: m[0],
        label: m[0],
        labelLower: m[0].toLowerCase(),
        title: m[1] || '',
        titleHtml: m[3],
        titleLower: (m[1] || '').toLowerCase(),
        kind: 'Module',
        mod: `${m[2]} decls`,
        href: `${ROOT}library/${m[0]}.html`,
      });
    }
    const decls = manifest.decls || {};
    for (const id of Object.keys(decls)) {
      if (id.startsWith('builtin#')) continue;
      const d = decls[id];
      const kind = d[1] || 'Decl';
      const marker = d[2] || id;
      const title = d[3] || '';
      const mod = d[4] || '';
      entries.push({
        type: 'decl',
        id,
        label: marker,
        labelLower: marker.toLowerCase(),
        title,
        titleHtml: d[5],
        titleLower: title.toLowerCase(),
        kind,
        mod,
        href: declHref(id),
      });
    }
    flatIndex = entries;
    return flatIndex;
  };

  const openSearch = async () => {
    if (!modal || !searchInput || !searchResults) return;
    modal.hidden = false;
    searchInput.value = '';
    searchInput.focus();
    searchResults.innerHTML = '<div class="flx-search-empty">Type to search declarations and modules…</div>';
    try { await ensureSearchIndex(); } catch (_) {
      searchResults.innerHTML = '<div class="flx-search-empty">Could not load search index (serve via HTTP).</div>';
    }
  };

  const closeSearch = () => {
    if (modal) modal.hidden = true;
  };

  const renderSearchMatches = async (rawQuery) => {
    if (!searchResults) return;
    const q = rawQuery.trim().toLowerCase();
    if (!q) {
      searchResults.innerHTML = '<div class="flx-search-empty">Type to search declarations and modules…</div>';
      return;
    }
    const index = await ensureSearchIndex();
    const exact = [];
    const prefix = [];
    const substr = [];
    for (const item of index) {
      if (item.labelLower === q) exact.push(item);
      else if (item.labelLower.startsWith(q)) prefix.push(item);
      else if (item.labelLower.includes(q) || item.titleLower.includes(q) || item.id.toLowerCase().includes(q)) {
        substr.push(item);
      }
      if (exact.length + prefix.length >= 60) break;
    }
    const matches = exact.concat(prefix, substr).slice(0, 50);
    selectedIdx = 0;
    if (!matches.length) {
      searchResults.innerHTML = `<div class="flx-search-empty">No results for “${escHtml(rawQuery)}”.</div>`;
      return;
    }
    searchResults.innerHTML = matches.map((m, i) => `
      <a class="flx-search-item${i === 0 ? ' is-selected' : ''}" href="${escHtml(m.href)}">
        <span class="flx-search-left">
          <span class="flx-kind-pill">${escHtml(m.kind)}</span>
          <code>${escHtml(m.label)}</code>
          ${m.title ? `<span class="flx-search-title">${m.titleHtml || escHtml(m.title)}</span>` : ''}
        </span>
        <span class="flx-search-mod">${escHtml(m.mod)}</span>
      </a>`).join('');
  };

  for (const btn of openSearchBtns) btn.addEventListener('click', openSearch);
  if (modal) {
    modal.addEventListener('click', (ev) => {
      if (ev.target === modal) closeSearch();
    });
  }
  if (searchInput) {
    searchInput.addEventListener('input', () => renderSearchMatches(searchInput.value));
    searchInput.addEventListener('keydown', (ev) => {
      const items = searchResults ? Array.from(searchResults.querySelectorAll('.flx-search-item')) : [];
      if (!items.length) return;
      if (ev.key === 'ArrowDown') {
        ev.preventDefault();
        items[selectedIdx]?.classList.remove('is-selected');
        selectedIdx = (selectedIdx + 1) % items.length;
        items[selectedIdx]?.classList.add('is-selected');
        items[selectedIdx]?.scrollIntoView({ block: 'nearest' });
      } else if (ev.key === 'ArrowUp') {
        ev.preventDefault();
        items[selectedIdx]?.classList.remove('is-selected');
        selectedIdx = (selectedIdx - 1 + items.length) % items.length;
        items[selectedIdx]?.classList.add('is-selected');
        items[selectedIdx]?.scrollIntoView({ block: 'nearest' });
      } else if (ev.key === 'Enter') {
        ev.preventDefault();
        const active = items[selectedIdx];
        if (active) window.location.href = active.getAttribute('href');
      }
    });
  }

  // Global keyboard shortcuts
  document.addEventListener('keydown', (ev) => {
    if ((ev.ctrlKey || ev.metaKey) && ev.key.toLowerCase() === 'k') {
      ev.preventDefault();
      if (modal && !modal.hidden) closeSearch();
      else openSearch();
      return;
    }
    if (ev.key === '/' && !(ev.target instanceof HTMLInputElement || ev.target instanceof HTMLTextAreaElement)) {
      ev.preventDefault();
      openSearch();
      return;
    }
    if (ev.key === 'Escape') {
      if (modal && !modal.hidden) {
        ev.preventDefault();
        closeSearch();
        return;
      }
      if (ev.shiftKey) {
        if (stack.length) {
          ev.preventDefault();
          closeFromDepth(0, true);
        }
        return;
      }
      if (popTopLayer()) {
        ev.preventDefault();
      }
      return;
    }
    if ((ev.key === 'Enter' || ev.key === ' ') && document.activeElement instanceof Element) {
      const refEl = closestTrigger(document.activeElement);
      if (refEl && document.activeElement === refEl) {
        ev.preventDefault();
        openPopover(refEl, true);
      }
    }
  });
})();
