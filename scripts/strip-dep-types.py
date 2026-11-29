#!/usr/bin/env python3
"""Replace a crate's re-declared workspace-dependency types by the dependency's own (extract.sh).

Aeneas re-declares every type a crate uses from a workspace dependency inside the crate's own
namespace (e.g. `jam_recomp_arm64.jam_pvm.instr.Instr`). Those would be different Lean types from
the dependency's extraction (`jam_pvm.instr.Instr`), so the dependency's proofs would not apply,
and their global instances clash. This step, run by scripts/extract.sh right after Aeneas:

1. finds each declaration block in the crate's Types.lean whose doc header names a workspace crate
   already extracted (`/-- [jam_pvm::...]`, or `/-- Trait declaration: [jam_collections::...]`
   for a dependency's trait that the crate implements);
2. **checks** that the dependency's own Generated/<Dep>/Types.lean has the block with the same Rust
   path and that the two declarations are textually identical modulo the namespace prefix
   (`jam_pvm.` in the copy), the `rust_type` and `rust_trait` attributes, the doc comment and line
   wrapping, and fails otherwise;
3. deletes the block and imports `Generated.<Dep>.Types`;
4. **checks** that nothing left in the crate's Types.lean or Funs.lean declares a name under a
   dependency's prefix, so every reference `jam_pvm.X` inside `namespace <crate>` resolves to the
   root name, i.e. the dependency's own definition.

Usage: strip-dep-types.py <lean dir> <crate module> <dep_ns:DepModule>...
Deterministic; never a hand edit. Exits non-zero on any check failure.
"""
import re
import sys

lean_dir, crate_mod, *dep_specs = sys.argv[1:]
deps = dict(spec.split(":") for spec in dep_specs)  # namespace -> Lean module directory

HEADER = re.compile(r"\s*/-- (?:Trait declaration: )?\[([a-z_0-9]+)::([^\]]+)\]")


def blocks(text):
    return text.split("\n\n")


def body(block):
    """The declaration without its doc comment, normalised."""
    end = block.index("-/") + 2 if "-/" in block else 0
    decl = block[end:]
    decl = re.sub(r',?\s*rust_type\s*"[^"]*"', "", decl)  # the rust_type attribute
    decl = re.sub(r'@\[rust_trait\s+"[^"]*"(?:\s*\([^()]*\))?\]', "", decl)  # the rust_trait attribute
    decl = re.sub(r"@\[\s*\]", "", decl)
    decl = decl.replace("@[ ", "@[")
    return " ".join(decl.split())


def fail(msg):
    sys.exit(f"strip-dep-types: {crate_mod}: {msg}")


types_path = f"{lean_dir}/Generated/{crate_mod}/Types.lean"
text = open(types_path).read()
dep_blocks = {}  # (ns, rust path) -> normalised body
for ns, mod in deps.items():
    try:
        dep_text = open(f"{lean_dir}/Generated/{mod}/Types.lean").read()
    except FileNotFoundError:
        continue
    for b in blocks(dep_text):
        m = HEADER.match(b)
        if m and m.group(1) == ns:
            dep_blocks[(ns, m.group(2))] = body(b)

kept, used = [], []
for b in blocks(text):
    m = HEADER.match(b)
    if m and m.group(1) in deps:
        ns, path = m.group(1), m.group(2)
        if (ns, path) not in dep_blocks:
            fail(f"{ns}::{path} is not declared in Generated/{deps[ns]}/Types.lean")
        mine = body(b).replace(f"{ns}.", "")
        if mine != dep_blocks[(ns, path)]:
            fail(f"{ns}::{path} differs from Generated/{deps[ns]}/Types.lean:\n  {mine}\n  {dep_blocks[(ns, path)]}")
        if ns not in used:
            used.append(ns)
        continue
    kept.append(b)

out = "\n\n".join(kept)
if used:
    imports = "".join(f"public import Generated.{deps[ns]}.Types\n" for ns in used)
    out = out.replace("public import Aeneas\n", "public import Aeneas\n" + imports, 1)
open(types_path, "w").write(out)

# Trait implementations of a dependency (`/-- Trait implementation: [jam_collections::{impl ...}]`)
# that Aeneas re-emits in the crate's Funs.lean when the crate uses them (e.g. `Key for u32` in a
# `SortedMap<u32, _>`). The same checks as for types: the dependency's Funs.lean must have the block
# with the same Rust path, textually identical modulo the namespace prefix, the `rust_trait_impl`
# attribute and the doc comment. The copy is deleted, and each reference to its name (Aeneas names an
# impl on a primitive type without the crate prefix, e.g. `U32.Insts.Jam_collectionsKey`) is
# qualified with the dependency's namespace, so it resolves to the dependency's definition.
IMPL = re.compile(r"\s*/-- Trait implementation: \[([a-z_0-9]+)::([^\]]+)\]")
DEFNAME = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)*def\s+([^\s:(]+)", re.M)


def impl_body(block):
    b = re.sub(r",?\s*rust_trait_impl\s*\"[^\"]*\"", "", body(block))
    return " ".join(b.split())


funs_path = f"{lean_dir}/Generated/{crate_mod}/Funs.lean"
try:
    funs = open(funs_path).read()
except FileNotFoundError:
    funs = None
renamed = {}  # name in the crate -> qualified dependency name
if funs is not None:
    dep_impls = {}
    for ns, mod in deps.items():
        try:
            dep_funs = open(f"{lean_dir}/Generated/{mod}/Funs.lean").read()
        except FileNotFoundError:
            continue
        for b in blocks(dep_funs):
            m = IMPL.match(b)
            if m and m.group(1) == ns:
                dep_impls[(ns, m.group(2))] = impl_body(b)
    kept_f = []
    for b in blocks(funs):
        m = IMPL.match(b)
        if m and m.group(1) in deps:
            ns, path = m.group(1), m.group(2)
            if (ns, path) not in dep_impls:
                fail(f"trait impl {ns}::{path} is not in Generated/{deps[ns]}/Funs.lean")
            mine = impl_body(b).replace(f"{ns}.", "")
            if mine != dep_impls[(ns, path)]:
                fail(f"trait impl {ns}::{path} differs from Generated/{deps[ns]}/Funs.lean:\n  {mine}\n  {dep_impls[(ns, path)]}")
            name = DEFNAME.search(b).group(1)
            renamed[name] = name if name.startswith(f"{ns}.") else f"{ns}.{name}"
            continue
        kept_f.append(b)
    funs = "\n\n".join(kept_f)
    for old, new in renamed.items():
        if old != new:
            funs = re.sub(r"(?<![A-Za-z0-9_.'])" + re.escape(old) + r"(?![A-Za-z0-9_'])", new, funs)
    open(funs_path, "w").write(funs)

decl = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)*(?:noncomputable\s+)?(?:structure|inductive|def|abbrev|class|instance|theorem|opaque|axiom)\s+([^\s:(]+)", re.M)
for f in ("Types", "Funs"):
    try:
        src = open(f"{lean_dir}/Generated/{crate_mod}/{f}.lean").read()
    except FileNotFoundError:
        continue
    for name in decl.findall(src):
        for ns in deps:
            if name.startswith(f"{ns}."):
                fail(f"{f}.lean still declares {name}, which would shadow the dependency's {name}")
print(f"strip-dep-types: {crate_mod}: replaced {len(blocks(text)) - len(kept)} dependency types "
      f"and {len(renamed)} dependency trait impls from {', '.join(used) or 'none'}")
