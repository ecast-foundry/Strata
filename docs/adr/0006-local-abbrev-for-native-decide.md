# ADR 0006: Local `abbrev` for `native_decide` cross-module access

## Status
Accepted

## Context

`native_decide` evaluates a proposition by compiling it to native code and
executing it. The compilation step requires that every constant appearing in
the proposition has a **native implementation** (IR).

Even with `supportInterpreter := true` (ADR-0005), there is a subtle issue:
when a `def` is defined in module `A` and used in module `B`, `native_decide`
in `B` may fail to access `A`'s IR, even if `A` is imported. The error is:

```
(interpreter) IR of declaration 'Foo.bar' not available;
this may point to a missing `meta` check in a metaprogram
```

This is a known limitation of Lean 4's module system: `native_decide`
uses a `meta` context that does not always see cross-module declarations.

**Alternatives considered**:

1. **Move all definitions to the file where they are used.** Rejected:
   defeats modularity.
2. **Mark definitions `@[implemented_by]`.** Rejected: manual, error-prone.
3. **Duplicate the definitions locally as `abbrev`.** Accepted:
   `abbrev` is inlined at each use site, so `native_decide` sees the
   body, not the (opaque) declaration.

## Decision

In files that use `native_decide` on definitions from other modules,
duplicate the relevant definitions locally as `abbrev`. Examples:

**In `Burnside/Marks.lean`:**

```lean
-- Local copy of `allFuns` (from `Instances/JAM/ClosedForms.lean`)
abbrev allFunsLocal : (n : ℕ) → List (Fin n → Fin 3)
  | 0 => [fun i => i.elim0]
  | n + 1 => ...

-- Local copy of `mkRow` (from `Instances/JAM/ValidRows.lean`)
abbrev mkRowL {A : Type} (a b c : Token A) : Fin 3 → Token A :=
  fun i => if i = 0 then a else if i = 1 then b else c

-- Local copies of the group representatives
abbrev repE_L : GBool := (pIdL, false)
-- ...
```

**In `Burnside/Enumeration.lean`:**

The `burnsideSum*` and `closedFormNum*` functions are defined locally
(no cross-module dependency).

## Consequences

### Positive

- `native_decide` works: the definitions are inlined, so the compiler
  sees the full body.
- No manual `@[implemented_by]` annotations.
- Local duplicates are clearly marked with a suffix (`_L` for "local"),
  making it obvious they are workarounds.

### Negative

- Code duplication: the local `abbrev` and the original `def` must be kept
  in sync. If the original changes, the local copy must change too.
- Readers must know that `repE` (global) and `repE_L` (local) are the same
  value. This is documented in comments.

### Neutral

- The duplication is confined to the files that use `native_decide`. The
  `Core/` and `Orbits/` modules are unaffected.
- Once Lean 4 fixes the cross-module `native_decide` issue (if ever), the
  local copies can be removed. This is tracked by a TODO in the affected
  files.

## References

- Lean 4 issue tracker (cross-module `native_decide`).
- `ColumnarGSets/Burnside/Marks.lean` (local `allFunsLocal`, `mkRowL`,
  `repE_L`, etc.).
- `ColumnarGSets/Burnside/Enumeration.lean` (local `burnsideSum*`).
- Related: [ADR-0005](0005-support-interpreter.md).

## Changelog

- 2026-12-01: superseded. The library no longer uses `native_decide`; the local `_L` copies of `Burnside/Marks.lean` and `Burnside/Enumeration.lean` were removed with the numerical checks they served (now corollaries on the formal model, kernel decisions).
