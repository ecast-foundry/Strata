# ADR 0005: `lean_exe` with `supportInterpreter := true`

## Status
Superseded (2026-12-01): no `native_decide` is left, the `lean_exe` and `Main.lean` were removed.

Originally: Accepted

## Context

`native_decide` requires that every definition involved in the computation
has **native implementation** (compiled to machine code, not interpreted).
In Lean 4, this is achieved by adding a `lean_exe` to the `lakefile.toml`
with `supportInterpreter := true`, which compiles the entire library with
native IR.

Without this, `native_decide` fails with errors like:

```
Could not find native implementation of external declaration 'Foo.bar._redArg'
```

**Alternatives considered**:

1. **Use `decide` (kernel reduction) instead of `native_decide`.**
   Rejected: `decide` is much slower; for `numOrbitsPL 8` it would take
   hours or days.
2. **Mark every definition `@[implemented_by]` manually.** Rejected:
   too invasive, error-prone, and does not cover all dependencies.
3. **Add a `lean_exe` with `supportInterpreter := true`.** Accepted.

## Decision

Add a `lean_exe` to `lakefile.toml`:

```toml
[[lean_exe]]
name = "columnar_gsets_main"
root = "Main"
supportInterpreter = true
```

And `Main.lean` in the root:

```lean
import ColumnarGSets

def main : IO Unit := pure ()
```

The `import ColumnarGSets` is what forces the entire library (and its
dependencies) to be compiled with interpreter support.

Build command:

```bash
lake build ColumnarGSets columnar_gsets_main
```

(Not just `lake build ColumnarGSets`: the `lean_exe` target is what enables
the interpreter.)

## Consequences

### Positive

- `native_decide` works for all numerical computations.
- The build is reproducible: anyone running `lake build ColumnarGSets columnar_gsets_main`
  gets the same result.
- `Main.lean` is a 3-line file; negligible overhead.

### Negative

- The build is **slower** the first time (compiles Mathlib with IR, ~5-15 min).
  Subsequent builds are cached.
- The `lean_exe` target is required for `native_decide`. Running only
  `lake build ColumnarGSets` will fail on `native_decide` calls.
- The `supportInterpreter` flag is a Lean 4 feature; it is not portable to
  Lean 3.

### Neutral

- CI must use the full target (`ColumnarGSets columnar_gsets_main`), not
  just `ColumnarGSets`. See `.github/workflows/`.

## References

- Lean 4 documentation on `lean_exe` and `supportInterpreter`.
- `lakefile.toml`.
- `Main.lean`.
- Related: [ADR-0001](0001-use-bool-for-jamk.md),
  [ADR-0004](0004-kappa-computable.md),
  [ADR-0008](0008-chain-to-nat-list.md).

## Changelog

- 2026-12-01: superseded. The library no longer uses `native_decide`, so the
  interpreter target is not needed; `[[lean_exe]]` and `Main.lean` were
  removed and the build command is `lake build ColumnarGSets`.
