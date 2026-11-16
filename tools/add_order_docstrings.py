#!/usr/bin/env python3

#!/usr/bin/env python3
"""Add declaration docstrings to Core/Order.lean.

Idempotent (safe to re-run). Only inserts lines; never deletes.
Fails loudly if any target declaration is not found.
"""
import sys
from pathlib import Path

DOCSTRINGS = [
    ("def piLexLe [LinearOrder A]",
     "/-- Computable lexicographic comparison on `Fin n → A`.\n\n  `piLexLe a b = true` if and only if `a ≤ b` in the lexicographic\n  order induced by the `LinearOrder A`. For `n = 0`, the unique\n  function is the minimum, so the result is `true`. For `n > 0`, the\n  comparison of `a` and `b` is decided by the first coordinate where\n  they differ; if `a 0 = b 0`, the comparison recurses on the tail. -/"),

    ("lemma piLexLe_refl [LinearOrder A]",
     "/-- `piLexLe` is reflexive. -/"),

    ("lemma piLexLe_antisymm [LinearOrder A]",
     "/-- `piLexLe` is antisymmetric: if `a ≤ b` and `b ≤ a`, then `a = b`. -/"),

    ("lemma piLexLe_total [LinearOrder A]",
     "/-- `piLexLe` is total: for every `a, b`, either `a ≤ b` or `b ≤ a`. -/"),

    ("lemma piLexLe_trans [LinearOrder A]",
     "/-- `piLexLe` is transitive: if `a ≤ b` and `b ≤ c`, then `a ≤ c`. -/"),

    ("def chainLexLe_go [LinearOrder A]",
     "/-- Computable lexicographic comparison on `Chain A r k`, by recursion\n  on `k`. At each step, the first rows of `a` and `b` are compared with\n  `piLexLe`; if they are `piLexLe`-equal, the comparison recurses on the\n  tails.\n\n  This is the implementation underlying `chainLexLe`, kept as a\n  separate definition so that its recursion on `k` is explicit and can\n  be unfolded with `chainLexLe_go_succ`. -/"),

    ("lemma chainLexLe_go_succ [LinearOrder A]",
     "/-- Unfolding lemma for `chainLexLe_go` at `m + 1`.\n\n  This is a `rfl`-lemma: the right-hand side is definitionally equal to\n  the left-hand side. It is registered separately so that `rw` can\n  rewrite `chainLexLe_go (m+1) a b` into the nested `if` expression. -/"),

    ("def chainLexLe [LinearOrder A]",
     "/-- Computable lexicographic comparison on `Chain A r k`.\n\n  `chainLexLe a b = true` if and only if `a ≤ b` in the lexicographic\n  order on chains, induced by `piLexLe` on rows. This is the order `s`\n  of paper §4, Def. 4.7. -/"),

    ("lemma chainLexLe_refl [LinearOrder A]",
     "/-- `chainLexLe` is reflexive. -/"),

    ("lemma chainLexLe_go_antisymm [LinearOrder A]",
     "/-- `chainLexLe_go` is antisymmetric. -/"),

    ("lemma chainLexLe_go_total [LinearOrder A]",
     "/-- `chainLexLe_go` is total. -/"),

    ("lemma chainLexLe_go_trans [LinearOrder A]",
     "/-- `chainLexLe_go` is transitive. -/"),

    ("lemma chainLexLe_antisymm [LinearOrder A]",
     "/-- `chainLexLe` is antisymmetric. -/"),

    ("lemma chainLexLe_total [LinearOrder A]",
     "/-- `chainLexLe` is total. -/"),

    ("lemma chainLexLe_trans [LinearOrder A]",
     "/-- `chainLexLe` is transitive. -/"),

    ("instance [LinearOrder A] : LinearOrder (Chain A r k)",
     "/-- The `LinearOrder (Chain A r k)` instance, induced by `chainLexLe`.\n\n  This instance is **computable** (unlike `LinearOrder.lift'` via\n  `Fintype.equivFin`, which is `noncomputable`). It is what allows\n  `native_decide` to be used on `κ` and on downstream computations. -/"),
]

path = Path("ColumnarGSets/Core/Order.lean")
if not path.exists():
    sys.exit(f"Error: {path} not found. Run from repo root.")

text = path.read_text()
lines = text.split("\n")
inserted = 0
skipped = 0

for signature, docstring in DOCSTRINGS:
    # Check if docstring already present (idempotent)
    if docstring in text:
        skipped += 1
        continue
    # Find the line that starts with the signature
    matches = [i for i, line in enumerate(lines) if line.startswith(signature)]
    if len(matches) != 1:
        sys.exit(f"Error: expected 1 match for `{signature}`, found {len(matches)}")
    idx = matches[0]
    doc_lines = docstring.split("\n")
    for offset, doc_line in enumerate(doc_lines):
        lines.insert(idx + offset, doc_line)
    inserted += 1

path.write_text("\n".join(lines))
print(f"Inserted {inserted} docstrings, skipped {skipped} (already present).")

# Sanity check: only insertions vs git HEAD
import subprocess
diff = subprocess.run(
    ["git", "diff", "--stat", str(path)],
    capture_output=True, text=True
).stdout
print(f"\nDiff stat:\n{diff}")
print("Expect: only insertions (+, no -). If deletions appear, run:")
print(f"  git restore {path}")
