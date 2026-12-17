# Lean proofs of Theorems 1 and 2 and Corollaries 3 to 5

Lean 4.36.0, Mathlib v4.36.0 (exact versions in `lean-toolchain` and `lake-manifest.json`). `lake exe cache get`, then `lake build`.

Everything holds for machines of every size and all payoffs T > R > P > S with 2R > T + S.

| Paper | Lean | File |
|---|---|---|
| Theorem 1, lambda_3 | `lam3_eq`, `lam3_isLUB` | Main |
| Theorem 1, size bound | `spe_size` | Main |
| Theorem 1, lambda_4 | `lam4_eq`, `lam4_isLUB`, `lam4_isGreatest` | NashMain |
| formula for lambda_2 | `lam2_eq`, `lam2_isLUB` | NashMain |
| Theorem 2(a), size bound | `spe_iff`, `spe_bound` | Main, Upper |
| Theorem 2(b) | `ne_iff` | NashMain |
| Corollary 3 | `spe_two_prices`, `ne_two_prices` | Main, NashMain |
| Corollary 4 | `lam4_closed`, `lam2_compare` | NashMain |
| Corollary 5 | `ne_second` | NashMain |

**Not covered:** Section 7 of the paper, and remarks and examples in the text.

**Nothing is assumed.** The structure theorem of Abreu and Rubinstein (1988) is not used; the facts needed are proved from the definitions. So the formal proofs differ in places from those in the paper (see Appendix I). They confirm the theorems, not every sentence of the paper's proofs.

**Audit** (`MemoryCost/Audit.lean`): prints the axioms behind each theorem, gives the values for the payoffs (5,3,1,0), and proves that four slightly changed versions of Theorem 2(b) are false. The compiled proofs were also accepted by `leanchecker` and `leanchecker-paranoid`, which come with Lean.

**What to read:** Lean cannot check that the definitions say what is meant. They are in `Defs.lean` and `NashDefs.lean`, about 120 lines. They have not yet been reviewed by an outside mathematician.

Other files: `Average` (long-run averages), `Cycles` (cycles and merging of states), `Upper` (upper limit, semi-perfect), `Lasso` (best replies as rules), `NashUpper` (upper limit, Nash).

The repository incrediblecrab/armchair-mathematics has an earlier Lean proof for equal prices and 2P <= R + S. Its description suggested some proof ideas (best replies as paths into a cycle, merging states, potentials). None of its code is used.
