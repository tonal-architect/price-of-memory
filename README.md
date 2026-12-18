# The price of memory in the repeated prisoner's dilemma

Paper, programs and Lean proofs for "The price of memory in the repeated prisoner's dilemma: exact cost thresholds for finite automata" (Michael Bushko, 2026), https://doi.org/10.5281/zenodo.25318176, version 1.1 (all-versions DOI). Project repository at https://github.com/tonal-architect/price-of-memory.

Two players repeat the prisoner's dilemma forever. Their strategies are small machines, and each player pays for every state of memory. How high can the price be before every equilibrium yields the mutual-defection payoff? The paper gives exact answers for Nash equilibrium and for semi-perfect equilibrium, also when the two players pay different or increasing prices.

## What is whose

- The question, the conjectured formulas, the formula for lambda_2 and the equilibria that reach the limits are due to O. Muhammad and A. M. Joseph (arXiv:2611.36033).
- The Nash formula for 2P <= R + S and equal prices was first proved in the repository incrediblecrab/armchair-mathematics (4 December 2026, with a Lean proof).
- I-W. Tseng (doi:10.5281/zenodo.25175446) proved the semi-perfect formula on part of the payoff range.
- The paper explains what is new to the author's knowledge.

## Contents

| Folder | What it is |
|---|---|
| `paper/` | `paper.pdf`, its LaTeX source, and the program that draws the figures |
| `lean/` | Lean 4 proofs of Theorems 1 and 2 and Corollaries 3 to 5 (see `lean/README.md`) |
| `code/` | the computer checks of Appendix H |

## Changes in 1.1

The original common scale did not represent every joint period. The revised programs use exact ratios and a separate integer threshold test. All ten published entries agree, as does the six-state example. The search no longer shares a mutable bound between parallel iterations. The start-up script resolves its sibling verifier by file path, checks its exit status and compares the answers. The formal sources are unchanged. OpenAI Codex (GPT-6) performed these corrections and checks, rebuilt the project and revised the exposition.

## Check the Lean proofs

Install Lean through elan (https://lean-lang.org). Then, inside `lean/`:

    lake exe cache get
    lake build

The first command downloads the prebuilt library Mathlib (several GB). The build must end with "Build completed successfully". It prints the axioms behind each theorem, which must be only `propext`, `Classical.choice` and `Quot.sound`. To see what is claimed, read `MemoryCost/Defs.lean`, `MemoryCost/NashDefs.lean` and the theorem statements in `MemoryCost/Main.lean` and `MemoryCost/NashMain.lean`.

## Run the computer checks

Python 3 with the packages `numpy`, `numba` and `scipy`. Run inside `code/`:

| Command | What it checks |
|---|---|
| `python verify_exact.py 3 600` | Theorem 1 against every pair of machines with up to 3 states (add-on: `4 400`, much slower) |
| `python test_steps.py` | the deviations used in the proofs, on random machines with up to 12 states |
| `python extend/convex_check.py 3 300` | Theorem 2 with random convex costs (`4 60` for 4 states, slower) |
| `python extend/example_and_startup.py` | the example with cheaper additional memory; start-up states in small equilibria |
| `python extend/startup.py` | start-up states in all opposite-diagonal equilibria up to 4 states |
| `python extend/v3_checks.py block` (or `mixed`, `size3`) | Lemma 16 (Theorem 14; Theorem 10 for 3 states) |
| `python extend/v3_more.py` | Theorem 10 for 4 states; Theorems 12 and 13 in floating-point arithmetic |
| python extend/sizes.py | maximize the price for both printed games, all ten entries |
| python extend/exact_sizes.py | independently test attainment and exclude higher prices |
| python extend/period17.py | reproduce the old scaling discrepancy and test the correction |
| `python extend/warmup_example.py` | Theorem 11; a second program for it is below |
| `python extend/warmup_lp.py 2,3,4` | the search described in open problem 2 (`5` for cycle length 5) |
| `python extend/mistakes2.py 2 0.001 30` | the search described in open problem 3 |

The five text files in code/ record the revised runs of sizes, exact_sizes, period17, v3_more and warmup_example. Run with assertions enabled. Tested with Python 3.12, NumPy 2.5.5, Numba 0.68.1 and SciPy 1.18.1. The size search accepts a comma-separated subset of 2 through 6 as an optional argument. Its command-line defaults cover the two printed games. For other valid integer games with payoffs of absolute value at most one million, use size_value(n, (T,R,P,S)) in sizes.py. The separate threshold test is specialized to the table.

Theorem 11 again, with a program that shares no code with the first (state 5 is the start-up state, called 0 in the paper):

    python extend/warmup_verify.py "([[0,0,1,1,1,1],[[1,1],[5,2],[3,5],[4,1],[0,1],[1,5]]],[[1,1,0,0,0,0],[[1,0],[2,5],[5,3],[0,4],[0,0],[5,1]]],[[7,-1],[14,0]],5,6)"

It must print the best payoffs of replies with 1 to 6 states: 7, 7, 7, 54/7, 54/7, 8 and 3, 13/3, 13/3, 31/7, 31/7, 5. The first run of a program is slower, because `numba` compiles it. `mistakes.py` and `warmup.py` are also imported by other programs.

## Status and use of AI

The proofs, the programs and the text were written by an AI system (Claude, Anthropic) working under the author's direction. Parts were also checked by a second AI system (ChatGPT, OpenAI). The author has read the paper but has not checked the proofs in detail, and it has not yet been reviewed by an outside mathematician. The author takes full responsibility for the content. The theorems are about small rule-following machines, not about language models or people.

## Licenses

Programs and Lean files: MIT License (`LICENSE`). Paper, figures and text: CC BY 4.0 (`LICENSE-CC-BY-4.0.txt`).

`SHA256SUMS.txt` has a checksum for every file (`sha256sum -c SHA256SUMS.txt`).
