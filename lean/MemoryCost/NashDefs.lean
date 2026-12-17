import MemoryCost.Main

/-! # Definitions for the Nash equilibrium half

Only three new definitions; machines, payoffs, `IsNE`, `lamAlt` are those of `Defs.lean`. -/

namespace MemoryCost

/-- `g(N) = (N (R - P) - (T - R)) / (N (N + 1))`. -/
noncomputable def gN (G : Game) (N : ℕ) : ℝ :=
  ((N : ℝ) * (G.R - G.P) - (G.T - G.R)) / ((N : ℝ) * ((N : ℝ) + 1))

/-- `λ₂`: the supremum of the prices per state at which some Nash equilibrium has payoff `(R, R)`. -/
noncomputable def lam2 (G : Game) : ℝ :=
  sSup {l : ℝ | 0 ≤ l ∧ ∃ M N : Machine, IsNE G (fun k => l * k) (fun k => l * k) M N ∧
    (payoff G M N, payoff G N M) = (G.R, G.R)}

/-- `λ₄`: the supremum of the prices per state at which some Nash equilibrium has a payoff
different from `(P, P)`. -/
noncomputable def lam4 (G : Game) : ℝ :=
  sSup {l : ℝ | 0 ≤ l ∧ ∃ M N : Machine, IsNE G (fun k => l * k) (fun k => l * k) M N ∧ Nontrivial' G M N}

end MemoryCost
