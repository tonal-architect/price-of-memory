import Mathlib

/-!
# The price of memory in the repeated prisoner's dilemma: definitions

Machines, long-run average payoffs, Nash and semi-perfect equilibrium, as in
Muhammad and Joseph, arXiv:2611.36033v1, Section 3, but with a cost function for each player.
-/

open Filter Topology

namespace MemoryCost

/-- The two actions: cooperate and defect. -/
inductive Act
  | C
  | D
  deriving DecidableEq

instance : Fintype Act := ⟨{.C, .D}, fun x => by cases x <;> simp⟩

/-- A finite machine: an action for each state, and transitions that read the opponent's action. -/
structure Machine where
  Q : Type
  [fin : Fintype Q]
  init : Q
  out : Q → Act
  trans : Q → Act → Q

attribute [instance] Machine.fin

/-- The number of states. -/
def Machine.size (M : Machine) : ℕ := Fintype.card M.Q

/-- The same machine (with all its states), started in the state `q`. -/
def Machine.startAt (M : Machine) (q : M.Q) : Machine :=
  { Q := M.Q, init := q, out := M.out, trans := M.trans }

/-- The joint play: the states of both machines in round `t`. -/
def run (M N : Machine) : ℕ → M.Q × N.Q
  | 0 => (M.init, N.init)
  | t + 1 => (M.trans (run M N t).1 (N.out (run M N t).2), N.trans (run M N t).2 (M.out (run M N t).1))

/-- The payoffs of the prisoner's dilemma. -/
structure Game where
  T : ℝ
  R : ℝ
  P : ℝ
  S : ℝ

/-- `T > R > P > S` and `2R > T + S`. -/
structure Game.Valid (G : Game) : Prop where
  hTR : G.R < G.T
  hRP : G.P < G.R
  hPS : G.S < G.P
  hTS : G.T + G.S < 2 * G.R

/-- The payoff to a player who plays the first action against the second one. -/
def Game.pay (G : Game) : Act → Act → ℝ
  | .C, .C => G.R
  | .C, .D => G.S
  | .D, .C => G.T
  | .D, .D => G.P

/-- The payoff of `M` against `N` in round `t`. -/
def stage (G : Game) (M N : Machine) (t : ℕ) : ℝ := G.pay (M.out (run M N t).1) (N.out (run M N t).2)

/-- The long-run average payoff of `M` against `N`. The limit exists (`payoff_spec`). The game is
symmetric, so the payoff of the second player in the pair `(M, N)` is `payoff G N M`. -/
noncomputable def payoff (G : Game) (M N : Machine) : ℝ :=
  limUnder atTop (fun n : ℕ => (∑ t ∈ Finset.range n, stage G M N t) / n)

/-- Nash equilibrium, when player 1 pays `c₁ k` and player 2 pays `c₂ k` for `k` states:
no player gains by switching to any other finite machine. -/
def IsNE (G : Game) (c₁ c₂ : ℕ → ℝ) (M N : Machine) : Prop :=
  (∀ M' : Machine, payoff G M' N - c₁ M'.size ≤ payoff G M N - c₁ M.size) ∧
  (∀ N' : Machine, payoff G N' M - c₂ N'.size ≤ payoff G N M - c₂ N.size)

/-- Semi-perfect equilibrium: in every round of the play, no player gains by switching, with the
opponent continuing from its current state. -/
def IsSPE (G : Game) (c₁ c₂ : ℕ → ℝ) (M N : Machine) : Prop :=
  ∀ t, IsNE G c₁ c₂ (M.startAt (run M N t).1) (N.startAt (run M N t).2)

/-- The payoff pair is not that of mutual defection. -/
def Nontrivial' (G : Game) (M N : Machine) : Prop := (payoff G M N, payoff G N M) ≠ (G.P, G.P)

/-- The threshold for taking turns. -/
noncomputable def lamAlt (G : Game) : ℝ := min ((G.T - G.R) / 2) ((G.T + G.S) / 2 - G.P)

/-- A cost function: strictly increasing and convex on `1, 2, 3, …`. -/
structure Convex' (c : ℕ → ℝ) : Prop where
  first : c 1 < c 2
  conv : ∀ k, 1 ≤ k → c (k + 1) - c k ≤ c (k + 2) - c (k + 1)

/-- `λ₃`: the supremum of the prices per state at which some semi-perfect equilibrium has a payoff
different from `(P, P)`. -/
noncomputable def lam3 (G : Game) : ℝ :=
  sSup {l : ℝ | 0 ≤ l ∧ ∃ M N : Machine, IsSPE G (fun k => l * k) (fun k => l * k) M N ∧ Nontrivial' G M N}

end MemoryCost
