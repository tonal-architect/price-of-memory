import MemoryCost.Upper

/-! # The threshold is reached, and the main theorems -/

open Finset

namespace MemoryCost

variable {G : Game}

/-! ### The turn-taker -/

/-- The turn-taker `U` of the paper, started in the state that plays `x`: after cooperating it
defects, and after defecting it cooperates again once the opponent has cooperated. -/
def altM (x : Act) : Machine :=
  { Q := Act, init := x, out := id,
    trans := fun q o => match q, o with
      | .C, _ => .D
      | .D, .C => .C
      | .D, .D => .D }

theorem altM_size (x : Act) : (altM x).size = 2 := by simp [Machine.size, altM]; rfl

/-- The other action. -/
def flip : Act → Act
  | .C => .D
  | .D => .C

theorem alt_run (x : Act) (t : ℕ) : ∃ y : Act, run (altM x) (altM (flip x)) t = (y, flip y) ∧
    run (altM x) (altM (flip x)) (t + 1) = (flip y, y) := by
  induction t with
  | zero => exact ⟨x, rfl, by cases x <;> rfl⟩
  | succ t ih =>
    obtain ⟨y, -, h2⟩ := ih
    refine ⟨flip y, by rw [h2]; cases y <;> rfl, ?_⟩
    rw [run, h2]; cases y <;> rfl

theorem alt_payoff (x : Act) : payoff G (altM x) (altM (flip x)) = (G.T + G.S) / 2 := by
  have h : ∀ t, stage G (altM x) (altM (flip x)) t + stage G (altM x) (altM (flip x)) (t + 1) = G.T + G.S := by
    intro t
    obtain ⟨y, h1, h2⟩ := alt_run x t
    simp only [stage, h1, h2]
    cases y
    · change G.S + G.T = _; ring
    · change G.T + G.S = _; rfl
  rw [payoff_eq G _ _ 0 2 (by norm_num)
    (fun t _ => by have h1 := h t; have h2 := h (t + 1); rw [show t + 2 = t + 1 + 1 by rfl]; linarith)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [h 0]; norm_num

theorem alt_best (hG : G.Valid) (hF : G.P ≤ (G.T + G.S) / 2) (M : Machine) (y : Act) :
    payoff G M (altM y) ≤ (G.T + G.S) / 2 := by
  have := hG.hTR; have := hG.hRP; have := hG.hPS
  apply payoff_le G M (altM y) _ (fun q => match q.2 with | .C => (G.T - G.S) / 2 | .D => 0)
  intro t
  rw [run]; unfold stage
  rcases h : run M (altM y) t with ⟨q, b⟩
  change Act at b
  cases b <;> rcases ha : M.out q with _ | _ <;> simp only [altM, id, Game.pay, ha] <;> linarith

theorem alt_one (hG : G.Valid) (M : Machine) (hM : M.size = 1) (y : Act) :
    payoff G M (altM y) ≤ max ((G.R + G.S) / 2) G.P := by
  have := hG.hTR; have := hG.hRP; have := hG.hPS
  have hsub : ∀ q, M.out q = M.out M.init := fun q => by
    have := Fintype.card_le_one_iff_subsingleton.1 (le_of_eq hM); rw [Subsingleton.elim q M.init]
  rcases hx : M.out M.init with _ | _
  · refine le_trans ?_ (le_max_left _ _)
    apply payoff_le G M (altM y) _ (fun q => match q.2 with | .C => (G.R - G.S) / 2 | .D => 0)
    intro t
    rw [run]; unfold stage
    rcases h : run M (altM y) t with ⟨q, b⟩
    change Act at b
    cases b <;> simp only [altM, id, Game.pay, hsub q, hx] <;> linarith
  · refine le_trans ?_ (le_max_right _ _)
    apply payoff_le G M (altM y) _ (fun q => match q.2 with | .C => G.T - G.P | .D => 0)
    intro t
    rw [run]; unfold stage
    rcases h : run M (altM y) t with ⟨q, b⟩
    change Act at b
    cases b <;> simp only [altM, id, Game.pay, hsub q, hx] <;> linarith

theorem alt_reply (hG : G.Valid) {c : ℕ → ℝ} (hc : Convex' c) (h : c 2 - c 1 ≤ lamAlt G)
    (M : Machine) (y : Act) : payoff G M (altM y) - c M.size ≤ (G.T + G.S) / 2 - c 2 := by
  have h1 := h.trans (min_le_left _ _)
  have h2 := h.trans (min_le_right _ _)
  have h3 := hc.first
  rcases Nat.lt_or_ge M.size 2 with hs | hs
  · have hs1 : M.size = 1 := by have := size_pos M; omega
    have h4 := alt_one hG M hs1 y
    rw [hs1]
    rcases max_cases ((G.R + G.S) / 2) G.P with ⟨h5, _⟩ | ⟨h5, _⟩ <;> rw [h5] at h4 <;> linarith
  · have h4 := alt_best hG (by linarith) M y
    have h5 : c 2 ≤ c M.size := by
      rcases hs.eq_or_lt with h | h
      · rw [← h]
      · exact (hc.lt (by norm_num) h).le
    linarith

/-- **Theorem 2(a), lower limit.** Up to `λ_alt` the two turn-takers are a semi-perfect equilibrium. -/
theorem alt_spe (hG : G.Valid) {c₁ c₂ : ℕ → ℝ} (hc₁ : Convex' c₁) (hc₂ : Convex' c₂)
    (h : max (c₁ 2 - c₁ 1) (c₂ 2 - c₂ 1) ≤ lamAlt G) :
    IsSPE G c₁ c₂ (altM .C) (altM .D) ∧ Nontrivial' G (altM .C) (altM .D) := by
  have hp1 : payoff G (altM .C) (altM .D) = (G.T + G.S) / 2 := alt_payoff .C
  have hp2 : payoff G (altM .D) (altM .C) = (G.T + G.S) / 2 := alt_payoff .D
  constructor
  · intro t
    obtain ⟨y, hy, -⟩ := alt_run .C t
    change run (altM .C) (altM .D) t = _ at hy
    rw [hy]
    change IsNE G c₁ c₂ (altM y) (altM (flip y))
    have e1 : payoff G (altM y) (altM (flip y)) = (G.T + G.S) / 2 := alt_payoff y
    have e2 : payoff G (altM (flip y)) (altM y) = (G.T + G.S) / 2 := by
      cases y
      · exact hp2
      · exact hp1
    constructor
    · intro M'; rw [e1, altM_size]; exact alt_reply hG hc₁ ((le_max_left _ _).trans h) M' _
    · intro N'; rw [e2, altM_size]; exact alt_reply hG hc₂ ((le_max_right _ _).trans h) N' _
  · intro he
    have h1 : payoff G (altM .C) (altM .D) = G.P := congrArg Prod.fst he
    have h2 := ((le_max_left _ _).trans h).trans (min_le_right _ _)
    have := hc₁.first
    rw [hp1] at h1; linarith

/-! ### Price zero -/

/-- Cooperate until the opponent defects, then defect forever. -/
def grim : Machine :=
  { Q := Act, init := .C, out := id, trans := fun q o => match q, o with
      | .C, .C => .C
      | .C, .D => .D
      | .D, _ => .D }

theorem grim_spe (hG : G.Valid) :
    IsSPE G (fun k => (0 : ℝ) * k) (fun k => (0 : ℝ) * k) grim grim ∧ Nontrivial' G grim grim := by
  have := hG.hTR; have := hG.hRP; have := hG.hPS
  have hrun : ∀ t, run grim grim t = ((.C : Act), (.C : Act)) := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => rw [run, ih]; rfl
  have hst : ∀ t, stage G grim grim t = G.R := fun t => by unfold stage; rw [hrun]; rfl
  have hp : payoff G grim grim = G.R :=
    le_antisymm (payoff_le G _ _ _ (fun _ => 0) (fun t => by rw [hst]; simp))
      (payoff_ge G _ _ _ (fun t => by rw [hst]))
  have hbest : ∀ M, payoff G M grim ≤ G.R := by
    intro M
    apply payoff_le G M grim _ (fun q => match q.2 with | .C => G.T - G.R | .D => 0)
    intro t
    rw [run]; unfold stage
    rcases h : run M grim t with ⟨q, b⟩
    change Act at b
    cases b <;> rcases ha : M.out q with _ | _ <;> simp only [grim, id, Game.pay, ha] <;> linarith
  constructor
  · intro t
    rw [hrun]
    change IsNE G _ _ grim grim
    constructor <;> intro M' <;> rw [hp] <;> simpa using hbest M'
  · intro he
    have h1 : payoff G grim grim = G.P := congrArg Prod.fst he
    rw [hp] at h1; linarith

/-! ### Main theorems -/

/-- **Theorem 2(a).** Let both players have increasing convex costs, and let `δᵢ = cᵢ 2 - cᵢ 1` be the
price of the second state. A semi-perfect equilibrium with payoff different from `(P, P)` exists if
and only if `max δ₁ δ₂ ≤ λ_alt`. -/
theorem spe_iff (hG : G.Valid) {c₁ c₂ : ℕ → ℝ} (hc₁ : Convex' c₁) (hc₂ : Convex' c₂) :
    (∃ M N : Machine, IsSPE G c₁ c₂ M N ∧ Nontrivial' G M N) ↔
      max (c₁ 2 - c₁ 1) (c₂ 2 - c₂ 1) ≤ lamAlt G := by
  constructor
  · rintro ⟨M, N, h, hne⟩
    obtain ⟨-, h2, h3, h4⟩ := spe_bound hG hc₁ hc₂ h hne
    rcases h2.eq_or_lt with h5 | h5
    · exact h4 h5.symm
    · have h6 : (2 : ℝ) ≤ (N.size : ℝ) - 1 := by
        have : (3 : ℝ) ≤ N.size := by exact_mod_cast h5
        linarith
      have h7 : 0 ≤ max (c₁ 2 - c₁ 1) (c₂ 2 - c₂ 1) :=
        le_max_of_le_left (by have := hc₁.first; linarith)
      have := mul_le_mul_of_nonneg_right h6 h7
      linarith
  · intro h; exact ⟨_, _, alt_spe hG hc₁ hc₂ h⟩

theorem linear_convex {l : ℝ} (hl : 0 < l) : Convex' (fun k => l * k) where
  first := by push_cast; linarith
  conv := fun k _ => by push_cast; linarith

/-- **Corollary 3 for semi-perfect equilibrium: the dearer memory decides.** -/
theorem spe_two_prices (hG : G.Valid) {l₁ l₂ : ℝ} (h₁ : 0 < l₁) (h₂ : 0 < l₂) :
    (∃ M N : Machine, IsSPE G (fun k => l₁ * k) (fun k => l₂ * k) M N ∧ Nontrivial' G M N) ↔
      max l₁ l₂ ≤ lamAlt G := by
  rw [spe_iff hG (linear_convex h₁) (linear_convex h₂)]
  have h : ∀ l : ℝ, l * ((2 : ℕ) : ℝ) - l * ((1 : ℕ) : ℝ) = l := fun l => by push_cast; ring
  rw [h, h]

/-- The set in the definition of `λ₃` really has `max {0, λ_alt}` as its least upper bound. -/
theorem lam3_isLUB (hG : G.Valid) : IsLUB {l : ℝ | 0 ≤ l ∧ ∃ M N : Machine,
    IsSPE G (fun k => l * k) (fun k => l * k) M N ∧ Nontrivial' G M N} (max 0 (lamAlt G)) := by
  have hiff : ∀ l : ℝ, 0 < l → ((∃ M N : Machine, IsSPE G (fun k => l * k) (fun k => l * k) M N ∧
      Nontrivial' G M N) ↔ l ≤ lamAlt G) := by
    intro l hl
    rw [spe_iff hG (linear_convex hl) (linear_convex hl), max_self]
    have : l * ((2 : ℕ) : ℝ) - l * ((1 : ℕ) : ℝ) = l := by push_cast; ring
    rw [this]
  have h0 : (0 : ℝ) ∈ {l : ℝ | 0 ≤ l ∧ ∃ M N : Machine,
      IsSPE G (fun k => l * k) (fun k => l * k) M N ∧ Nontrivial' G M N} :=
    ⟨le_rfl, grim, grim, grim_spe hG⟩
  constructor
  · rintro l ⟨hl, hex⟩
    rcases hl.eq_or_lt with h | h
    · rw [← h]; exact le_max_left _ _
    · exact ((hiff l h).1 hex).trans (le_max_right _ _)
  · intro b hb
    apply max_le (hb h0)
    by_cases h : 0 < lamAlt G
    · exact hb ⟨h.le, (hiff _ h).2 le_rfl⟩
    · exact (not_lt.1 h).trans (hb h0)

/-- **Theorem 1 for semi-perfect equilibrium**: `λ₃ = max {0, λ_alt}`. -/
theorem lam3_eq (hG : G.Valid) : lam3 G = max 0 (lamAlt G) :=
  (lam3_isLUB hG).csSup_eq ⟨0, le_rfl, grim, grim, grim_spe hG⟩

/-- **Theorem 1, size bound.** At a price `l > 0`, the machines of a semi-perfect equilibrium with
payoff different from `(P, P)` have the same size `n ≥ 2`, and `l ≤ 2 λ_alt / (n - 1)`. -/
theorem spe_size (hG : G.Valid) {l : ℝ} (hl : 0 < l) {M N : Machine}
    (h : IsSPE G (fun k => l * k) (fun k => l * k) M N) (hne : Nontrivial' G M N) :
    M.size = N.size ∧ 2 ≤ N.size ∧ l ≤ 2 * lamAlt G / ((N.size : ℝ) - 1) := by
  obtain ⟨h1, h2, h3, -⟩ := spe_bound hG (linear_convex hl) (linear_convex hl) h hne
  refine ⟨h1, h2, ?_⟩
  have h4 : (2 : ℝ) ≤ N.size := by exact_mod_cast h2
  rw [le_div_iff₀ (by linarith)]
  rw [max_self] at h3
  have : l * ((2 : ℕ) : ℝ) - l * ((1 : ℕ) : ℝ) = l := by push_cast; ring
  rw [this] at h3; linarith

end MemoryCost
