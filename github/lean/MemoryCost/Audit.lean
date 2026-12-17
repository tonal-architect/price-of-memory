import MemoryCost.NashMain

/-! # Audit: the axioms behind the main theorems, and checks that the statements are not empty -/

open MemoryCost

/-- The standard payoffs. -/
noncomputable def std : Game := ⟨5, 3, 1, 0⟩

theorem std_valid : std.Valid := by constructor <;> norm_num [std]

/-- For the payoffs `(5, 3, 1, 0)` the threshold is `1`. -/
theorem std_lam3 : lam3 std = 1 := by rw [lam3_eq std_valid]; norm_num [lamAlt, std]

/-- Different prices: `1/2` and `1` per state allow an equilibrium. -/
example : ∃ M N : Machine, IsSPE std (fun k => 1 / 2 * k) (fun k => 1 * k) M N ∧ Nontrivial' std M N :=
  (spe_iff std_valid (linear_convex (by norm_num)) (linear_convex (by norm_num))).2 (by norm_num [lamAlt, std])

/-- `1/2` and `6/5` do not: the dearer memory decides. -/
example : ¬ ∃ M N : Machine, IsSPE std (fun k => 1 / 2 * k) (fun k => 6 / 5 * k) M N ∧ Nontrivial' std M N :=
  fun h => by
    have := (spe_iff std_valid (linear_convex (by norm_num)) (linear_convex (by norm_num))).1 h
    norm_num [lamAlt, std] at this

#print axioms spe_iff
#print axioms lam3_eq
#print axioms spe_size
#print axioms spe_bound
#print axioms spe_two_prices
#print axioms lam3_isLUB
#print axioms payoff_tendsto
#print axioms std_lam3

/-! ## The Nash equilibrium half -/

/-- For the payoffs `(5, 3, 1, 0)`, `λ₄ = 1`. -/
theorem std_lam4 : lam4 std = 1 := by
  rw [lam4_closed std_valid (by norm_num [std])]; norm_num [std]

/-- For the payoffs `(5, 3, 1, 0)`, `λ₂ = 1/3`. -/
theorem std_lam2 : lam2 std = 1 / 3 := by
  obtain ⟨⟨N, hN, h⟩, hmax⟩ := lam2_eq std_valid
  have h2 : (1 : ℝ) / 3 ≤ lam2 std := hmax ⟨2, by norm_num, by norm_num [gN, std]⟩
  refine le_antisymm ?_ h2
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rw [h, gN, div_le_iff₀ (by positivity)]
  have h3 : 0 ≤ ((N : ℝ) - 2) * (N - 3) := by
    rcases Nat.lt_or_ge N 3 with h | h
    · interval_cases N <;> norm_num
    · have : (3 : ℝ) ≤ N := by exact_mod_cast h
      exact mul_nonneg (by linarith) (by linarith)
  norm_num [std]; linarith

/-- For the payoffs `(10, 9, 1, 0)` full cooperation lasts longer: `λ₄ = 7/2`. -/
theorem other_lam4 : lam4 ⟨10, 9, 1, 0⟩ = 7 / 2 := by
  rw [lam4_closed (by constructor <;> norm_num) (by norm_num)]; norm_num

#print axioms ne_iff
#print axioms ne_RR_iff
#print axioms ne_cases
#print axioms lam2_eq
#print axioms lam2_isLUB
#print axioms lam4_eq
#print axioms lam4_isLUB
#print axioms lam4_isGreatest
#print axioms ne_two_prices
#print axioms lam4_closed
#print axioms lam2_compare
#print axioms ne_second
#print axioms std_lam4
#print axioms std_lam2
#print axioms other_lam4

/-! ## Planted errors: the same statements with a slightly wrong limit are false

`Shifted G a b` is the statement of `ne_iff` with `λ_alt` multiplied by `a` and `g` multiplied by `b`. -/

def Shifted (G : Game) (a b : ℝ) : Prop := ∀ c₁ c₂ : ℕ → ℝ, Convex' c₁ → Convex' c₂ →
  ((∃ M N : Machine, IsNE G c₁ c₂ M N ∧ Nontrivial' G M N) ↔
    (max (c₁ 2 - c₁ 1) (c₂ 2 - c₂ 1) ≤ a * lamAlt G ∨
      ∃ N : ℕ, 1 ≤ N ∧ c₁ (N + 1) - c₁ 1 ≤ N * (b * gN G N) ∧ c₂ (N + 1) - c₂ 1 ≤ N * (b * gN G N)))

theorem shifted_right {G : Game} (hG : G.Valid) : Shifted G 1 1 := fun c₁ c₂ h₁ h₂ => by
  simpa only [one_mul] using ne_iff hG h₁ h₂

/-- What a shifted statement would say about one price `l` for both players. -/
theorem shifted_price {G : Game} (hG : G.Valid) {a b l : ℝ} (hl : 0 < l) (h : Shifted G a b) :
    l ≤ lam4 G ↔ (l ≤ a * lamAlt G ∨ ∃ N : ℕ, 1 ≤ N ∧ l ≤ b * gN G N) := by
  have h1 := h _ _ (linear_convex hl) (linear_convex hl)
  rw [ne_two_prices hG hl hl, max_self, max_self, ← lam4_eq hG] at h1
  rw [h1]
  have e : l * ((2 : ℕ) : ℝ) - l * ((1 : ℕ) : ℝ) = l := by push_cast; ring
  rw [e]
  apply or_congr Iff.rfl
  apply exists_congr; intro N
  apply and_congr_right; intro hN
  rw [linear_gap, mul_le_mul_iff_right₀ (show (0 : ℝ) < N by exact_mod_cast hN), and_self]

noncomputable def other : Game := ⟨10, 9, 1, 0⟩
theorem other_valid : other.Valid := by constructor <;> norm_num [other]

/-- `λ_alt` one percent larger: false. -/
theorem alt_larger : ¬ Shifted std (101 / 100) 1 := fun h => by
  have h1 := (shifted_price std_valid (l := 101 / 100) (by norm_num) h).2 (Or.inl (by norm_num [lamAlt, std]))
  rw [std_lam4] at h1; norm_num at h1

/-- `λ_alt` one percent smaller: false. -/
theorem alt_smaller : ¬ Shifted std (99 / 100) 1 := fun h => by
  rcases (shifted_price std_valid (l := 1) (by norm_num) h).1 (by rw [std_lam4]) with h1 | ⟨N, hN, h1⟩
  · norm_num [lamAlt, std] at h1
  · have := (lam2_eq std_valid).2 ⟨N, hN, rfl⟩
    rw [std_lam2] at this; linarith

/-- `g` one percent larger: false. -/
theorem g_larger : ¬ Shifted other 1 (101 / 100) := fun h => by
  have h1 := (shifted_price other_valid (l := 351 / 100) (by norm_num) h).2
    (Or.inr ⟨1, le_rfl, by norm_num [gN, other]⟩)
  rw [other, other_lam4] at h1; norm_num at h1

/-- `g` one percent smaller: false. -/
theorem g_smaller : ¬ Shifted other 1 (99 / 100) := fun h => by
  rcases (shifted_price other_valid (l := 7 / 2) (by norm_num) h).1 (by rw [other, other_lam4]) with
    h1 | ⟨N, hN, h1⟩
  · norm_num [lamAlt, other] at h1
  · have h2 := ((lam2_eq other_valid).2 ⟨N, hN, rfl⟩).trans (le_max_left _ (lamAlt other))
    rw [← lam4_eq other_valid, other, other_lam4] at h2
    rw [other] at h1; linarith

#print axioms alt_larger
#print axioms alt_smaller
#print axioms g_larger
#print axioms g_smaller
