import MemoryCost.Defs

/-! # Long-run averages of eventually periodic plays -/

open Filter Topology Finset

namespace MemoryCost

theorem window_shift (r : ℕ → ℝ) (N L : ℕ) (h : ∀ t, N ≤ t → r (t + L) = r t) (k : ℕ) :
    ∑ i ∈ range L, r (N + k + i) = ∑ i ∈ range L, r (N + i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← ih]
    have h1 := Finset.sum_range_succ (fun i => r (N + k + i)) L
    have h2 := Finset.sum_range_succ' (fun i => r (N + k + i)) L
    have h3 := h (N + k) (by omega)
    have h4 : ∀ i, r (N + k + (i + 1)) = r (N + (k + 1) + i) := fun i => by congr 1; omega
    simp only [h4, add_zero] at h2
    linarith

theorem avg_tendsto (r : ℕ → ℝ) (N L : ℕ) (hL : 0 < L) (h : ∀ t, N ≤ t → r (t + L) = r t) :
    Tendsto (fun n : ℕ => (∑ t ∈ range n, r t) / n) atTop (𝓝 ((∑ i ∈ range L, r (N + i)) / L)) := by
  set μ := (∑ i ∈ range L, r (N + i)) / L with hμ
  have hL' : (L : ℝ) ≠ 0 := by positivity
  set f : ℕ → ℝ := fun n => ∑ t ∈ range n, r t - n * μ with hf
  have hper : ∀ n, N ≤ n → f (n + L) = f n := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    have := window_shift r N L h k
    simp only [hf, Finset.sum_range_add, this]
    push_cast
    have : (∑ i ∈ range L, r (N + i)) = L * μ := by rw [hμ]; field_simp
    rw [this]; ring
  have hbd : ∀ n, |f n| ≤ ∑ i ∈ range (N + L), |f i| := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < N + L
      · exact Finset.single_le_sum (f := fun i => |f i|) (fun i _ => abs_nonneg _) (Finset.mem_range.2 hn)
      · have h1 := hper (n - L) (by omega)
        rw [Nat.sub_add_cancel (by omega)] at h1
        rw [h1]; exact ih _ (by omega)
  have h0 : Tendsto (fun n : ℕ => f n / n) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun n : ℕ => (∑ i ∈ range (N + L), |f i|) / n)
    · intro n
      rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]
      exact div_le_div_of_nonneg_right (hbd n) (Nat.cast_nonneg n)
    · exact tendsto_const_div_atTop_nhds_zero_nat _
  have h1 := h0.add_const μ
  rw [zero_add] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : (n : ℝ) ≠ 0 := by positivity
  simp only [hf]; field_simp; ring

/-- The play repeats itself from some round on. -/
theorem run_periodic (M N : Machine) : ∃ a L, 0 < L ∧ ∀ t, a ≤ t → run M N (t + L) = run M N t := by
  obtain ⟨i, j, hij, h⟩ := Finite.exists_ne_map_eq_of_infinite (run M N)
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm h.symm (by omega)
  refine ⟨i, j - i, by omega, fun t ht => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction k with
  | zero => rw [add_zero, Nat.add_sub_cancel' hlt.le, h]
  | succ k ih =>
    have := ih (by omega)
    rw [show i + (k + 1) + (j - i) = (i + k + (j - i)) + 1 by omega, ← add_assoc]
    simp only [run, this]

theorem run_swap (M N : Machine) (t : ℕ) : run N M t = (run M N t).swap := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [run, ih]; rfl

theorem payoff_eq (G : Game) (M N : Machine) (a L : ℕ) (hL : 0 < L)
    (h : ∀ t, a ≤ t → stage G M N (t + L) = stage G M N t) :
    payoff G M N = (∑ i ∈ range L, stage G M N (a + i)) / L :=
  (avg_tendsto _ a L hL h).limUnder_eq

theorem stage_periodic {G : Game} {M N : Machine} {a L : ℕ}
    (h : ∀ t, a ≤ t → run M N (t + L) = run M N t) :
    ∀ t, a ≤ t → stage G M N (t + L) = stage G M N t := fun t ht => by simp only [stage, h t ht]

/-- The long-run average is the average over the eventual joint cycle. -/
theorem payoff_spec (G : Game) (M N : Machine) : ∃ a L, 0 < L ∧
    (∀ t, a ≤ t → run M N (t + L) = run M N t) ∧
    payoff G M N = (∑ i ∈ range L, stage G M N (a + i)) / L := by
  obtain ⟨a, L, hL, h⟩ := run_periodic M N
  exact ⟨a, L, hL, h, payoff_eq G M N a L hL (stage_periodic h)⟩

/-- The averages used in the definition of `payoff` converge. -/
theorem payoff_tendsto (G : Game) (M N : Machine) :
    Tendsto (fun n : ℕ => (∑ t ∈ range n, stage G M N t) / n) atTop (𝓝 (payoff G M N)) := by
  obtain ⟨a, L, hL, h, hp⟩ := payoff_spec G M N
  rw [hp]; exact avg_tendsto _ a L hL (stage_periodic h)

theorem run_startAt (M N : Machine) (s t : ℕ) :
    run (M.startAt (run M N s).1) (N.startAt (run M N s).2) t = run M N (s + t) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [← add_assoc]; simp only [run, ih]; rfl

/-- Restarting both machines in a round of the play does not change the payoff. -/
theorem payoff_startAt (G : Game) (M N : Machine) (s : ℕ) :
    payoff G (M.startAt (run M N s).1) (N.startAt (run M N s).2) = payoff G M N := by
  obtain ⟨a, L, hL, h⟩ := run_periodic M N
  have hs : ∀ t, stage G (M.startAt (run M N s).1) (N.startAt (run M N s).2) t = stage G M N (s + t) :=
    fun t => by unfold stage; rw [run_startAt]; rfl
  rw [payoff_eq G M N a L hL (stage_periodic h), payoff_eq G _ _ a L hL]
  · simp only [hs]
    have := window_shift (stage G M N) a L (stage_periodic h) s
    rw [← this]; congr 1; apply Finset.sum_congr rfl; intro i _; congr 1; omega
  · intro t ht; rw [hs, hs, ← add_assoc]; exact stage_periodic h _ (by omega)

/-- A potential bounds the long-run average. -/
theorem payoff_le (G : Game) (M N : Machine) (v : ℝ) (φ : M.Q × N.Q → ℝ)
    (h : ∀ t, stage G M N t ≤ v + φ (run M N t) - φ (run M N (t + 1))) : payoff G M N ≤ v := by
  obtain ⟨a, L, hL, hr, hp⟩ := payoff_spec G M N
  have hL' : (0 : ℝ) < L := by positivity
  rw [hp, div_le_iff₀ hL']
  have : ∀ k, ∑ i ∈ range k, stage G M N (a + i) ≤ v * k + φ (run M N a) - φ (run M N (a + k)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]; have := h (a + k); push_cast; rw [← add_assoc]; linarith
  have h2 := this L
  rw [hr a le_rfl] at h2; linarith

theorem payoff_ge (G : Game) (M N : Machine) (v : ℝ) (h : ∀ t, v ≤ stage G M N t) : v ≤ payoff G M N := by
  obtain ⟨a, L, hL, hr, hp⟩ := payoff_spec G M N
  have hL' : (0 : ℝ) < L := by positivity
  rw [hp, le_div_iff₀ hL']
  have := Finset.card_nsmul_le_sum (range L) (fun i => stage G M N (a + i)) v (fun i _ => h _)
  simp only [card_range, nsmul_eq_mul] at this; linarith

end MemoryCost
