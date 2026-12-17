import MemoryCost.NashUpper

/-! # The password machine, and the main theorems on Nash equilibrium

The password machine is that of Muhammad and Joseph, arXiv:2611.36033v1, Proposition 4. -/

open Finset

namespace MemoryCost

variable {G : Game}

/-! ### The password machine -/

/-- States `0, …, K`. The states below `K` defect and move on when the opponent defects; the state `K`
cooperates and stays when the opponent cooperates. Anything else leads back to the start. -/
def pwM (K : ℕ) : Machine :=
  { Q := Fin (K + 1), init := 0, out := fun i => if i.1 < K then .D else .C,
    trans := fun i o => if h : i.1 < K ∧ o = .D then ⟨i.1 + 1, by omega⟩
      else if i.1 = K ∧ o = .C then i else 0 }

theorem pwM_size (K : ℕ) : (pwM K).size = K + 1 := Fintype.card_fin _

/-- The number of the state in round `t`. -/
def cnt (M : Machine) (K t : ℕ) : ℕ := ((run M (pwM K) t).2 : Fin (K + 1)).1

theorem cnt_le (M : Machine) (K t : ℕ) : cnt M K t ≤ K := Nat.lt_succ_iff.1 (Fin.is_lt _)

theorem cnt_out (M : Machine) (K t : ℕ) :
    (pwM K).out (run M (pwM K) t).2 = if cnt M K t < K then .D else .C := rfl

theorem pw_trans (K : ℕ) (i : Fin (K + 1)) (o : Act) : ((pwM K).trans i o : Fin (K + 1)).1 =
    if i.1 < K ∧ o = .D then i.1 + 1 else if i.1 = K ∧ o = .C then i.1 else 0 := by
  change (if h : i.1 < K ∧ o = .D then (⟨i.1 + 1, by omega⟩ : Fin (K + 1))
      else if i.1 = K ∧ o = .C then i else 0).1 = _
  by_cases h : i.1 < K ∧ o = .D
  · rw [dite_eq_left h, ite_eq_left h]
  · rw [dite_eq_right h, ite_eq_right h]
    by_cases h' : i.1 = K ∧ o = .C
    · rw [ite_eq_left h', ite_eq_left h']
    · rw [ite_eq_right h', ite_eq_right h']; rfl

theorem cnt_succ (M : Machine) (K t : ℕ) : cnt M K (t + 1) =
    if cnt M K t < K ∧ M.out (run M (pwM K) t).1 = .D then cnt M K t + 1
      else if cnt M K t = K ∧ M.out (run M (pwM K) t).1 = .C then cnt M K t else 0 := by
  exact pw_trans K (run M (pwM K) t).2 (M.out (run M (pwM K) t).1)

/-- A linear potential for the password machine. -/
theorem pw_pot (M : Machine) (K : ℕ) (b β : ℝ)
    (h1 : G.P ≤ b - β) (h2 : ∀ i : ℕ, i < K → G.S ≤ b + i * β)
    (h3 : ∀ t, cnt M K t = K → M.out (run M (pwM K) t).1 = .C → G.R ≤ b)
    (h4 : G.T ≤ b + K * β) : payoff G M (pwM K) ≤ b := by
  apply payoff_le G M (pwM K) b (fun q => ((q.2 : Fin (K + 1)).1 : ℝ) * β)
  intro t
  change stage G M (pwM K) t ≤ b + (cnt M K t : ℝ) * β - (cnt M K (t + 1) : ℝ) * β
  rw [cnt_succ]; unfold stage; rw [cnt_out]
  have hle := cnt_le M K t
  rcases hle.lt_or_eq with h | h
  · have hne : ¬ cnt M K t = K := by omega
    have := h2 _ h
    cases ho : M.out (run M (pwM K) t).1 <;> simp [h, hne, Game.pay] <;> linarith
  · cases ho : M.out (run M (pwM K) t).1
    · have := h3 t h ho
      simp [h, Game.pay]; linarith
    · simp [h, Game.pay]; linarith

/-- No machine earns more than `R` against the password machine. -/
theorem pw_best (hG : G.Valid) (K : ℕ) (hK : G.T - G.R ≤ K * (G.R - G.P)) (M : Machine) :
    payoff G M (pwM K) ≤ G.R := by
  have := hG.hTR; have := hG.hRP; have := hG.hPS
  refine pw_pot M K G.R (G.R - G.P) (by linarith) (fun i _ => ?_) (fun _ _ _ => le_rfl) (by linarith)
  have : 0 ≤ (i : ℝ) * (G.R - G.P) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  linarith

/-- A machine with at most `K` states never gives the password and then cooperates. -/
theorem pw_never (M : Machine) (K : ℕ) (hM : M.size ≤ K) (t : ℕ) (ht : cnt M K t = K) :
    M.out (run M (pwM K) t).1 = .D := by
  classical
  by_contra hne
  have hex : ∃ t, cnt M K t = K ∧ M.out (run M (pwM K) t).1 ≠ .D := ⟨t, ht, hne⟩
  obtain ⟨h1, h2⟩ := Nat.find_spec hex
  have hmin := fun s (hs : s < Nat.find hex) => Nat.find_min hex hs
  set u := Nat.find hex with hu
  have inv : ∀ s ≤ u, cnt M K s ≤ s ∧ ∀ i < cnt M K s,
      cnt M K (s - cnt M K s + i) < K ∧ M.out (run M (pwM K) (s - cnt M K s + i)).1 = .D := by
    intro s
    induction s with
    | zero => intro _; exact ⟨le_rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    | succ s ih =>
      intro hs
      obtain ⟨i1, i2⟩ := ih (by omega)
      have hstep := cnt_succ M K s
      by_cases hc : cnt M K s < K ∧ M.out (run M (pwM K) s).1 = .D
      · rw [ite_eq_left hc] at hstep
        rw [hstep]
        refine ⟨by omega, fun i hi => ?_⟩
        rw [show s + 1 - (cnt M K s + 1) = s - cnt M K s by omega]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
        · exact i2 i h
        · rw [h, Nat.sub_add_cancel i1]; exact hc
      · rw [ite_eq_right hc] at hstep
        have h3 : ¬ (cnt M K s = K ∧ M.out (run M (pwM K) s).1 = .C) := by
          rintro ⟨a, b⟩; exact hmin s (by omega) ⟨a, by rw [b]; decide⟩
        rw [ite_eq_right h3] at hstep
        rw [hstep]; exact ⟨Nat.zero_le _, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  obtain ⟨j1, j2⟩ := inv u le_rfl
  rw [h1] at j1 j2
  set b := u - K with hb
  obtain ⟨i, j, hij, h⟩ : ∃ i j : Fin (K + 1), i ≠ j ∧
      (run M (pwM K) (b + i)).1 = (run M (pwM K) (b + j)).1 :=
    Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (K + 1) => (run M (pwM K) (b + i)).1)
      (by rw [Fintype.card_fin]; exact Nat.lt_succ_of_le hM)
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm h.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)
  have hlt' : (i : ℕ) < j := hlt
  have hj := j.2
  have hstep : ∀ m < K, (run M (pwM K) (b + m + 1)).1 = M.trans (run M (pwM K) (b + m)).1 .D := by
    intro m hm
    change M.trans _ ((pwM K).out (run M (pwM K) (b + m)).2) = _
    rw [cnt_out, ite_eq_left (j2 m hm).1]
  have hall : ∀ r, j + r ≤ K → (run M (pwM K) (b + (i + r))).1 = (run M (pwM K) (b + (j + r))).1 := by
    intro r
    induction r with
    | zero => intro _; exact h
    | succ r ih =>
      intro hr
      have e1 := hstep (i + r) (by omega)
      have e2 := hstep (j + r) (by omega)
      rw [← ih (by omega), ← e1] at e2
      exact e2.symm
  have h3 := hall (K - j) (by omega)
  rw [show b + (j + (K - j)) = u by omega] at h3
  apply h2; rw [← h3]; exact (j2 _ (by omega)).2

/-- Replies with at most `K` states earn at most `(K P + T) / (K + 1)`. -/
theorem pw_short (hG : G.Valid) (K : ℕ) (M : Machine) (hM : M.size ≤ K) :
    payoff G M (pwM K) ≤ (K * G.P + G.T) / (K + 1) := by
  have := hG.hTR; have := hG.hRP; have := hG.hPS
  have hK : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  set b := (K * G.P + G.T) / ((K : ℝ) + 1) with hb
  have hb' : b * (K + 1) = K * G.P + G.T := by rw [hb]; field_simp
  have hbP : G.P ≤ b := by
    rw [hb, le_div_iff₀ hK]; linarith
  refine pw_pot M K b (b - G.P) (by linarith) (fun i _ => ?_) (fun t ht hC => ?_) (by linarith)
  · have : 0 ≤ (i : ℝ) * (b - G.P) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    linarith
  · rw [pw_never M K hM t ht] at hC; exact absurd hC (by decide)

theorem pw_self (K : ℕ) : payoff G (pwM K) (pwM K) = G.R := by
  have hrun : ∀ t, run (pwM K) (pwM K) t =
      ((⟨min t K, by omega⟩ : Fin (K + 1)), (⟨min t K, by omega⟩ : Fin (K + 1))) := by
    intro t
    induction t with
    | zero => change ((0 : Fin (K + 1)), (0 : Fin (K + 1))) = _; simp
    | succ t ih =>
      have h : (pwM K).trans (⟨min t K, by omega⟩ : Fin (K + 1)) ((pwM K).out (⟨min t K, by omega⟩ : Fin (K + 1)))
          = (⟨min (t + 1) K, by omega⟩ : Fin (K + 1)) := by
        apply Fin.ext
        by_cases h : t < K
        · have h1 : min t K = t := by omega
          have h2 : min (t + 1) K = t + 1 := by omega
          simp [pwM, h]; omega
        · have h1 : min t K = K := by omega
          have h2 : min (t + 1) K = K := by omega
          simp [pwM, h1, h2]
      rw [run, ih]; exact Prod.ext h h
  apply payoff_tight (fun _ => 0) K
  intro t ht
  unfold stage; rw [hrun]
  have h1 : min t K = K := by omega
  simp [pwM, h1, Game.pay]

theorem mul_gN (G : Game) {K : ℕ} (hK : 1 ≤ K) :
    (K : ℝ) * gN G K = (K * (G.R - G.P) - (G.T - G.R)) / (K + 1) := by
  have h0 : (0 : ℝ) < K := by exact_mod_cast hK
  have h1 : (K : ℝ) + 1 ≠ 0 := by positivity
  rw [gN]; field_simp

theorem pw_reply (hG : G.Valid) {c : ℕ → ℝ} (hc : Convex' c) {K : ℕ} (hK : 1 ≤ K)
    (h : c (K + 1) - c 1 ≤ K * gN G K) (M : Machine) :
    payoff G M (pwM K) - c M.size ≤ G.R - c (K + 1) := by
  have hKr : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have h0 := hc.lt le_rfl (show 1 < K + 1 by omega)
  rw [mul_gN G hK] at h
  have mono : ∀ {a b : ℕ}, 1 ≤ a → a ≤ b → c a ≤ c b := by
    intro a b ha hab
    rcases hab.eq_or_lt with h | h
    · rw [h]
    · exact (hc.lt ha h).le
  by_cases hs : M.size ≤ K
  · have h1 := pw_short hG K M hs
    have h2 := mono le_rfl (show 1 ≤ M.size from size_pos M)
    have h3 : (K * G.P + G.T) / ((K : ℝ) + 1) = G.R - (K * (G.R - G.P) - (G.T - G.R)) / (K + 1) := by
      field_simp; ring
    linarith
  · have h1 : G.T - G.R ≤ K * (G.R - G.P) := by
      by_contra hlt
      have := div_neg_of_neg_of_pos (show (K : ℝ) * (G.R - G.P) - (G.T - G.R) < 0 by linarith) hKr
      linarith
    have h2 := pw_best hG K h1 M
    have h3 := mono (show 1 ≤ K + 1 by omega) (show K + 1 ≤ M.size by omega)
    linarith

/-- **Theorem 2(b), "if", the password machine.** -/
theorem pw_ne (hG : G.Valid) {c₁ c₂ : ℕ → ℝ} (hc₁ : Convex' c₁) (hc₂ : Convex' c₂) {K : ℕ} (hK : 1 ≤ K)
    (h₁ : c₁ (K + 1) - c₁ 1 ≤ K * gN G K) (h₂ : c₂ (K + 1) - c₂ 1 ≤ K * gN G K) :
    IsNE G c₁ c₂ (pwM K) (pwM K) ∧ (payoff G (pwM K) (pwM K), payoff G (pwM K) (pwM K)) = (G.R, G.R) := by
  refine ⟨⟨fun M' => ?_, fun N' => ?_⟩, by rw [pw_self]⟩ <;> rw [pw_self, pwM_size]
  · exact pw_reply hG hc₁ hK h₁ M'
  · exact pw_reply hG hc₂ hK h₂ N'

theorem RR_nontrivial (hG : G.Valid) {M N : Machine} (h : (payoff G M N, payoff G N M) = (G.R, G.R)) :
    Nontrivial' G M N := by
  intro h2; rw [h] at h2
  have := hG.hRP; have h3 : G.R = G.P := congrArg Prod.fst h2
  linarith

/-- Every semi-perfect equilibrium is a Nash equilibrium. -/
theorem IsSPE.ne {c₁ c₂ : ℕ → ℝ} {M N : Machine} (h : IsSPE G c₁ c₂ M N) : IsNE G c₁ c₂ M N := h 0

/-! ### Main theorems -/

/-- **Theorem 2(b).** Let both players have increasing convex costs, and let `δᵢ = cᵢ 2 - cᵢ 1`. A Nash
equilibrium with payoff different from `(P, P)` exists if and only if `max δ₁ δ₂ ≤ λ_alt`, or there is an
`N ≥ 1` with `cᵢ (N + 1) - cᵢ 1 ≤ N g(N)` for both players. -/
theorem ne_iff (hG : G.Valid) {c₁ c₂ : ℕ → ℝ} (hc₁ : Convex' c₁) (hc₂ : Convex' c₂) :
    (∃ M N : Machine, IsNE G c₁ c₂ M N ∧ Nontrivial' G M N) ↔
      (max (c₁ 2 - c₁ 1) (c₂ 2 - c₂ 1) ≤ lamAlt G ∨
        ∃ N : ℕ, 1 ≤ N ∧ c₁ (N + 1) - c₁ 1 ≤ N * gN G N ∧ c₂ (N + 1) - c₂ 1 ≤ N * gN G N) := by
  constructor
  · rintro ⟨M, N, h, hne⟩
    rcases ne_cases hG hc₁ hc₂ h hne with ⟨K, h1, h2, h3, -⟩ | ⟨-, h1⟩
    · exact Or.inr ⟨K, h1, h2, h3⟩
    · exact Or.inl h1
  · rintro (h | ⟨K, hK, h1, h2⟩)
    · exact ⟨_, _, (alt_spe hG hc₁ hc₂ h).1.ne, (alt_spe hG hc₁ hc₂ h).2⟩
    · obtain ⟨a, b⟩ := pw_ne hG hc₁ hc₂ hK h1 h2
      exact ⟨_, _, a, RR_nontrivial hG b⟩

/-- The same condition decides about full cooperation, without taking turns. -/
theorem ne_RR_iff (hG : G.Valid) {c₁ c₂ : ℕ → ℝ} (hc₁ : Convex' c₁) (hc₂ : Convex' c₂) :
    (∃ M N : Machine, IsNE G c₁ c₂ M N ∧ (payoff G M N, payoff G N M) = (G.R, G.R)) ↔
      ∃ N : ℕ, 1 ≤ N ∧ c₁ (N + 1) - c₁ 1 ≤ N * gN G N ∧ c₂ (N + 1) - c₂ 1 ≤ N * gN G N := by
  constructor
  · rintro ⟨M, N, h, hR⟩
    rcases ne_cases hG hc₁ hc₂ h (RR_nontrivial hG hR) with ⟨K, h1, h2, h3, -⟩ | ⟨h1, -⟩
    · exact ⟨K, h1, h2, h3⟩
    · exfalso
      have a : payoff G M N = G.R := congrArg Prod.fst hR
      have b : payoff G N M = G.R := congrArg Prod.snd hR
      have := hG.hTS; linarith
  · rintro ⟨K, hK, h1, h2⟩
    exact ⟨_, _, pw_ne hG hc₁ hc₂ hK h1 h2⟩

/-- The maximum of `g` is attained, and it is positive. -/
theorem exists_max_gN (hG : G.Valid) : ∃ K : ℕ, 1 ≤ K ∧ 0 < gN G K ∧ ∀ N : ℕ, 1 ≤ N → gN G N ≤ gN G K := by
  have hRP := hG.hRP; have hTR := hG.hTR
  have hA : 0 < G.R - G.P := by linarith
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt ((G.T - G.R) / (G.R - G.P))
  rw [div_lt_iff₀ hA] at hK₀
  have hK₀1 : 1 ≤ K₀ := by
    by_contra h
    have : K₀ = 0 := by omega
    rw [this] at hK₀; push_cast at hK₀; linarith
  have hK₀r : (0 : ℝ) < K₀ := by exact_mod_cast hK₀1
  have hpos : 0 < gN G K₀ := div_pos (by linarith) (by positivity)
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((G.R - G.P) / gN G K₀)
  rw [div_lt_iff₀ hpos] at hN₁
  obtain ⟨K, hK, hmax⟩ := Finset.exists_max_image (Finset.Icc 1 (max K₀ N₁)) (gN G)
    ⟨K₀, Finset.mem_Icc.2 ⟨hK₀1, le_max_left _ _⟩⟩
  have h0 := hmax K₀ (Finset.mem_Icc.2 ⟨hK₀1, le_max_left _ _⟩)
  refine ⟨K, (Finset.mem_Icc.1 hK).1, hpos.trans_le h0, fun N hN => ?_⟩
  by_cases hle : N ≤ max K₀ N₁
  · exact hmax N (Finset.mem_Icc.2 ⟨hN, hle⟩)
  · refine le_trans ?_ h0
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    have h1 : (N₁ : ℝ) ≤ N := by exact_mod_cast (show N₁ ≤ N by omega)
    rw [gN, div_le_iff₀ (by positivity)]
    have h2 : G.R - G.P ≤ gN G K₀ * (N + 1) := by
      have := mul_le_mul_of_nonneg_right h1 hpos.le
      linarith
    have h3 := mul_le_mul_of_nonneg_left h2 hNr.le
    linarith

theorem linear_gap (l : ℝ) (K : ℕ) : l * ((K + 1 : ℕ) : ℝ) - l * ((1 : ℕ) : ℝ) = K * l := by
  push_cast; ring

theorem linear_iff {l : ℝ} {K : ℕ} (hK : 1 ≤ K) :
    l * ((K + 1 : ℕ) : ℝ) - l * ((1 : ℕ) : ℝ) ≤ K * gN G K ↔ l ≤ gN G K := by
  rw [linear_gap]
  exact mul_le_mul_iff_right₀ (by exact_mod_cast hK)

/-- The set in the definition of `λ₂` has a largest element, the largest value of `g`. -/
theorem lam2_isGreatest (hG : G.Valid) {K : ℕ} (hK : 1 ≤ K) (hpos : 0 < gN G K)
    (hmax : ∀ N : ℕ, 1 ≤ N → gN G N ≤ gN G K) : IsGreatest {l : ℝ | 0 ≤ l ∧ ∃ M N : Machine,
      IsNE G (fun k => l * k) (fun k => l * k) M N ∧ (payoff G M N, payoff G N M) = (G.R, G.R)} (gN G K) := by
  constructor
  · refine ⟨hpos.le, (ne_RR_iff hG (linear_convex hpos) (linear_convex hpos)).2 ⟨K, hK, ?_, ?_⟩⟩ <;>
      exact (linear_iff hK).2 le_rfl
  · rintro l ⟨hl, hex⟩
    rcases hl.eq_or_lt with h | h
    · rw [← h]; exact hpos.le
    · obtain ⟨N, hN, h1, -⟩ := (ne_RR_iff hG (linear_convex h) (linear_convex h)).1 hex
      exact ((linear_iff hN).1 h1).trans (hmax N hN)

/-- **`λ₂ = max_{N ≥ 1} g(N)`**, and the maximum is attained. -/
theorem lam2_eq (hG : G.Valid) : IsGreatest {x : ℝ | ∃ N : ℕ, 1 ≤ N ∧ x = gN G N} (lam2 G) := by
  obtain ⟨K, hK, hpos, hmax⟩ := exists_max_gN hG
  have h : lam2 G = gN G K := (lam2_isGreatest hG hK hpos hmax).csSup_eq
  rw [h]
  exact ⟨⟨K, hK, rfl⟩, by rintro _ ⟨N, hN, rfl⟩; exact hmax N hN⟩

theorem lam2_pos (hG : G.Valid) : 0 < lam2 G := by
  obtain ⟨K, hK, hpos, _⟩ := exists_max_gN hG
  exact hpos.trans_le ((lam2_eq hG).2 ⟨K, hK, rfl⟩)

/-- The set in the definition of `λ₂` really has `λ₂` as its least upper bound. -/
theorem lam2_isLUB (hG : G.Valid) : IsLUB {l : ℝ | 0 ≤ l ∧ ∃ M N : Machine,
    IsNE G (fun k => l * k) (fun k => l * k) M N ∧ (payoff G M N, payoff G N M) = (G.R, G.R)} (lam2 G) := by
  obtain ⟨K, hK, hpos, hmax⟩ := exists_max_gN hG
  have h := lam2_isGreatest hG hK hpos hmax
  rw [show lam2 G = gN G K from h.csSup_eq]; exact h.isLUB

/-- **Corollary 3 for Nash equilibrium: the dearer memory decides.** -/
theorem ne_two_prices (hG : G.Valid) {l₁ l₂ : ℝ} (h₁ : 0 < l₁) (h₂ : 0 < l₂) :
    (∃ M N : Machine, IsNE G (fun k => l₁ * k) (fun k => l₂ * k) M N ∧ Nontrivial' G M N) ↔
      max l₁ l₂ ≤ max (lam2 G) (lamAlt G) := by
  rw [ne_iff hG (linear_convex h₁) (linear_convex h₂)]
  have h : ∀ l : ℝ, l * ((2 : ℕ) : ℝ) - l * ((1 : ℕ) : ℝ) = l := fun l => by push_cast; ring
  rw [h, h]
  obtain ⟨⟨K, hK, hKe⟩, hmax⟩ := lam2_eq hG
  constructor
  · rintro (h | ⟨N, hN, a, b⟩)
    · exact h.trans (le_max_right _ _)
    · exact (max_le ((linear_iff hN).1 a) ((linear_iff hN).1 b)).trans
        ((hmax ⟨N, hN, rfl⟩).trans (le_max_left _ _))
  · intro h
    rcases le_max_iff.1 h with h | h
    · rw [hKe] at h
      exact Or.inr ⟨K, hK, (linear_iff hK).2 ((le_max_left _ _).trans h),
        (linear_iff hK).2 ((le_max_right _ _).trans h)⟩
    · exact Or.inl h

/-- The set in the definition of `λ₄` has the largest element `max {λ₂, λ_alt}`. -/
theorem lam4_isGreatest (hG : G.Valid) : IsGreatest {l : ℝ | 0 ≤ l ∧ ∃ M N : Machine,
    IsNE G (fun k => l * k) (fun k => l * k) M N ∧ Nontrivial' G M N} (max (lam2 G) (lamAlt G)) := by
  have hpos : 0 < max (lam2 G) (lamAlt G) := (lam2_pos hG).trans_le (le_max_left _ _)
  constructor
  · exact ⟨hpos.le, (ne_two_prices hG hpos hpos).2 (by rw [max_self])⟩
  · rintro l ⟨hl, hex⟩
    rcases hl.eq_or_lt with h | h
    · rw [← h]; exact hpos.le
    · have := (ne_two_prices hG h h).1 hex
      rwa [max_self] at this

theorem lam4_isLUB (hG : G.Valid) : IsLUB {l : ℝ | 0 ≤ l ∧ ∃ M N : Machine,
    IsNE G (fun k => l * k) (fun k => l * k) M N ∧ Nontrivial' G M N} (max (lam2 G) (lamAlt G)) :=
  (lam4_isGreatest hG).isLUB

/-- **Theorem 1 for Nash equilibrium**: `λ₄ = max {λ₂, λ_alt}`. -/
theorem lam4_eq (hG : G.Valid) : lam4 G = max (lam2 G) (lamAlt G) := (lam4_isGreatest hG).csSup_eq

/-! ### The range `2P ≤ R + S` -/

theorem lamAlt_reg (h : 2 * G.P ≤ G.R + G.S) : lamAlt G = (G.T - G.R) / 2 := min_eq_left (by linarith)

theorem gN_one (G : Game) : gN G 1 = ((G.R - G.P) - (G.T - G.R)) / 2 := by rw [gN]; push_cast; ring

/-- If `R - P ≤ 2 (T - R)`, then `g(N) ≤ (T - R) / 2`, strictly if the assumption is strict. -/
theorem gN_small (hG : G.Valid) {N : ℕ} (hN : 1 ≤ N) (h : G.R - G.P ≤ 2 * (G.T - G.R)) :
    gN G N ≤ (G.T - G.R) / 2 ∧ (G.R - G.P < 2 * (G.T - G.R) → gN G N < (G.T - G.R) / 2) := by
  have hTR := hG.hTR
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : 0 ≤ ((N : ℝ) - 1) * (N - 2) := by
    rcases hN.eq_or_lt with h | h
    · rw [← h]; norm_num
    · have : (2 : ℝ) ≤ N := by exact_mod_cast h
      exact mul_nonneg (by linarith) (by linarith)
  have h2 := mul_nonneg h1 (show 0 ≤ G.T - G.R by linarith)
  have hd : (0 : ℝ) < N * (N + 1) := by positivity
  constructor
  · rw [gN, div_le_iff₀ hd]
    have := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ N by linarith)
    linarith
  · intro h'
    rw [gN, div_lt_iff₀ hd]
    have := mul_lt_mul_of_pos_left h' (show (0 : ℝ) < N by linarith)
    linarith

theorem gN_large (hG : G.Valid) {N : ℕ} (hN : 1 ≤ N) (h : 2 * (G.T - G.R) ≤ G.R - G.P) :
    gN G N ≤ ((G.R - G.P) - (G.T - G.R)) / 2 := by
  have hTR := hG.hTR
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : 0 ≤ ((N : ℝ) - 1) * (N - 2) := by
    rcases hN.eq_or_lt with h | h
    · rw [← h]; norm_num
    · have : (2 : ℝ) ≤ N := by exact_mod_cast h
      exact mul_nonneg (by linarith) (by linarith)
  have h2 := mul_nonneg h1 (show 0 ≤ G.T - G.R by linarith)
  have hd : (0 : ℝ) < N * (N + 1) := by positivity
  rw [gN, div_le_iff₀ hd]
  have := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ (N - 1) * N from mul_nonneg (by linarith) (by linarith))
  linarith

/-- **Corollary 4.** If `2P ≤ R + S`, then `λ₄ = max {(R - P) - (T - R), T - R} / 2`. -/
theorem lam4_closed (hG : G.Valid) (hreg : 2 * G.P ≤ G.R + G.S) :
    lam4 G = max ((G.R - G.P) - (G.T - G.R)) (G.T - G.R) / 2 := by
  rw [lam4_eq hG, lamAlt_reg hreg, max_div_div_right (by norm_num : (0 : ℝ) ≤ 2) ((G.R - G.P) - (G.T - G.R)) (G.T - G.R) |>.symm]
  obtain ⟨⟨K, hK, hKe⟩, hmax⟩ := lam2_eq hG
  have h1 : ((G.R - G.P) - (G.T - G.R)) / 2 ≤ lam2 G := hmax ⟨1, le_rfl, (gN_one G).symm⟩
  apply le_antisymm
  · apply max_le _ (le_max_right _ _)
    rw [hKe]
    rcases le_total (G.R - G.P) (2 * (G.T - G.R)) with h | h
    · exact (gN_small hG hK h).1.trans (le_max_right _ _)
    · exact (gN_large hG hK h).trans (le_max_left _ _)
  · exact max_le_max h1 le_rfl

/-- **Corollary 4, comparison of `λ₂` and `λ_alt`.** -/
theorem lam2_compare (hG : G.Valid) (hreg : 2 * G.P ≤ G.R + G.S) :
    (2 * (G.T - G.R) < G.R - G.P → lamAlt G < lam2 G) ∧
    (G.R - G.P = 2 * (G.T - G.R) → lam2 G = lamAlt G) ∧
    (G.R - G.P < 2 * (G.T - G.R) → lam2 G < lamAlt G) := by
  rw [lamAlt_reg hreg]
  obtain ⟨⟨K, hK, hKe⟩, hmax⟩ := lam2_eq hG
  have h1 : ((G.R - G.P) - (G.T - G.R)) / 2 ≤ lam2 G := hmax ⟨1, le_rfl, (gN_one G).symm⟩
  refine ⟨fun h => by linarith, fun h => le_antisymm ?_ (by linarith), fun h => ?_⟩
  · rw [hKe]; exact (gN_small hG hK h.le).1
  · rw [hKe]; exact (gN_small hG hK h.le).2 h

/-- **Corollary 5.** If `2P ≤ R + S`, only the price of the second state matters. -/
theorem ne_second (hG : G.Valid) (hreg : 2 * G.P ≤ G.R + G.S) {c₁ c₂ : ℕ → ℝ} (hc₁ : Convex' c₁)
    (hc₂ : Convex' c₂) : (∃ M N : Machine, IsNE G c₁ c₂ M N ∧ Nontrivial' G M N) ↔
      max (c₁ 2 - c₁ 1) (c₂ 2 - c₂ 1) ≤ max ((G.R - G.P) - (G.T - G.R)) (G.T - G.R) / 2 := by
  rw [ne_iff hG hc₁ hc₂]
  have hcl := lam4_closed hG hreg
  rw [lam4_eq hG] at hcl
  constructor
  · rintro (h | ⟨N, hN, a, b⟩)
    · rw [← hcl]; exact h.trans (le_max_right _ _)
    · have hNr : (0 : ℝ) < N := by exact_mod_cast hN
      have key : ∀ {c : ℕ → ℝ}, Convex' c → c (N + 1) - c 1 ≤ N * gN G N → c 2 - c 1 ≤ gN G N := by
        intro c hc h
        have := hc.gap 1 N le_rfl
        rw [add_comm 1 N] at this
        exact le_of_mul_le_mul_left (this.trans h) hNr
      rw [← hcl]
      exact (max_le (key hc₁ a) (key hc₂ b)).trans (((lam2_eq hG).2 ⟨N, hN, rfl⟩).trans (le_max_left _ _))
  · intro h
    rcases le_total ((G.R - G.P) - (G.T - G.R)) (G.T - G.R) with h1 | h1
    · left; rwa [max_eq_right h1, ← lamAlt_reg hreg] at h
    · right
      rw [max_eq_left h1, ← gN_one] at h
      refine ⟨1, le_rfl, ?_, ?_⟩ <;> push_cast <;> rw [one_mul]
      · exact (le_max_left _ _).trans h
      · exact (le_max_right _ _).trans h

end MemoryCost
