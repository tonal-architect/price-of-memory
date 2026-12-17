import MemoryCost.Lasso

/-! # What a Nash equilibrium other than mutual defection must look like

This is the "only if" half of Theorem 2(b). The structure theorem of Abreu and Rubinstein (1988) is not
used; what is needed of it is proved here from the definitions. -/

open Finset

namespace MemoryCost

variable {G : Game} {c : ℕ → ℝ} {N : Machine} {v : ℝ} {σ : N.Q → Act}

/-- One player's view of an equilibrium: `N` is the opponent and `v` the player's payoff; the player's
own machine has as many states as `N`. -/
structure View (G : Game) (c : ℕ → ℝ) (N : Machine) (v : ℝ) : Prop where
  two : 2 ≤ N.size
  opt : ∀ M' : Machine, payoff G M' N - c M'.size ≤ v - c N.size
  best : ∀ M' : Machine, payoff G M' N ≤ v

namespace View

variable (V : View G c N v)
include V

theorem small (hc : Convex' c) (M' : Machine) (h : M'.size < N.size) : payoff G M' N < v := by
  have h1 := V.opt M'
  have h2 := hc.lt (size_pos M') h
  linarith

theorem gt_P (hG : G.Valid) (hc : Convex' c) : G.P < v :=
  (constM_D_ge hG N).trans_lt (V.small hc _ (by rw [constM_size]; exact V.two))

theorem floor (hG : G.Valid) : c N.size - c 1 ≤ v - G.P := by
  have h1 := V.opt (constM .D)
  rw [constM_size] at h1
  have := constM_D_ge hG N; linarith

/-- An optimal policy passes through every state. -/
theorem span (hc : Convex' c) (ho : payoff G (polM N σ) N = v) (q : N.Q) : ∃ t, pos N σ t = q := by
  classical
  by_contra hq
  let Z : N.Q → Prop := fun x => ∃ t, pos N σ t = x
  have hZ : ∀ x, Z x → Z (nxt N σ x) := by rintro _ ⟨t, rfl⟩; exact ⟨t + 1, pos_succ N σ t⟩
  let M' : Machine := { Q := {x // Z x}, init := ⟨N.init, 0, rfl⟩, out := fun x => σ x.1,
                        trans := fun x _ => ⟨nxt N σ x.1, hZ _ x.2⟩ }
  have hrun := run_eq M' N (fun t => (⟨pos N σ t, t, rfl⟩ : {x // Z x})) (pos N σ) rfl rfl
    (fun t => Subtype.ext (pos_succ N σ t)) (fun t => pos_succ N σ t)
  have hp : payoff G M' N = v := by
    rw [← ho]; apply payoff_shift 0 0; intro t
    rw [polM_stage]; unfold stage; rw [hrun, zero_add]
  have hs : M'.size < N.size := Fintype.card_subtype_lt (p := Z) (x := q) hq
  have := V.small hc M' hs
  linarith

/-- Merging two states of an optimal policy is impossible. -/
theorem no_merge (hc : Convex' c) (ho : payoff G (polM N σ) N = v) (q q' : N.Q) (hs : σ q = σ q') :
    N.out q = N.out q' := by
  classical
  by_contra hne
  have hqq : q ≠ q' := fun h => hne (by rw [h])
  let κ : N.Q → {x // x ≠ q'} := fun x => if h : x = q' then ⟨q, hqq⟩ else ⟨x, h⟩
  have hκ' : κ q' = ⟨q, hqq⟩ := by simp [κ]
  have hκ : ∀ x (h : x ≠ q'), κ x = ⟨x, h⟩ := fun x h => by simp [κ, h]
  let M' : Machine := { Q := {x // x ≠ q'}, init := κ N.init, out := fun x => σ x.1,
                        trans := fun x o => if x.1 = q ∧ o = N.out q' then κ (nxt N σ q') else κ (nxt N σ x.1) }
  have hp : payoff G M' N = payoff G (polM N σ) N := by
    apply sim M' κ rfl
    · intro x
      by_cases h : x = q'
      · rw [h, hκ']; exact hs
      · rw [hκ x h]
    · intro x
      by_cases h : x = q'
      · rw [h, hκ']; simp [M']
      · rw [hκ x h]
        change (if x = q ∧ N.out x = N.out q' then _ else _) = _
        rw [ite_eq_right]
        rintro ⟨h1, h2⟩; rw [h1] at h2; exact hne h2
  have hs : M'.size < N.size := Fintype.card_subtype_lt (p := fun x => x ≠ q') (x := q') (by simp)
  have := V.small hc M' hs
  linarith

/-- An optimal policy either always does what the opponent does, or always the opposite. -/
theorem pol_type (hG : G.Valid) (hc : Convex' c) (ho : payoff G (polM N σ) N = v) :
    (∀ q, σ q = N.out q) ∨ (∀ q, σ q = flip (N.out q)) := by
  have := hG.hTR; have := hG.hRP; have := hG.hPS
  -- the policy is not constant
  have h1 : ∀ x, ∃ q, σ q ≠ x := by
    intro x; by_contra hall; push Not at hall
    have hp : payoff G (constM x) N = payoff G (polM N σ) N :=
      sim (constM x) (fun _ => ()) rfl (fun q => (hall q).symm) (fun _ => rfl)
    have := V.small hc (constM x) (by rw [constM_size]; exact V.two)
    linarith
  -- the opponent's output is not constant
  have h2 : ∀ o, ∃ q, N.out q ≠ o := by
    intro o; by_contra hall; push Not at hall
    have h3 : G.pay .D o ≤ payoff G (constM .D) N := payoff_ge G _ _ _ (fun t => by
      unfold stage; rw [hall]; exact le_rfl)
    have h4 : payoff G (polM N σ) N ≤ G.pay .D o := payoff_le G _ _ _ (fun _ => 0) (fun t => by
      unfold stage; rw [hall]
      cases (polM N σ).out _ <;> cases o <;> simp only [Game.pay] <;> linarith)
    have := V.small hc (constM .D) (by rw [constM_size]; exact V.two)
    linarith
  obtain ⟨q1, hq1⟩ := h1 .D
  obtain ⟨q2, hq2⟩ := h1 .C
  have e1 : σ q1 = .C := by cases h : σ q1 <;> simp_all
  have e2 : σ q2 = .D := by cases h : σ q2 <;> simp_all
  have hC : ∀ q, σ q = .C → N.out q = N.out q1 := fun q h => V.no_merge hc ho q q1 (by rw [h, e1])
  have hD : ∀ q, σ q = .D → N.out q = N.out q2 := fun q h => V.no_merge hc ho q q2 (by rw [h, e2])
  have hne : N.out q1 ≠ N.out q2 := by
    intro h
    obtain ⟨q, hq⟩ := h2 (N.out q1)
    cases h3 : σ q
    · exact hq (hC q h3)
    · exact hq ((hD q h3).trans h.symm)
  cases o1 : N.out q1 <;> cases o2 : N.out q2
  · exact absurd (o1.trans o2.symm) hne
  · left; intro q; cases h3 : σ q
    · rw [hC q h3, o1]
    · rw [hD q h3, o2]
  · right; intro q; cases h3 : σ q
    · rw [hC q h3, o1]; rfl
    · rw [hD q h3, o2]; rfl
  · exact absurd (o1.trans o2.symm) hne

/-- **The main diagonal.** If some optimal policy copies the opponent, the cost condition of the
password machine with `n - 1` defecting states holds. -/
theorem match_bound (hG : G.Valid) (hc : Convex' c) (ho : payoff G (polM N σ) N = v)
    (hm : ∀ q, σ q = N.out q) : c N.size - c 1 ≤ G.R - G.P - (G.T - G.P) / N.size := by
  have hTR := hG.hTR; have hRP := hG.hRP; have hPS := hG.hPS
  have hn0 : (0 : ℝ) < N.size := by have := size_pos N; positivity
  have hvR : v ≤ G.R := by
    rw [← ho]; apply payoff_le G _ _ _ (fun _ => 0); intro t
    rw [polM_stage, hm]; cases N.out (pos N σ t) <;> simp only [Game.pay] <;> linarith
  -- the opponent of a player who always defects cooperates in every window of `n` rounds
  set x : ℕ → N.Q := fun t => (run (constM .D) N t).2 with hx
  have hxs : ∀ t, x (t + 1) = N.trans (x t) .D := fun t => rfl
  have hwin : ∀ t, ∃ j < N.size, N.out (x (t + j)) = .C := by
    intro t
    by_contra hall
    have hall' : ∀ j < N.size, N.out (x (t + j)) = .D := by
      intro j hj
      cases h : N.out (x (t + j)) with
      | C => exact absurd ⟨j, hj, h⟩ hall
      | D => rfl
    obtain ⟨i, j, hij, h⟩ : ∃ i j : Fin (N.size + 1), i ≠ j ∧ x (t + i) = x (t + j) :=
      Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (N.size + 1) => x (t + i))
        (by rw [Fintype.card_fin]; exact Nat.lt_succ_self _)
    wlog hlt : i < j generalizing i j
    · exact this j i hij.symm h.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)
    have hlt' : (i : ℕ) < j := hlt
    have hj := j.2
    have hD : ∀ m, N.out (x (t + m)) = .D := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        by_cases hm : m < N.size
        · exact hall' m hm
        · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (show (j : ℕ) ≤ m by omega)
          have h2 : ∀ r, x (t + j + r) = x (t + i + r) := by
            intro r
            induction r with
            | zero => exact h.symm
            | succ r ih => rw [← add_assoc, ← add_assoc, hxs, hxs, ih]
          rw [hr, ← add_assoc, h2, add_assoc]; exact ih _ (by omega)
    obtain ⟨s, hs⟩ := V.span hc ho (x t)
    have hps : ∀ r, pos N σ (s + r) = x (t + r) := by
      intro r
      induction r with
      | zero => exact hs
      | succ r ih => rw [← add_assoc, ← add_assoc, pos_succ, ih, nxt, hm, hD, hxs]
    have : payoff G (polM N σ) N = G.P := by
      apply payoff_tight (fun _ => 0) s
      intro u hu
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hu
      rw [polM_stage, hps, hm, hD]; simp [Game.pay]
    have := V.gt_P hG hc
    linarith
  have hw : (((N.size : ℝ) - 1) * G.P + G.T) / N.size ≤ payoff G (constM .D) N := by
    apply payoff_window (size_pos N)
    intro t
    obtain ⟨j, hj, hC⟩ := hwin t
    have h1 : ∀ i, stage G (constM .D) N (t + i) = G.pay .D (N.out (x (t + i))) := fun _ => rfl
    have h2 : ∀ i ∈ range N.size, G.P + (if i = j then G.T - G.P else 0) ≤ stage G (constM .D) N (t + i) := by
      intro i _
      rw [h1]
      by_cases h : i = j
      · rw [h, hC, ite_eq_left rfl]; simp [Game.pay]
      · rw [ite_eq_right h]; cases N.out (x (t + i)) <;> simp only [Game.pay] <;> linarith
    have h3 := Finset.sum_le_sum h2
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' (range N.size) j (fun _ => G.T - G.P),
      ite_eq_left (Finset.mem_range.2 hj)] at h3
    simp only [sum_const, card_range, nsmul_eq_mul] at h3
    linarith
  have h1 := V.opt (constM .D)
  rw [constM_size] at h1
  have h2 : (((N.size : ℝ) - 1) * G.P + G.T) / N.size = G.P + (G.T - G.P) / N.size := by
    field_simp; ring
  linarith

end View

/-! ### The actual play in the long run -/

theorem reach_of_span (hsp : ∀ q, ∃ t, pos N σ t = q) (q : N.Q) : ∃ l, go N N.init l = q := by
  obtain ⟨t, rfl⟩ := hsp q
  obtain ⟨l, hl⟩ := visited_reach (polM N σ) N t
  exact ⟨l, by rw [hl, polM_run]⟩

/-- Every move made in the long run belongs to an optimal policy. -/
theorem View.edge {M : Machine} (V : View G c N (payoff G M N)) (hc : Convex' c) :
    ∃ a, ∀ t, a ≤ t → ∃ σ, payoff G (polM N σ) N = payoff G M N ∧
      σ (run M N t).2 = M.out (run M N t).1 := by
  classical
  obtain ⟨σ₀, h0⟩ := exists_pol (G := G) M N
  have h0' := le_antisymm (V.best _) h0
  obtain ⟨h, hh⟩ := exists_pot V.best (reach_of_span (V.span hc h0'))
  obtain ⟨a, L, hL, hr⟩ := run_periodic M N
  set v := payoff G M N with hv
  have hle : ∀ t, stage G M N t ≤ v + h (run M N t).2 - h (run M N (t + 1)).2 := by
    intro t
    have := hh (run M N t).2 (M.out (run M N t).1)
    change G.pay _ _ ≤ v + h (run M N t).2 - h (N.trans _ _); linarith
  have hL' : (0 : ℝ) < L := by positivity
  have htight : ∀ t, a ≤ t → stage G M N t = v + h (run M N t).2 - h (run M N (t + 1)).2 := by
    intro t ht
    by_contra hne
    have hlt := lt_of_le_of_ne (hle t) hne
    have h1 := payoff_eq G M N t L hL (fun u hu => stage_periodic hr u (by omega))
    rw [← hv, eq_div_iff hL'.ne'] at h1
    have h2 := Finset.sum_lt_sum (s := range L) (fun i _ => hle (t + i)) ⟨0, Finset.mem_range.2 hL, hlt⟩
    have htel : ∀ k, ∑ i ∈ range k, (v + h (run M N (t + i)).2 - h (run M N (t + i + 1)).2)
        = k * v + h (run M N t).2 - h (run M N (t + k)).2 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; rw [← add_assoc]; ring
    rw [htel, hr t ht, ← h1] at h2; linarith
  refine ⟨a, fun t₀ ht₀ => ?_⟩
  let Z : Set N.Q := {q | ∃ t, a ≤ t ∧ (run M N t).2 = q}
  have hch : ∀ q, ∃ x, (q ∈ Z → ∃ t, a ≤ t ∧ (run M N t).2 = q ∧ M.out (run M N t).1 = x) ∧
      (q = (run M N t₀).2 → x = M.out (run M N t₀).1) := by
    intro q
    by_cases h1 : q = (run M N t₀).2
    · exact ⟨M.out (run M N t₀).1, fun _ => ⟨t₀, ht₀, h1.symm, rfl⟩, fun _ => rfl⟩
    · by_cases h2 : q ∈ Z
      · obtain ⟨t, ht, hq⟩ := h2
        exact ⟨M.out (run M N t).1, fun _ => ⟨t, ht, hq, rfl⟩, fun h => absurd h h1⟩
      · exact ⟨.C, fun h => absurd h h2, fun h => absurd h h1⟩
  choose τ hτ hτ0 using hch
  obtain ⟨σ, h1, s, h2⟩ := extend N Z τ
    (by intro q hq
        obtain ⟨t, ht, rfl, hx⟩ := hτ q hq
        exact ⟨t + 1, by omega, by rw [← hx]; rfl⟩)
    (by obtain ⟨l, hl⟩ := visited_reach M N a; exact ⟨l, a, le_rfl, hl.symm⟩)
  refine ⟨σ, ?_, by rw [h1 _ ⟨t₀, ht₀, rfl⟩, hτ0 _ rfl]⟩
  apply payoff_tight (fun q => h q.2) s
  intro u hu
  have hZ := h2 u hu
  rw [polM_stage, polM_run, polM_run, pos_succ, nxt, h1 _ hZ]
  obtain ⟨t, ht, hq, hx⟩ := hτ _ hZ
  have := htight t ht
  rw [← hx]
  change G.pay _ _ = v + h (pos N σ u) - h _
  rw [← hq]; exact this

/-! ### The shape of a policy that passes through every state -/

/-- The policy visits `e` states once and then runs through a cycle of `m` states. -/
structure Rho (N : Machine) (σ : N.Q → Act) where
  e : ℕ
  m : ℕ
  hm : 0 < m
  sz : e + m = N.size
  per : pos N σ (e + m) = pos N σ e
  inj : ∀ i j, i < e + m → j < e + m → pos N σ i = pos N σ j → i = j
  surj : ∀ q, ∃ i, i < e + m ∧ pos N σ i = q

theorem exists_rho (hsp : ∀ q, ∃ t, pos N σ t = q) : Nonempty (Rho N σ) := by
  classical
  obtain ⟨i, j, hij, h⟩ : ∃ i j : Fin (N.size + 1), i ≠ j ∧ pos N σ i = pos N σ j :=
    Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (N.size + 1) => pos N σ i)
      (by rw [Fintype.card_fin]; exact Nat.lt_succ_self _)
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm h.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)
  have hlt' : (i : ℕ) < j := hlt
  have hj := j.2
  have hcov : ∀ t, ∃ u, u < (j : ℕ) ∧ pos N σ u = pos N σ t := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      by_cases ht : t < j
      · exact ⟨t, ht, rfl⟩
      · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (show (j : ℕ) ≤ t by omega)
        obtain ⟨u, hu, h1⟩ := ih (i + r) (by omega)
        exact ⟨u, hu, by rw [h1, hr]; exact pos_add_congr h r⟩
  have hsurj : Function.Surjective (fun u : Fin j => pos N σ u) := by
    intro q
    obtain ⟨t, rfl⟩ := hsp q
    obtain ⟨u, hu, h1⟩ := hcov t
    exact ⟨⟨u, hu⟩, h1⟩
  have hcard : N.size ≤ j := by
    have := Fintype.card_le_of_surjective _ hsurj
    rwa [Fintype.card_fin] at this
  have hjn : (j : ℕ) = N.size := by omega
  have hbij : Function.Bijective (fun u : Fin j => pos N σ u) := by
    rw [Fintype.bijective_iff_surjective_and_card]
    exact ⟨hsurj, by rw [Fintype.card_fin]; exact hjn⟩
  have hadd : (i : ℕ) + (j - i) = j := by omega
  refine ⟨⟨i, j - i, by omega, by omega, by rw [hadd]; exact h.symm, ?_, ?_⟩⟩
  · intro a b ha hb hab
    rw [hadd] at ha hb
    exact congrArg Fin.val (hbij.1 (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) hab)
  · intro q
    obtain ⟨u, hu⟩ := hbij.2 q
    exact ⟨u, by rw [hadd]; exact u.2, hu⟩

namespace Rho

variable (ρ : Rho N σ)

/-- The number of cycle states of `N` that defect. -/
def k : ℕ := #{i ∈ range ρ.m | N.out (pos N σ (ρ.e + i)) = .D}

theorem per' (i : ℕ) (hi : ρ.e ≤ i) : pos N σ (i + ρ.m) = pos N σ i := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [show ρ.e + r + ρ.m = ρ.e + ρ.m + r by omega]; exact pos_add_congr ρ.per r

theorem per_mul (i : ℕ) (hi : ρ.e ≤ i) (x : ℕ) : pos N σ (i + ρ.m * x) = pos N σ i := by
  induction x with
  | zero => simp
  | succ x ih => rw [Nat.mul_succ, ← add_assoc, ρ.per' _ (by omega), ih]

/-- The initial state is not entered again if it lies outside the cycle. -/
theorem nxt_ne (he : 1 ≤ ρ.e) (q : N.Q) : nxt N σ q ≠ N.init := by
  obtain ⟨i, hi, rfl⟩ := ρ.surj q
  rw [← pos_succ]; change _ ≠ pos N σ 0
  have hm := ρ.hm
  intro h
  by_cases h1 : i + 1 < ρ.e + ρ.m
  · have := ρ.inj _ _ h1 (by omega) h; omega
  · rw [show i + 1 = ρ.e + ρ.m by omega, ρ.per] at h
    have := ρ.inj _ _ (by omega) (by omega) h; omega

variable (hσ : ∀ q, σ q = flip (N.out q))
include hσ

/-- The payoff of the policy that always does the opposite. -/
theorem value (ho : payoff G (polM N σ) N = v) :
    v * ρ.m = ((ρ.m : ℝ) - ρ.k) * G.T + ρ.k * G.S := by
  have hm : (0 : ℝ) < ρ.m := by have := ρ.hm; positivity
  have hst : ∀ t, stage G (polM N σ) N t = G.T + (if N.out (pos N σ t) = .D then G.S - G.T else 0) := by
    intro t; rw [polM_stage, hσ]; cases N.out (pos N σ t) <;> simp [flip, Game.pay]
  rw [← ho, payoff_eq G _ _ ρ.e ρ.m ρ.hm (fun t ht => by rw [hst, hst, ρ.per' t ht]),
    div_mul_cancel₀ _ hm.ne']
  simp only [hst, Finset.sum_add_distrib, ← Finset.sum_filter, sum_const, card_range, nsmul_eq_mul]
  change _ + (ρ.k : ℝ) * _ = _; ring

theorem k_bounds (ho : payoff G (polM N σ) N = v) (h1 : G.S < v) (h2 : v < G.T) :
    1 ≤ ρ.k ∧ ρ.k + 1 ≤ ρ.m := by
  have hm : (0 : ℝ) < ρ.m := by have := ρ.hm; positivity
  have hv := ρ.value hσ ho
  have hk : ρ.k ≤ ρ.m := (Finset.card_filter_le _ _).trans (by rw [card_range])
  constructor
  · by_contra h
    have h0 : ρ.k = 0 := by omega
    rw [h0] at hv; push_cast at hv; nlinarith
  · by_contra h
    have h0 : ρ.k = ρ.m := by omega
    rw [h0] at hv; nlinarith

omit hσ in
theorem both (h : 1 ≤ ρ.k ∧ ρ.k + 1 ≤ ρ.m) (o : Act) : ∃ i < ρ.m, N.out (pos N σ (ρ.e + i)) = o := by
  cases o with
  | D =>
    obtain ⟨i, hi⟩ := Finset.card_pos.1 (show 0 < ρ.k from h.1)
    rw [Finset.mem_filter, Finset.mem_range] at hi; exact ⟨i, hi⟩
  | C =>
    by_contra hall
    have : ρ.k = ρ.m := by
      unfold k
      rw [Finset.filter_true_of_mem, card_range]
      intro i hi
      cases h1 : N.out (pos N σ (ρ.e + i)) with
      | C => exact absurd ⟨i, Finset.mem_range.1 hi, h1⟩ hall
      | D => rfl
    omega

/-- **Skipping the start.** If the initial state lies outside the cycle, it must be a trap for a player
who copies its output; otherwise the player could enter the cycle directly and save a state. -/
theorem startup (V : View G c N v) (hc : Convex' c) (ho : payoff G (polM N σ) N = v)
    (he : 1 ≤ ρ.e) (hb : 1 ≤ ρ.k ∧ ρ.k + 1 ≤ ρ.m) : N.trans N.init (N.out N.init) = N.init := by
  classical
  by_contra hp
  set o := N.out N.init with ho'
  obtain ⟨i, hi, hw⟩ := ρ.both hb (flip o)
  set w := pos N σ (ρ.e + i) with hwdef
  have hff : ∀ x : Act, flip (flip x) = x := by intro x; cases x <;> rfl
  have hfne : ∀ x : Act, flip x ≠ x := by intro x; cases x <;> decide
  have hwne : w ≠ N.init := by
    intro h; rw [h, ← ho'] at hw; exact hfne o hw.symm
  have hσw : σ w = o := by rw [hσ, hw, hff]
  obtain ⟨j, -, hj⟩ := ρ.surj (N.trans N.init o)
  have hne : ∀ t, pos N σ (j + t) ≠ N.init := by
    intro t
    cases t with
    | zero => rw [add_zero, hj]; exact hp
    | succ t => rw [← add_assoc, pos_succ]; exact ρ.nxt_ne he _
  let M' : Machine :=
    { Q := {x // x ≠ N.init}, init := ⟨w, hwne⟩, out := fun x => σ x.1,
      trans := fun x o' => if x.1 = w ∧ o' = o then ⟨N.trans N.init o, hp⟩ else ⟨nxt N σ x.1, ρ.nxt_ne he _⟩ }
  let Q' : ℕ → {x // x ≠ N.init} := fun t => Nat.casesOn t ⟨w, hwne⟩ (fun t => ⟨pos N σ (j + t), hne t⟩)
  let P' : ℕ → N.Q := fun t => Nat.casesOn t N.init (fun t => pos N σ (j + t))
  have hrun := run_eq M' N Q' P' rfl rfl
    (by intro t
        cases t with
        | zero =>
          change (⟨pos N σ (j + 0), _⟩ : {x // x ≠ N.init}) = if w = w ∧ o = o then _ else _
          rw [ite_eq_left ⟨rfl, rfl⟩]; exact Subtype.ext hj
        | succ t =>
          change (⟨pos N σ (j + (t + 1)), _⟩ : {x // x ≠ N.init}) =
            if pos N σ (j + t) = w ∧ N.out (pos N σ (j + t)) = o then _ else _
          rw [ite_eq_right]
          · exact Subtype.ext (pos_succ N σ _)
          · rintro ⟨h1, h2⟩; rw [h1, hw] at h2; exact hfne o h2)
    (by intro t
        cases t with
        | zero => change pos N σ (j + 0) = N.trans N.init (σ w); rw [hσw]; exact hj
        | succ t => exact pos_succ N σ _)
  have hpay : payoff G M' N = v := by
    rw [← ho]; apply payoff_shift 1 j; intro t
    rw [polM_stage]; unfold stage; rw [hrun, add_comm 1 t]
  have hs : M'.size < N.size := Fintype.card_subtype_lt (p := fun x => x ≠ N.init) (x := N.init) (by simp)
  have := V.small hc M' hs
  linarith

end Rho

/-- Always cooperating with a machine that then never defects twice in a row. -/
theorem coop_bound (hG : G.Valid) (N : Machine) (h : ∀ q, N.out q = .D → N.out (N.trans q .C) = .C) :
    (G.R + G.S) / 2 ≤ payoff G (constM .C) N := by
  have := hG.hTR; have := hG.hRP; have := hG.hPS
  have h1 := payoff_window (G := G) (M := constM .C) (N := N) (n := 2) (by norm_num) (G.R + G.S) (by
    intro t
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero]
    have h2 := h (run (constM .C) N t).2
    change _ ≤ G.pay .C (N.out (run (constM .C) N t).2) + G.pay .C (N.out (N.trans (run (constM .C) N t).2 .C))
    cases h3 : N.out (run (constM .C) N t).2
    · cases N.out (N.trans (run (constM .C) N t).2 .C) <;> simp only [Game.pay] <;> linarith
    · rw [h2 h3]; simp only [Game.pay]; linarith)
  exact_mod_cast h1

/-- If the initial state cooperates and stays when the player cooperates, the player can earn `R`. -/
theorem stay_bound (N : Machine) (h1 : N.out N.init = .C) (h2 : N.trans N.init .C = N.init) :
    G.R ≤ payoff G (constM .C) N := by
  have h : ∀ t, (run (constM .C) N t).2 = N.init := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => change N.trans (run (constM .C) N t).2 .C = _; rw [ih, h2]
  apply payoff_ge; intro t
  change _ ≤ G.pay .C (N.out (run (constM .C) N t).2)
  rw [h, h1]; exact le_rfl

/-! ### Three states -/

/-- The two-state replies used for `n = 3`; `z` is the state after two rounds of cooperation. -/
def dev3 (z x : Act) : Machine :=
  { Q := Act, init := x, out := id,
    trans := fun q o => match q, o with
      | .D, _ => .C
      | .C, .D => .D
      | .C, .C => z }

theorem dev3_size (z x : Act) : (dev3 z x).size = 2 := by simp [Machine.size, dev3]; rfl

theorem three_dev (hG : G.Valid) (N : Machine) (y x₁ x₂ : N.Q) (hall : ∀ q, q = y ∨ q = x₁ ∨ q = x₂)
    (h12 : x₁ ≠ x₂) (oy : N.out y = .D) (o1 : N.out x₁ = .C) (o2 : N.out x₂ = .C)
    (ty : N.trans y .C = x₁) (t1 : N.trans x₁ .D = x₂) :
    ∃ M' : Machine, M'.size = 2 ∧ ((G.T + G.R + G.S) / 3 ≤ payoff G M' N ∨
      (G.T + G.R) / 2 ≤ payoff G M' N ∨ G.R ≤ payoff G M' N) := by
  classical
  have hTR := hG.hTR
  have hy1 : y ≠ x₁ := fun h => by rw [h, o1] at oy; exact absurd oy (by decide)
  have hy2 : y ≠ x₂ := fun h => by rw [h, o2] at oy; exact absurd oy (by decide)
  have main : ∀ (z : Act) (m α β γ : ℝ), m + α - β ≤ G.T → m + γ - α ≤ G.S →
      ((N.trans x₂ .C = y ∧ z = .C ∧ m + β - γ ≤ G.R) ∨ (N.trans x₂ .C = x₁ ∧ z = .D ∧ m + β - α ≤ G.R) ∨
        (N.trans x₂ .C = x₂ ∧ z = .C ∧ m ≤ G.R)) →
      ∃ M' : Machine, M'.size = 2 ∧ m ≤ payoff G M' N := by
    intro z m α β γ e1 ey e2
    refine ⟨dev3 z (if N.init = x₁ then .D else .C), dev3_size _ _, ?_⟩
    set M' := dev3 z (if N.init = x₁ then .D else .C) with hM'
    have hinv : ∀ t, run M' N t = ((.C : Act), y) ∨ run M' N t = ((.D : Act), x₁) ∨
        run M' N t = ((.C : Act), x₂) := by
      intro t
      induction t with
      | zero =>
        have h0 : run M' N 0 = ((if N.init = x₁ then .D else .C : Act), N.init) := rfl
        rcases hall N.init with h | h | h
        · left; rw [h0, h, ite_eq_right hy1]
        · right; left; rw [h0, h, ite_eq_left rfl]
        · right; right; rw [h0, h, ite_eq_right h12.symm]
      | succ t ih =>
        rcases ih with h | h | h
        · right; left; rw [run, h]
          change (M'.trans (.C : Act) (N.out y), N.trans y .C) = _
          rw [oy, ty]; rfl
        · right; right; rw [run, h]
          change (M'.trans (.D : Act) (N.out x₁), N.trans x₁ .D) = _
          rw [o1, t1]; rfl
        · have h3 : run M' N (t + 1) = ((z : Act), N.trans x₂ .C) := by
            rw [run, h]
            change (M'.trans (.C : Act) (N.out x₂), N.trans x₂ .C) = _
            rw [o2]; rfl
          rw [h3]
          rcases e2 with ⟨a, b, -⟩ | ⟨a, b, -⟩ | ⟨a, b, -⟩
          · left; rw [a, b]
          · right; left; rw [a, b]
          · right; right; rw [a, b]
    let ψ : N.Q → ℝ := fun q => if q = x₁ then α else if q = x₂ then β else γ
    have p1 : ψ x₁ = α := by simp [ψ]
    have p2 : ψ x₂ = β := by simp [ψ, h12.symm]
    have py : ψ y = γ := by simp [ψ, hy1, hy2]
    apply payoff_ge_pot (fun q => ψ q.2)
    intro t
    have hn : (run M' N (t + 1)).2 = N.trans (run M' N t).2 (M'.out (run M' N t).1) := rfl
    simp only [hn]; unfold stage
    rcases hinv t with h | h | h <;> rw [h]
    · change m + ψ y - ψ (N.trans y .C) ≤ G.pay .C (N.out y)
      rw [py, ty, p1, oy]; exact ey
    · change m + ψ x₁ - ψ (N.trans x₁ .D) ≤ G.pay .D (N.out x₁)
      rw [p1, t1, p2, o1]; exact e1
    · change m + ψ x₂ - ψ (N.trans x₂ .C) ≤ G.pay .C (N.out x₂)
      rw [p2, o2]
      rcases e2 with ⟨a, -, b⟩ | ⟨a, -, b⟩ | ⟨a, -, b⟩ <;> rw [a]
      · rw [py]; exact b
      · rw [p1]; exact b
      · rw [p2]; simpa [Game.pay] using b
  rcases hall (N.trans x₂ .C) with h | h | h
  · obtain ⟨M', h1, h2⟩ := main .C ((G.T + G.R + G.S) / 3) 0 ((G.T + G.R + G.S) / 3 - G.T)
      (G.S - (G.T + G.R + G.S) / 3) (by linarith) (by linarith) (Or.inl ⟨h, rfl, by linarith⟩)
    exact ⟨M', h1, Or.inl h2⟩
  · obtain ⟨M', h1, h2⟩ := main .D ((G.T + G.R) / 2) 0 ((G.T + G.R) / 2 - G.T)
      (G.S - (G.T + G.R) / 2) (by linarith) (by linarith) (Or.inr (Or.inl ⟨h, rfl, by linarith⟩))
    exact ⟨M', h1, Or.inr (Or.inl h2)⟩
  · obtain ⟨M', h1, h2⟩ := main .C G.R 0 0 (G.S - G.R) (by linarith) (by linarith)
      (Or.inr (Or.inr ⟨h, rfl, le_rfl⟩))
    exact ⟨M', h1, Or.inr (Or.inr h2)⟩

/-! ### The opposite diagonal -/

/-- The part of the opposite diagonal that the size of the cycle alone decides. -/
theorem size_count {n m k : ℕ} (h3 : 3 ≤ n) (hm : m ≤ n) (hk : 1 ≤ k) (hkm : k + 1 ≤ m) :
    6 * (m - k) ≤ m * (n - 1) ∨ (k = 1 ∧ ((n = 3 ∧ m = 2) ∨ (n = 3 ∧ m = 3) ∨ (n = 4 ∧ m = 3) ∨
      (n = 4 ∧ m = 4) ∨ (n = 5 ∧ m = 4) ∨ (n = 5 ∧ m = 5))) := by
  by_cases h7 : 7 ≤ n
  · left
    have : m * 6 ≤ m * (n - 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  · have : n ≤ 6 := by omega
    interval_cases n <;> omega

theorem num_big {G : Game} (hG : G.Valid) {n m k : ℕ} {δ v : ℝ} (h3 : 3 ≤ n) (hk : 1 ≤ k)
    (hkm : k + 1 ≤ m) (h : 6 * (m - k) ≤ m * (n - 1)) (hv : v * m = ((m : ℝ) - k) * G.T + k * G.S)
    (hf : ((n : ℝ) - 1) * δ ≤ v - G.P) :
    δ ≤ max (((G.R - G.P) - (G.T - G.R)) / 2) ((G.T - G.R) / 2) := by
  have hTR := hG.hTR; have hRP := hG.hRP; have hPS := hG.hPS
  set K := max (((G.R - G.P) - (G.T - G.R)) / 2) ((G.T - G.R) / 2) with hK
  have k1 : ((G.R - G.P) - (G.T - G.R)) / 2 ≤ K := le_max_left _ _
  have k2 : (G.T - G.R) / 2 ≤ K := le_max_right _ _
  have hmr : (0 : ℝ) < m := by have : 0 < m := by omega
                               positivity
  have hnr : (3 : ℝ) ≤ n := by exact_mod_cast h3
  have hkr : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hkmr : (k : ℝ) + 1 ≤ m := by exact_mod_cast hkm
  have hr : 6 * ((m : ℝ) - k) ≤ m * ((n : ℝ) - 1) := by
    have : ((6 * (m - k) : ℕ) : ℝ) ≤ ((m * (n - 1) : ℕ) : ℝ) := by exact_mod_cast h
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at this
    exact_mod_cast this
  have h1 : (m : ℝ) * (((n : ℝ) - 1) * δ) ≤ m * (v - G.P) := mul_le_mul_of_nonneg_left hf hmr.le
  have h2 : (m : ℝ) * (v - G.P) = (m - k) * (G.T - G.P) + k * (G.S - G.P) := by linear_combination hv
  have h4 : (k : ℝ) * (G.S - G.P) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hkr (by linarith)
  have h5 : ((m : ℝ) - k) * (G.T - G.P) ≤ (m - k) * (6 * K) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h6 : 6 * ((m : ℝ) - k) * K ≤ m * ((n : ℝ) - 1) * K := mul_le_mul_of_nonneg_right hr (by linarith)
  have h7 : (m : ℝ) * ((n : ℝ) - 1) * δ ≤ m * ((n : ℝ) - 1) * K := by linarith
  exact le_of_mul_le_mul_left h7 (mul_pos hmr (by linarith))

theorem View.opp_bound (V : View G c N v) (hG : G.Valid) (hc : Convex' c) (ρ : Rho N σ)
    (hσ : ∀ q, σ q = flip (N.out q)) (ho : payoff G (polM N σ) N = v) (hvo : v < G.T + G.S - G.P)
    (hst : ρ.e = 1 → ρ.k = 1 → N.out N.init = .C) :
    c 2 - c 1 ≤ lamAlt G ∨ (0 ≤ G.R + G.S - 2 * G.P ∧
      c 2 - c 1 ≤ max (((G.R - G.P) - (G.T - G.R)) / 2) ((G.T - G.R) / 2)) := by
  have hTR := hG.hTR; have hRP := hG.hRP; have hPS := hG.hPS; have hTS := hG.hTS
  have hvP := V.gt_P hG hc
  have hf := V.floor hG
  have hb := ρ.k_bounds hσ ho (by linarith) (by linarith)
  have hv := ρ.value hσ ho
  have hn2 := V.two
  have hsz := ρ.sz
  have hgap := hc.gap 1 (N.size - 1) le_rfl
  rw [Nat.add_sub_cancel' (by omega), Nat.cast_sub (by omega)] at hgap
  push_cast at hgap
  have hf' : ((N.size : ℝ) - 1) * (c 2 - c 1) ≤ v - G.P := hgap.trans hf
  have hδ := hc.first
  -- with one defecting state in the cycle, the opponent never defects twice against a cooperator
  have hcoop : ρ.k = 1 → ρ.e ≤ 1 → ((N.size : ℝ) - 1) * (c 2 - c 1) ≤ v - (G.R + G.S) / 2 := by
    intro hk he
    obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.1 hk
    have huniq : ∀ i < ρ.m, N.out (pos N σ (ρ.e + i)) = .D → i = i₀ := by
      intro i hi hD
      have : i ∈ ({i₀} : Finset ℕ) := by rw [← hi₀, Finset.mem_filter, Finset.mem_range]; exact ⟨hi, hD⟩
      exact Finset.mem_singleton.1 this
    have h1 := coop_bound hG N (by
      intro q hq
      obtain ⟨i, hi, rfl⟩ := ρ.surj q
      by_cases hie : i < ρ.e
      · exfalso
        have h0 : i = 0 := by omega
        have := hst (by omega) hk
        rw [h0] at hq; change N.out N.init = _ at hq; rw [this] at hq; exact absurd hq (by decide)
      · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hie)
        have hr := huniq r (by omega) hq
        have h2 : N.trans (pos N σ (ρ.e + r)) .C = pos N σ (ρ.e + r + 1) := by
          rw [pos_succ, nxt, hσ, hq]; rfl
        rw [h2]
        cases h3 : N.out (pos N σ (ρ.e + r + 1)) with
        | C => rfl
        | D =>
          exfalso
          by_cases h4 : r + 1 < ρ.m
          · have := huniq (r + 1) h4 (by rw [← add_assoc]; exact h3); omega
          · rw [add_assoc, show r + 1 = ρ.m by omega, ρ.per] at h3
            have := huniq 0 ρ.hm h3; omega)
    have h2 := V.opt (constM .C)
    rw [constM_size] at h2
    linarith
  have hlam : G.R + G.S - 2 * G.P < 0 → c 2 - c 1 ≤ ((G.T + G.S) / 2 - G.P) → c 2 - c 1 ≤ lamAlt G :=
    fun h h' => le_min (by linarith) h'
  have hKl := le_max_left (((G.R - G.P) - (G.T - G.R)) / 2) ((G.T - G.R) / 2)
  have hKr := le_max_right (((G.R - G.P) - (G.T - G.R)) / 2) ((G.T - G.R) / 2)
  set K := max (((G.R - G.P) - (G.T - G.R)) / 2) ((G.T - G.R) / 2)
  rcases hn2.eq_or_lt with h2 | h3
  · -- two states
    left
    have hm : ρ.m = 2 := by omega
    have hk : ρ.k = 1 := by omega
    have h4 := hcoop hk (by omega)
    rw [hm, hk] at hv; rw [← h2] at h4 hf'
    push_cast at hv h4 hf'
    exact le_min (by linarith) (by linarith)
  have h3r : (3 : ℝ) ≤ N.size := by exact_mod_cast h3
  by_cases hAs : G.R + G.S - 2 * G.P < 0
  · left; apply hlam hAs
    have : 2 * (c 2 - c 1) ≤ ((N.size : ℝ) - 1) * (c 2 - c 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  right
  refine ⟨not_lt.1 hAs, ?_⟩
  rcases size_count (show 3 ≤ N.size from h3) (show ρ.m ≤ N.size by omega) hb.1 hb.2 with h | ⟨hk, h⟩
  · exact num_big hG h3 hb.1 hb.2 h hv hf'
  have hcc := hcoop hk (by omega)
  rw [hk] at hv
  by_contra hcon
  push Not at hcon
  rcases h with ⟨hn, hm⟩ | ⟨hn, hm⟩ | ⟨hn, hm⟩ | ⟨hn, hm⟩ | ⟨hn, hm⟩ | ⟨hn, hm⟩ <;>
    rw [hn] at hcc hf' <;> rw [hm] at hv <;> push_cast at hcc hf' hv
  · -- three states, cycle of length two: the opponent's start would be a trap that pays `R`
    have h1 := hst (by omega) hk
    have h4 := ρ.startup hσ V hc ho (by omega) hb
    rw [h1] at h4
    have := V.best (constM .C)
    have := stay_bound (G := G) N h1 h4
    linarith
  · -- three states, all in the cycle
    have he : ρ.e = 0 := by omega
    obtain ⟨i, hi, hD⟩ := ρ.both hb .D
    have hper := ρ.per' i (by omega)
    rw [he, zero_add] at hD
    have hinj := ρ.inj
    have huniq : ∀ j < 3, j ≠ i → N.out (pos N σ j) = .C := by
      intro j hj hji
      cases h1 : N.out (pos N σ j) with
      | C => rfl
      | D =>
        exfalso
        obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.1 hk
        have a1 : i ∈ ({i₀} : Finset ℕ) := by
          rw [← hi₀, Finset.mem_filter, Finset.mem_range, he, zero_add]; exact ⟨hi, hD⟩
        have a2 : j ∈ ({i₀} : Finset ℕ) := by
          rw [← hi₀, Finset.mem_filter, Finset.mem_range, he, zero_add]; exact ⟨by omega, h1⟩
        rw [Finset.mem_singleton] at a1 a2; omega
    have hp3 : ∀ j, pos N σ (j + 3) = pos N σ j := fun j => by
      have := ρ.per' j (by omega); rwa [hm] at this
    have hmod : ∀ j, pos N σ (j % 3) = pos N σ j := fun j => Function.Periodic.map_mod_nat hp3 j
    have o1 : N.out (pos N σ (i + 1)) = .C := by
      rw [← hmod]; exact huniq _ (Nat.mod_lt _ (by norm_num)) (by omega)
    have o2 : N.out (pos N σ (i + 2)) = .C := by
      rw [← hmod]; exact huniq _ (Nat.mod_lt _ (by norm_num)) (by omega)
    obtain ⟨M', hs, hM⟩ := three_dev hG N (pos N σ i) (pos N σ (i + 1)) (pos N σ (i + 2))
      (by intro q
          obtain ⟨j, hj, rfl⟩ := ρ.surj q
          have hc3 : j % 3 = i % 3 ∨ j % 3 = (i + 1) % 3 ∨ j % 3 = (i + 2) % 3 := by omega
          rcases hc3 with h | h | h
          · left; rw [← hmod j, h, hmod]
          · right; left; rw [← hmod j, h, hmod]
          · right; right; rw [← hmod j, h, hmod])
      (by intro h
          rw [← hmod (i + 1), ← hmod (i + 2)] at h
          have := hinj _ _ (by omega) (by omega) h; omega)
      hD o1 o2
      (by rw [pos_succ, nxt, hσ, hD]; rfl)
      (by rw [show i + 2 = i + 1 + 1 by rfl, pos_succ N σ (i + 1), nxt, hσ (pos N σ (i + 1)), o1]; rfl)
    have h4 := V.opt M'
    rw [hs, hn] at h4
    have h5 := hc.conv 1 le_rfl
    norm_num at h5
    rcases hM with hM | hM | hM <;> linarith
  all_goals linarith

/-! ### The two players together -/

theorem flip_of_ne {x y : Act} (h : x ≠ y) : x = flip y := by cases x <;> cases y <;> simp_all [flip]

/-- On the opposite diagonal, with one start-up state and one defecting state in the opponent's cycle,
the opponent starts by cooperating. -/
theorem start_C (hG : G.Valid) {c₁ c₂ : ℕ → ℝ} (hc₁ : Convex' c₁) (hc₂ : Convex' c₂) {M : Machine}
    {v₂ : ℝ} {σ' : M.Q → Act} (hsz : M.size = N.size)
    (V₁ : View G c₁ N (payoff G M N)) (V₂ : View G c₂ M v₂) (hsum : payoff G M N + v₂ = G.T + G.S)
    (ρ : Rho N σ) (ρ' : Rho M σ') (hσ : ∀ q, σ q = flip (N.out q)) (hσ' : ∀ q, σ' q = flip (M.out q))
    (o₁ : payoff G (polM N σ) N = payoff G M N) (o₂ : payoff G (polM M σ') M = v₂)
    (a : ℕ) (htail : ∀ t, a ≤ t → M.out (run M N t).1 ≠ N.out (run M N t).2)
    (he : ρ.e = 1) (hk : ρ.k = 1) : N.out N.init = .C := by
  have hTR := hG.hTR; have hRP := hG.hRP; have hPS := hG.hPS; have hTS := hG.hTS
  have p1 := V₁.gt_P hG hc₁
  have p2 := V₂.gt_P hG hc₂
  have hb := ρ.k_bounds hσ o₁ (by linarith) (by linarith)
  have hb' := ρ'.k_bounds hσ' o₂ (by linarith) (by linarith)
  have s1 := ρ.sz
  have s2 := ρ'.sz
  cases hN : N.out N.init with
  | C => rfl
  | D =>
  exfalso
  have tN := ρ.startup hσ V₁ hc₁ o₁ (by omega) hb
  rw [hN] at tN
  -- the other machine has a start-up state as well
  have he' : 1 ≤ ρ'.e := by
    by_contra hlt
    have hm' : ρ'.m = ρ.m + 1 := by omega
    obtain ⟨j, -, hj⟩ := ρ.surj (run M N a).2
    obtain ⟨j', -, hj'⟩ := ρ'.surj (run M N a).1
    have hcomp : ∀ t, a ≤ t → M.out (run M N t).1 = flip (N.out (run M N t).2) :=
      fun t ht => flip_of_ne (htail t ht)
    have hcomp' : ∀ t, a ≤ t → N.out (run M N t).2 = flip (M.out (run M N t).1) :=
      fun t ht => flip_of_ne (htail t ht).symm
    have hN : ∀ r, (run M N (a + r)).2 = pos N σ (j + r) := by
      intro r
      induction r with
      | zero => exact hj.symm
      | succ r ih =>
        rw [← add_assoc, ← add_assoc, pos_succ, ← ih, nxt, hσ, ← hcomp _ (by omega)]; rfl
    have hM : ∀ r, (run M N (a + r)).1 = pos M σ' (j' + r) := by
      intro r
      induction r with
      | zero => exact hj'.symm
      | succ r ih =>
        rw [← add_assoc, ← add_assoc, pos_succ, ← ih, nxt, hσ', ← hcomp' _ (by omega)]; rfl
    have q1 : ∀ r, ρ.e ≤ r → (run M N (a + (r + ρ.m))).2 = (run M N (a + r)).2 := by
      intro r hr; rw [hN, hN, ← add_assoc]; exact ρ.per' _ (by omega)
    have q2 : ∀ r, ρ.e ≤ r → N.out (run M N (a + (r + ρ'.m))).2 = N.out (run M N (a + r)).2 := by
      intro r hr
      rw [hcomp' _ (by omega), hcomp' (a + r) (by omega), hM, hM, ← add_assoc, ρ'.per' _ (by omega)]
    have q3 : ∀ r, ρ.e ≤ r → N.out (run M N (a + (r + 1))).2 = N.out (run M N (a + r)).2 := by
      intro r hr
      rw [← q1 (r + 1) (by omega), ← q2 r hr, hm']; congr 4; omega
    have q4 : ∀ x, N.out (run M N (a + (ρ.e + x))).2 = N.out (run M N (a + ρ.e)).2 := by
      intro x
      induction x with
      | zero => rfl
      | succ x ih => rw [← add_assoc ρ.e, q3 _ (by omega), ih]
    have q5 : ∀ i, N.out (pos N σ (ρ.e + i)) = N.out (run M N (a + ρ.e)).2 := by
      intro i
      have hm := ρ.hm
      have h1 : j ≤ ρ.m * j := Nat.le_mul_of_pos_left _ hm
      rw [← ρ.per_mul (ρ.e + i) (by omega) j, ← q4 (i + ρ.m * j - j), hN]; congr 2; omega
    obtain ⟨i, _, hi⟩ := ρ.both hb .C
    obtain ⟨i', _, hi'⟩ := ρ.both hb .D
    rw [q5] at hi hi'; rw [hi] at hi'; exact absurd hi' (by decide)
  have tM := ρ'.startup hσ' V₂ hc₂ o₂ he' hb'
  cases hM : M.out M.init with
  | C =>
    -- then player 2 could earn `R`, more than the share that is left
    rw [hM] at tM
    have h1 := V₂.best (constM .C)
    have h2 := stay_bound (G := G) M hM tM
    have hv := ρ.value hσ o₁
    rw [hk] at hv
    have hm2 : (2 : ℝ) ≤ ρ.m := by exact_mod_cast (show 2 ≤ ρ.m by omega)
    push_cast at hv
    have h3 : (ρ.m : ℝ) * (payoff G M N - (G.T + G.S) / 2) = (ρ.m - 2) * ((G.T - G.S) / 2) := by
      linear_combination hv
    have h4 : 0 ≤ ((ρ.m : ℝ) - 2) * ((G.T - G.S) / 2) := mul_nonneg (by linarith) (by linarith)
    have h5 : 0 ≤ payoff G M N - (G.T + G.S) / 2 := by
      by_contra hneg
      have := mul_neg_of_pos_of_neg (show (0 : ℝ) < ρ.m by linarith) (not_le.1 hneg)
      linarith
    linarith
  | D =>
    -- then both machines defect forever
    rw [hM] at tM
    have hrun : ∀ t, run M N t = (M.init, N.init) := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih => rw [run, ih]; simp only [hM, hN, tM, tN]
    have : payoff G M N ≤ G.P := payoff_le G _ _ _ (fun _ => 0) (fun t => by
      unfold stage; rw [hrun]; simp [hM, hN, Game.pay])
    linarith

/-! ### From the equilibrium to the two views -/

theorem IsNE.symm {c₁ c₂ : ℕ → ℝ} {M : Machine} (h : IsNE G c₁ c₂ M N) : IsNE G c₂ c₁ N M := ⟨h.2, h.1⟩

theorem IsNE.size_le {c₁ c₂ : ℕ → ℝ} (hc₁ : Convex' c₁) {M : Machine} (h : IsNE G c₁ c₂ M N) :
    M.size ≤ N.size := by
  by_contra hlt
  obtain ⟨σ, hσ⟩ := exists_pol (G := G) M N
  have h1 := h.1 (polM N σ)
  rw [polM_size] at h1
  have := hc₁.lt (size_pos N) (not_le.1 hlt)
  linarith

theorem IsNE.size_eq {c₁ c₂ : ℕ → ℝ} (hc₁ : Convex' c₁) (hc₂ : Convex' c₂) {M : Machine}
    (h : IsNE G c₁ c₂ M N) : M.size = N.size := le_antisymm (h.size_le hc₁) (h.symm.size_le hc₂)

theorem IsNE.view {c₁ c₂ : ℕ → ℝ} (hc₁ : Convex' c₁) (hc₂ : Convex' c₂) {M : Machine}
    (h : IsNE G c₁ c₂ M N) (h2 : 2 ≤ N.size) : View G c₁ N (payoff G M N) := by
  have hs := h.size_eq hc₁ hc₂
  refine ⟨h2, fun M' => by have := h.1 M'; rwa [hs] at this, fun M' => ?_⟩
  obtain ⟨σ, hσ⟩ := exists_pol (G := G) M' N
  have h1 := h.1 (polM N σ)
  rw [polM_size, hs] at h1; linarith

/-- With one state each, only mutual defection is an equilibrium. -/
theorem IsNE.two_le (hG : G.Valid) {c₁ c₂ : ℕ → ℝ} (hc₁ : Convex' c₁) (hc₂ : Convex' c₂) {M : Machine}
    (h : IsNE G c₁ c₂ M N) (hne : Nontrivial' G M N) : 2 ≤ N.size := by
  by_contra hlt
  have hN : N.size = 1 := by have := size_pos N; omega
  have hM : M.size = 1 := by rw [h.size_eq hc₁ hc₂, hN]
  have hsub : ∀ K : Machine, K.size = 1 → ∀ q : K.Q, q = K.init := fun K hK q => by
    have := Fintype.card_le_one_iff_subsingleton.1 (le_of_eq hK); exact Subsingleton.elim _ _
  have hopt : ∀ {c c' : ℕ → ℝ} {K K' : Machine}, IsNE G c c' K K' → K'.size = 1 → Opt G c K K' := by
    intro c c' K K' hh hK t M'
    rw [hsub K' hK (run K K' t).2]; exact hh.1 M'
  have dM := one_state hG (hopt h hN) hM hN
  have dN := one_state hG (hopt h.symm hM) hN hM
  apply hne
  have hP : ∀ K K' : Machine, K.size = 1 → K'.size = 1 → K.out K.init = .D → K'.out K'.init = .D →
      payoff G K K' = G.P := by
    intro K K' hK hK' h1 h1'
    have hst : ∀ t, stage G K K' t = G.P := fun t => by
      unfold stage; rw [hsub K hK (run K K' t).1, hsub K' hK' (run K K' t).2, h1, h1']; rfl
    exact le_antisymm (payoff_le G _ _ _ (fun _ => 0) (fun t => by rw [hst]; simp))
      (payoff_ge G _ _ _ (fun t => by rw [hst]))
  rw [hP M N hM hN dM dN, hP N M hN hM dN dM]

/-- `N g(N)` written with the number `n = N + 1` of states. -/
theorem gN_eq (G : Game) {n : ℕ} (hn : 2 ≤ n) :
    ((n - 1 : ℕ) : ℝ) * gN G (n - 1) = G.R - G.P - (G.T - G.P) / n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h1 : m + 2 - 1 = m + 1 := rfl
  rw [h1, gN]; push_cast
  have h2 : (m : ℝ) + 1 ≠ 0 := by positivity
  have h3 : (m : ℝ) + 1 + 1 ≠ 0 := by positivity
  have h4 : (m : ℝ) + 2 ≠ 0 := by positivity
  field_simp; ring

/-- **Theorem 2(b), "only if", with the two kinds of equilibrium.** Either the cost condition of the
password machine holds for some `N ≥ 1` (with `N + 1` the number of states, or with payoffs that add up
to `T + S`), or the payoffs add up to `T + S` and the second state costs both
players at most `λ_alt`. -/
theorem ne_cases (hG : G.Valid) {c₁ c₂ : ℕ → ℝ} (hc₁ : Convex' c₁) (hc₂ : Convex' c₂) {M : Machine}
    (h : IsNE G c₁ c₂ M N) (hne : Nontrivial' G M N) :
    (∃ K : ℕ, 1 ≤ K ∧ c₁ (K + 1) - c₁ 1 ≤ K * gN G K ∧ c₂ (K + 1) - c₂ 1 ≤ K * gN G K ∧
      (payoff G M N + payoff G N M = G.T + G.S ∨ K + 1 = N.size)) ∨
    (payoff G M N + payoff G N M = G.T + G.S ∧ max (c₁ 2 - c₁ 1) (c₂ 2 - c₂ 1) ≤ lamAlt G) := by
  have hTR := hG.hTR; have hRP := hG.hRP; have hPS := hG.hPS
  have hn := h.two_le hG hc₁ hc₂ hne
  have hs := h.size_eq hc₁ hc₂
  have V₁ := h.view hc₁ hc₂ hn
  have V₂ := h.symm.view hc₂ hc₁ (by rw [hs]; exact hn)
  obtain ⟨a₁, e₁⟩ := V₁.edge hc₁
  obtain ⟨a₂, e₂⟩ := V₂.edge hc₂
  have e₂' : ∀ t, a₂ ≤ t → ∃ σ, payoff G (polM M σ) M = payoff G N M ∧
      σ (run M N t).1 = N.out (run M N t).2 := by
    intro t ht; have := e₂ t ht; rwa [run_swap M N t] at this
  by_cases hmatch : ∃ t, max a₁ a₂ ≤ t ∧ M.out (run M N t).1 = N.out (run M N t).2
  · -- the main diagonal
    left
    obtain ⟨t, ht, hm⟩ := hmatch
    obtain ⟨σ₁, o₁, r₁⟩ := e₁ t ((le_max_left _ _).trans ht)
    obtain ⟨σ₂, o₂, r₂⟩ := e₂' t ((le_max_right _ _).trans ht)
    have hfne : ∀ x : Act, x ≠ flip x := by intro x; cases x <;> decide
    have m₁ := (V₁.pol_type hG hc₁ o₁).resolve_right (fun h => hfne (N.out (run M N t).2) (by
      rw [← h, r₁, hm]))
    have m₂ := (V₂.pol_type hG hc₂ o₂).resolve_right (fun h => hfne (M.out (run M N t).1) (by
      rw [← h, r₂, hm]))
    have b₁ := V₁.match_bound hG hc₁ o₁ m₁
    have b₂ := V₂.match_bound hG hc₂ o₂ m₂
    rw [hs] at b₂
    refine ⟨N.size - 1, by omega, ?_, ?_, Or.inr (by omega)⟩ <;>
      rw [gN_eq G hn, Nat.sub_add_cancel (by omega)] <;> assumption
  · -- the opposite diagonal
    have htail : ∀ t, max a₁ a₂ ≤ t → M.out (run M N t).1 ≠ N.out (run M N t).2 :=
      fun t ht hh => hmatch ⟨t, ht, hh⟩
    set a := max a₁ a₂ with ha
    obtain ⟨σ₁, o₁, r₁⟩ := e₁ a (le_max_left _ _)
    obtain ⟨σ₂, o₂, r₂⟩ := e₂' a (le_max_right _ _)
    have m₁ := (V₁.pol_type hG hc₁ o₁).resolve_left (fun h => htail a le_rfl (by rw [← r₁, h]))
    have m₂ := (V₂.pol_type hG hc₂ o₂).resolve_left (fun h => htail a le_rfl (by rw [← r₂, h]))
    have hsum : payoff G M N + payoff G N M = G.T + G.S := by
      obtain ⟨b, L, hL, hr⟩ := run_periodic M N
      have hLp : (0 : ℝ) < L := by positivity
      rw [payoff_eq G M N (b + a) L hL (fun t ht => stage_periodic hr t (by omega)),
        payoff_eq G N M (b + a) L hL (fun t ht => by
          simp only [stage, run_swap M N, hr t (show b ≤ t by omega)]),
        ← add_div, ← Finset.sum_add_distrib, div_eq_iff hLp.ne']
      have : ∀ i ∈ range L, stage G M N (b + a + i) + stage G N M (b + a + i) = G.T + G.S := by
        intro i _
        have h1 := flip_of_ne (htail (b + a + i) (by omega))
        simp only [stage, run_swap M N (b + a + i), Prod.fst_swap, Prod.snd_swap]
        rw [h1]; cases N.out (run M N (b + a + i)).2 <;> simp only [flip, Game.pay] <;> ring
      rw [Finset.sum_congr rfl this]; simp only [sum_const, card_range, nsmul_eq_mul]; ring
    have p1 := V₁.gt_P hG hc₁
    have p2 := V₂.gt_P hG hc₂
    obtain ⟨ρ₁⟩ := exists_rho (V₁.span hc₁ o₁)
    obtain ⟨ρ₂⟩ := exists_rho (V₂.span hc₂ o₂)
    have B₁ := V₁.opp_bound hG hc₁ ρ₁ m₁ o₁ (by linarith)
      (start_C hG hc₁ hc₂ hs V₁ V₂ hsum ρ₁ ρ₂ m₁ m₂ o₁ o₂ a htail)
    have B₂ := V₂.opp_bound hG hc₂ ρ₂ m₂ o₂ (by linarith)
      (start_C hG hc₂ hc₁ hs.symm V₂ V₁ (by linarith) ρ₂ ρ₁ m₂ m₁ o₂ o₁ a (by
        intro t ht; rw [run_swap M N t]; exact (htail t ht).symm))
    by_cases hreg : 0 ≤ G.R + G.S - 2 * G.P
    · have halt : lamAlt G = (G.T - G.R) / 2 := min_eq_left (by linarith)
      have hle : ∀ {x : ℝ}, (x ≤ lamAlt G ∨ (0 ≤ G.R + G.S - 2 * G.P ∧
          x ≤ max (((G.R - G.P) - (G.T - G.R)) / 2) ((G.T - G.R) / 2))) →
          x ≤ max (((G.R - G.P) - (G.T - G.R)) / 2) ((G.T - G.R) / 2) := by
        rintro x (hx | hx)
        · rw [halt] at hx; exact hx.trans (le_max_right _ _)
        · exact hx.2
      have B₁' := hle B₁
      have B₂' := hle B₂
      rcases le_total (((G.R - G.P) - (G.T - G.R)) / 2) ((G.T - G.R) / 2) with hK | hK
      · rw [max_eq_right hK] at B₁' B₂'
        right; exact ⟨hsum, by rw [halt]; exact max_le B₁' B₂'⟩
      · rw [max_eq_left hK] at B₁' B₂'
        left
        have hg : ((1 : ℕ) : ℝ) * gN G 1 = ((G.R - G.P) - (G.T - G.R)) / 2 := by
          rw [gN]; push_cast; ring
        exact ⟨1, le_rfl, by rw [hg]; exact B₁', by rw [hg]; exact B₂', Or.inl hsum⟩
    · right
      refine ⟨hsum, max_le ?_ ?_⟩
      · exact B₁.resolve_right (fun h => hreg h.1)
      · exact B₂.resolve_right (fun h => hreg h.1)

end MemoryCost
