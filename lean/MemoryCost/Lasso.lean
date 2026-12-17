import MemoryCost.NashDefs

/-! # Best replies that only look at the opponent's state

Against a machine `N` a *policy* `σ` chooses an action in each state of `N`. Followed from the initial
state of `N`, it runs through some states once and then through a cycle (a lasso). Some policy does at
least as well as any given machine, and it needs no more states than `N` has.

The idea that a best reply may be taken to be such a lasso goes back to Abreu and Rubinstein (1988);
it is also used in the public Lean project incrediblecrab/armchair-mathematics, of which only the
README was read. The proofs here are our own. -/

open Finset

namespace MemoryCost

variable {G : Game}

/-! ### More on averages -/

theorem payoff_shift {M N M' N' : Machine} (s s' : ℕ)
    (h : ∀ t, stage G M N (s + t) = stage G M' N' (s' + t)) : payoff G M N = payoff G M' N' := by
  obtain ⟨a, L, hL, hr⟩ := run_periodic M' N'
  have hp := stage_periodic (G := G) hr
  rw [payoff_eq G M N (s + a) L hL, payoff_eq G M' N' (s' + a) L hL]
  · congr 1; apply Finset.sum_congr rfl; intro i _; rw [add_assoc, h, add_assoc]
  · intro t ht; exact hp t (by omega)
  · intro t ht
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (show s ≤ t by omega)
    rw [add_assoc, h, h, ← add_assoc]; exact hp _ (by omega)

/-- A lower bound for every window of `n` rounds is one for the average. -/
theorem payoff_window {M N : Machine} {n : ℕ} (hn : 0 < n) (W : ℝ)
    (h : ∀ t, W ≤ ∑ j ∈ range n, stage G M N (t + j)) : W / n ≤ payoff G M N := by
  obtain ⟨a, L, hL, hr, hp⟩ := payoff_spec G M N
  have hLr : (0 : ℝ) < L := by positivity
  have hnr : (0 : ℝ) < n := by positivity
  have h1 : ∑ i ∈ range L, ∑ j ∈ range n, stage G M N (a + i + j) = n * (L * payoff G M N) := by
    rw [Finset.sum_comm]
    have : ∀ j ∈ range n, ∑ i ∈ range L, stage G M N (a + i + j) = L * payoff G M N := by
      intro j _
      rw [hp, mul_div_cancel₀ _ hLr.ne', ← window_shift _ a L (stage_periodic hr) j]
      apply Finset.sum_congr rfl; intro i _; congr 1; omega
    rw [Finset.sum_congr rfl this]; simp
  have h2 := Finset.card_nsmul_le_sum (range L) (fun i => ∑ j ∈ range n, stage G M N (a + i + j)) W
    (fun i _ => h (a + i))
  rw [h1] at h2
  simp only [card_range, nsmul_eq_mul] at h2
  rw [div_le_iff₀ hnr]
  have h3 : (L : ℝ) * W ≤ L * (payoff G M N * n) := by linarith
  exact le_of_mul_le_mul_left h3 hLr

theorem payoff_tight {M N : Machine} {v : ℝ} (φ : M.Q × N.Q → ℝ) (s : ℕ)
    (h : ∀ t, s ≤ t → stage G M N t = v + φ (run M N t) - φ (run M N (t + 1))) : payoff G M N = v := by
  obtain ⟨a, L, hL, hr⟩ := run_periodic M N
  have hL' : (0 : ℝ) < L := by positivity
  rw [payoff_eq G M N (a + s) L hL (fun t ht => stage_periodic hr t (by omega)), div_eq_iff hL'.ne']
  have : ∀ k, ∑ i ∈ range k, stage G M N (a + s + i) = v * k + φ (run M N (a + s)) - φ (run M N (a + s + k)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, h _ (by omega)]; push_cast; rw [← add_assoc]; ring
  rw [this, hr _ (by omega)]; ring

theorem payoff_ge_pot {M N : Machine} {v : ℝ} (φ : M.Q × N.Q → ℝ)
    (h : ∀ t, v + φ (run M N t) - φ (run M N (t + 1)) ≤ stage G M N t) : v ≤ payoff G M N := by
  obtain ⟨a, L, hL, hr, hp⟩ := payoff_spec G M N
  have hL' : (0 : ℝ) < L := by positivity
  rw [hp, le_div_iff₀ hL']
  have : ∀ k, v * k + φ (run M N a) - φ (run M N (a + k)) ≤ ∑ i ∈ range k, stage G M N (a + i) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]; have := h (a + k); push_cast; rw [← add_assoc]; linarith
  have h2 := this L
  rw [hr a le_rfl] at h2; linarith

/-! ### Policies -/

/-- The next state of `N` when the policy `σ` is followed. -/
def nxt (N : Machine) (σ : N.Q → Act) (q : N.Q) : N.Q := N.trans q (σ q)

/-- The state of `N` in round `t` when the policy `σ` is followed. -/
def pos (N : Machine) (σ : N.Q → Act) (t : ℕ) : N.Q := (nxt N σ)^[t] N.init

/-- The machine that follows `σ`, keeping track of the state of `N`. -/
def polM (N : Machine) (σ : N.Q → Act) : Machine :=
  { Q := N.Q, init := N.init, out := σ, trans := fun q _ => nxt N σ q }

theorem polM_size (N : Machine) (σ : N.Q → Act) : (polM N σ).size = N.size := rfl

theorem pos_succ (N : Machine) (σ : N.Q → Act) (t : ℕ) : pos N σ (t + 1) = nxt N σ (pos N σ t) :=
  Function.iterate_succ_apply' _ _ _

theorem pos_add_congr {N : Machine} {σ : N.Q → Act} {i j : ℕ} (h : pos N σ i = pos N σ j) (r : ℕ) :
    pos N σ (i + r) = pos N σ (j + r) := by
  induction r with
  | zero => exact h
  | succ r ih => rw [← add_assoc, ← add_assoc, pos_succ, pos_succ, ih]

theorem polM_run (N : Machine) (σ : N.Q → Act) (t : ℕ) : run (polM N σ) N t = (pos N σ t, pos N σ t) :=
  run_eq (polM N σ) N (pos N σ) (pos N σ) rfl rfl (fun t => pos_succ N σ t) (fun t => pos_succ N σ t) t

theorem polM_stage (N : Machine) (σ : N.Q → Act) (t : ℕ) :
    stage G (polM N σ) N t = G.pay (σ (pos N σ t)) (N.out (pos N σ t)) := by
  unfold stage; rw [polM_run]; rfl

/-- A machine that imitates the policy earns the same. -/
theorem sim {N : Machine} {σ : N.Q → Act} (M' : Machine) (κ : N.Q → M'.Q) (h0 : M'.init = κ N.init)
    (ho : ∀ q, M'.out (κ q) = σ q) (ht : ∀ q, M'.trans (κ q) (N.out q) = κ (nxt N σ q)) :
    payoff G M' N = payoff G (polM N σ) N := by
  have hrun := run_eq M' N (fun t => κ (pos N σ t)) (pos N σ) h0.symm rfl
    (fun t => by rw [ht, pos_succ]) (fun t => by rw [ho, pos_succ]; rfl)
  apply payoff_shift 0 0
  intro t
  rw [polM_stage]; unfold stage; rw [hrun]
  simp only [ho, zero_add]

/-! ### Extending a policy so that it reaches a given set -/

theorem extend (N : Machine) (Z : Set N.Q) (τ : N.Q → Act) (hcl : ∀ q ∈ Z, N.trans q (τ q) ∈ Z)
    (hre : ∃ l, go N N.init l ∈ Z) :
    ∃ σ : N.Q → Act, (∀ q ∈ Z, σ q = τ q) ∧ ∃ s, ∀ t, s ≤ t → pos N σ t ∈ Z := by
  classical
  let P : ℕ → N.Q → Prop := fun k q => ∃ l : List Act, l.length = k ∧ go N q l ∈ Z
  have hch : ∀ q, ∃ x, (q ∈ Z → x = τ q) ∧
      (∀ k, q ∉ Z → P (k + 1) q → (∀ j ≤ k, ¬ P j q) → P k (N.trans q x)) := by
    intro q
    by_cases hq : q ∈ Z
    · exact ⟨τ q, fun _ => rfl, fun _ h => absurd hq h⟩
    · by_cases hex : ∃ k, P k q
      · obtain ⟨l, hl, hgo⟩ := Nat.find_spec hex
        cases l with
        | nil => exact absurd hgo hq
        | cons x l =>
          refine ⟨x, fun h => absurd h hq, fun k _ hk hmin => ⟨l, ?_, hgo⟩⟩
          have h1 : Nat.find hex ≤ k + 1 := Nat.find_min' hex hk
          have h2 : ¬ Nat.find hex ≤ k := fun h => hmin _ h (Nat.find_spec hex)
          simp only [List.length_cons] at hl; omega
      · exact ⟨.C, fun h => absurd h hq, fun k _ hk _ => absurd ⟨_, hk⟩ hex⟩
  choose σ h1 h2 using hch
  refine ⟨σ, h1, ?_⟩
  have key : ∀ k q, P k q → ∃ s, (nxt N σ)^[s] q ∈ Z := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro q hk
      by_cases hq : q ∈ Z
      · exact ⟨0, hq⟩
      by_cases hmin : ∃ j < k, P j q
      · obtain ⟨j, hj, hp⟩ := hmin; exact ih j hj q hp
      · cases k with
        | zero =>
          obtain ⟨l, hl, hgo⟩ := hk
          rw [List.length_eq_zero_iff] at hl; subst hl; exact absurd hgo hq
        | succ k =>
          have := h2 q k hq hk (fun j hj hp => hmin ⟨j, by omega, hp⟩)
          obtain ⟨s, hs⟩ := ih k (by omega) _ this
          exact ⟨s + 1, hs⟩
  obtain ⟨l, hl⟩ := hre
  obtain ⟨s, hs⟩ := key l.length N.init ⟨l, rfl, hl⟩
  refine ⟨s, fun t ht => ?_⟩
  induction t, ht using Nat.le_induction with
  | base => exact hs
  | succ t _ ih => rw [pos_succ, nxt, h1 _ ih]; exact hcl _ ih

/-- A simple cycle that can be reached is followed by some policy. -/
theorem cyc_pol {N : Machine} {L : ℕ} (z : Cyc N L) (hL : 0 < L)
    (hinj : ∀ i j, i < j → j < L → z.p i ≠ z.p j) (hre : ∃ l, go N N.init l = z.p 0) :
    ∃ σ, payoff G (polM N σ) N = z.mean G := by
  classical
  have hza : ∀ i j, z.p i = z.p j → z.a i = z.a j := by
    intro i j h
    rw [← z.p_mod i, ← z.p_mod j] at h
    rw [← z.a_mod i, ← z.a_mod j]; congr 1
    have h1 := Nat.mod_lt i hL
    have h2 := Nat.mod_lt j hL
    by_contra hne
    rcases lt_or_gt_of_ne hne with h3 | h3
    · exact hinj _ _ h3 h2 h
    · exact hinj _ _ h3 h1 h.symm
  let τ : N.Q → Act := fun q => if h : ∃ i, z.p i = q then z.a h.choose else .C
  have hτ : ∀ i, τ (z.p i) = z.a i := by
    intro i
    have h : ∃ j, z.p j = z.p i := ⟨i, rfl⟩
    simp only [τ, dif_pos h]; exact hza _ _ h.choose_spec
  obtain ⟨σ, h1, s, h2⟩ := extend N {q | ∃ i, z.p i = q} τ
    (by rintro q ⟨i, rfl⟩; exact ⟨i + 1, by rw [z.step, hτ]⟩)
    (by obtain ⟨l, hl⟩ := hre; exact ⟨l, 0, hl.symm⟩)
  obtain ⟨i, hi⟩ := h2 s le_rfl
  have h3 : ∀ t, pos N σ (s + t) = z.p (i + t) := by
    intro t
    induction t with
    | zero => exact hi.symm
    | succ t ih => rw [← add_assoc, pos_succ, ih, nxt, h1 _ ⟨_, rfl⟩, hτ, ← z.step, ← add_assoc]
  have h4 : ∀ t, stage G (polM N σ) N (s + t) = z.r G (i + t) := by
    intro t; rw [polM_stage, h3, h1 _ ⟨_, rfl⟩, hτ]; rfl
  refine ⟨σ, ?_⟩
  rw [payoff_eq G _ _ s L hL]
  · simp only [h4]
    have := window_shift (z.r G) 0 L (fun t _ => z.hr G t) i
    simp only [zero_add] at this
    rw [this]; rfl
  · intro t ht
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [add_assoc, h4, h4, ← add_assoc, z.hr]

/-- A closed walk contains a simple cycle that is at least as good. -/
theorem Good.cyc {N : Machine} {V : Set N.Q} {v : ℝ} {L₀ : ℕ} (hg : Good G N V v L₀) :
    ∃ (L : ℕ) (z : Cyc N L), 0 < L ∧ (∀ i j, i < j → j < L → z.p i ≠ z.p j) ∧ (∀ t, z.p t ∈ V) ∧
      v ≤ z.mean G := by
  classical
  have hex : ∃ L, Good G N V v L := ⟨_, hg⟩
  obtain ⟨b, l, hl, hL, hc, hv, ht⟩ := Nat.find_spec hex
  set L := Nat.find hex with hLdef
  have hsimple := good_simple G N V _ L (fun L' h => Nat.find_min hex h) b l hl hc hv ht
  have hmod : ∀ t, t % L < L := fun t => Nat.mod_lt _ hL
  let z : Cyc N L :=
    { a := fun t => l[t % L]'(by rw [hl]; exact hmod t)
      p := fun t => go N b (l.take (t % L))
      ha := fun t => by simp
      hp := fun t => by simp
      step := fun t => by
        have hlt : t % L < l.length := by rw [hl]; exact hmod t
        have h1 : go N b (l.take (t % L + 1)) = N.trans (go N b (l.take (t % L))) (l[t % L]) := by
          rw [List.take_succ_eq_append_getElem hlt, go_append]; rfl
        rw [← h1]
        by_cases h : t % L + 1 < L
        · rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < L by omega), Nat.mod_eq_of_lt h]
        · have h2 : t % L + 1 = L := by have := hmod t; omega
          have h3 : (t + 1) % L = 0 := by
            rw [← Nat.mod_add_mod, h2, Nat.mod_self]
          rw [h3, h2, List.take_of_length_le hl.le, hc]; rfl }
  have hzp : ∀ i < L, z.p i = go N b (l.take i) := fun i hi => by
    change go N b (l.take (i % L)) = _; rw [Nat.mod_eq_of_lt hi]
  refine ⟨L, z, hL, ?_, ?_, ?_⟩
  · intro i j hij hj; rw [hzp i (by omega), hzp j hj]; exact hsimple i j hij hj
  · intro t; exact vis_mem N V b l hv _ (by rw [hl]; exact hmod t)
  · have hsum : ∀ k ≤ L, tot G N b (l.take k) = ∑ i ∈ range k, z.r G i := by
      intro k hk
      induction k with
      | zero => simp [tot]
      | succ k ih =>
        have hlt : k < l.length := by omega
        rw [List.take_succ_eq_append_getElem hlt, tot_append, ih (by omega), Finset.sum_range_succ]
        congr 1
        simp only [tot, add_zero, Cyc.r, hzp k (by omega)]
        congr 1
        change _ = l[k % L]'_
        simp only [Nat.mod_eq_of_lt (show k < L by omega)]
    have h1 := hsum L le_rfl
    rw [List.take_of_length_le hl.le] at h1
    unfold Cyc.mean
    rw [le_div_iff₀ (by positivity), ← h1]; exact ht

theorem visited_reach (M N : Machine) (s : ℕ) : ∃ l, go N N.init l = (run M N s).2 := by
  have := (play_walk ⟨0, 0, 0, 0⟩ M N 0 s).1
  rw [zero_add] at this
  exact ⟨_, this⟩

/-- Some policy does at least as well as the machine `M`. -/
theorem exists_pol (M N : Machine) : ∃ σ, payoff G M N ≤ payoff G (polM N σ) N := by
  obtain ⟨L, z, hL, hinj, hvis, hm⟩ := exists_cyc G M N
  obtain ⟨s, hs⟩ := hvis 0
  obtain ⟨l, hl⟩ := visited_reach M N s
  obtain ⟨σ, h⟩ := cyc_pol (G := G) z hL hinj ⟨l, hl.trans hs⟩
  exact ⟨σ, by rw [h]; exact hm⟩

/-! ### A potential -/

theorem vis_univ (N : Machine) (b : N.Q) (l : List Act) : vis N Set.univ b l := by
  induction l generalizing b with
  | nil => trivial
  | cons a l ih => exact ⟨trivial, ih _⟩

theorem closed_le {N : Machine} {v : ℝ} (hbest : ∀ M', payoff G M' N ≤ v)
    (hre : ∀ q, ∃ l, go N N.init l = q) (b : N.Q) (l : List Act) (hc : go N b l = b) :
    tot G N b l ≤ v * l.length := by
  by_contra hlt
  push Not at hlt
  have h0 : 0 < l.length := by
    rcases Nat.eq_zero_or_pos l.length with h | h
    · rw [List.length_eq_zero_iff] at h; subst h; simp [tot] at hlt
    · exact h
  have h0' : (0 : ℝ) < l.length := by exact_mod_cast h0
  have hg : Good G N Set.univ (tot G N b l / l.length) l.length :=
    ⟨b, l, rfl, h0, hc, vis_univ N b l, by rw [div_mul_cancel₀ _ h0'.ne']⟩
  obtain ⟨L, z, hL, hinj, -, hm⟩ := hg.cyc
  obtain ⟨σ, hσ⟩ := cyc_pol (G := G) z hL hinj (hre _)
  have h1 := hbest (polM N σ)
  rw [hσ] at h1
  have h2 : v < tot G N b l / l.length := by rw [lt_div_iff₀ h0']; exact hlt
  linarith

/-- If no machine earns more than `v` against `N`, some potential shows it. -/
theorem exists_pot {N : Machine} {v : ℝ} (hbest : ∀ M', payoff G M' N ≤ v)
    (hre : ∀ q, ∃ l, go N N.init l = q) :
    ∃ h : N.Q → ℝ, ∀ q x, G.pay x (N.out q) + h (N.trans q x) ≤ v + h q := by
  classical
  obtain ⟨B, hB0, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ x y, G.pay x y - v ≤ B := by
    refine ⟨|G.T - v| + |G.R - v| + |G.P - v| + |G.S - v|, by positivity, fun x y => ?_⟩
    have h1 := abs_nonneg (G.T - v); have h2 := abs_nonneg (G.R - v)
    have h3 := abs_nonneg (G.P - v); have h4 := abs_nonneg (G.S - v)
    have h5 := le_abs_self (G.T - v); have h6 := le_abs_self (G.R - v)
    have h7 := le_abs_self (G.P - v); have h8 := le_abs_self (G.S - v)
    cases x <;> cases y <;> simp only [Game.pay] <;> linarith
  have hstep : ∀ (l : List Act) (q : N.Q), tot G N q l - v * l.length ≤ l.length * B := by
    intro l
    induction l with
    | nil => intro q; simp [tot]
    | cons a l ih =>
      intro q
      have h1 := ih (N.trans q a)
      have h2 := hB a (N.out q)
      simp only [tot, List.length_cons]; push_cast; linarith
  have hbd : ∀ (k : ℕ) (l : List Act) (q : N.Q), l.length = k → tot G N q l - v * l.length ≤ N.size * B := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro l q hl
      by_cases hk : k ≤ N.size
      · refine (hstep l q).trans (mul_le_mul_of_nonneg_right ?_ hB0)
        rw [hl]; exact_mod_cast hk
      · -- a state is repeated: cut out the closed part
        obtain ⟨i, j, hij, h⟩ : ∃ i j : Fin (N.size + 1), i ≠ j ∧ go N q (l.take i) = go N q (l.take j) := by
          have := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (N.size + 1) => go N q (l.take i))
            (by rw [Fintype.card_fin]; exact Nat.lt_succ_self _)
          exact this
        wlog hlt : i < j generalizing i j
        · exact this j i hij.symm h.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)
        have hlt' : (i : ℕ) < j := hlt
        have hj : (j : ℕ) < k := by have := j.2; omega
        obtain ⟨m, hm⟩ : ∃ m, l.take j = l.take i ++ m :=
          ⟨(l.take j).drop i, by
            conv_lhs => rw [← List.take_append_drop i (l.take j)]
            rw [List.take_take, min_eq_left hlt'.le]⟩
        have hdec : l = l.take i ++ (m ++ l.drop j) := by
          rw [← List.append_assoc, ← hm, List.take_append_drop]
        have hmc : go N (go N q (l.take i)) m = go N q (l.take i) := by rw [← go_append, ← hm, ← h]
        have hl1 : (l.take i).length = i := by rw [List.length_take]; omega
        have hl3 : (l.drop j).length = k - j := by rw [List.length_drop, hl]
        have hml : m.length = j - i := by
          have := congrArg List.length hm
          rw [List.length_append, hl1, List.length_take] at this; omega
        have h1 := closed_le hbest hre _ m hmc
        have h2 := ih (k - (j - i)) (by omega) (l.take i ++ l.drop j) q
          (by rw [List.length_append, hl1, hl3]; omega)
        have h3 : tot G N q l = tot G N q (l.take i) + (tot G N (go N q (l.take i)) m
            + tot G N (go N q (l.take i)) (l.drop j)) := by
          conv_lhs => rw [hdec]
          rw [tot_append, tot_append, hmc]
        have h4 : (l.length : ℝ) = (l.take i ++ l.drop j).length + m.length := by
          rw [← Nat.cast_add]; congr 1; rw [List.length_append, hl1, hl3, hml]; omega
        rw [tot_append] at h2
        rw [h3, h4]; linarith
  let h : N.Q → ℝ := fun q => ⨆ l : List Act, (tot G N q l - v * l.length)
  have hbdd : ∀ q, BddAbove (Set.range fun l : List Act => tot G N q l - v * l.length) :=
    fun q => ⟨N.size * B, by rintro _ ⟨l, rfl⟩; exact hbd _ l q rfl⟩
  refine ⟨h, fun q x => ?_⟩
  have : h (N.trans q x) ≤ v + h q - G.pay x (N.out q) := by
    apply ciSup_le
    intro l
    have h1 := le_ciSup (hbdd q) (x :: l)
    simp only [tot, List.length_cons] at h1
    push_cast at h1
    change _ ≤ h q at h1
    linarith
  linarith

end MemoryCost
