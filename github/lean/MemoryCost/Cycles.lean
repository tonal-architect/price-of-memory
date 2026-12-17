import MemoryCost.Average

/-! # Cycles in the opponent's machine, and the machines that follow them -/

open Finset

namespace MemoryCost

/-- If `q` and `p` follow the rules of the two machines, they are the joint play. -/
theorem run_eq (M B : Machine) (q : ℕ → M.Q) (p : ℕ → B.Q) (hq0 : q 0 = M.init) (hp0 : p 0 = B.init)
    (hq : ∀ t, q (t + 1) = M.trans (q t) (B.out (p t)))
    (hp : ∀ t, p (t + 1) = B.trans (p t) (M.out (q t))) (t : ℕ) : run M B t = (q t, p t) := by
  induction t with
  | zero => simp [run, hq0, hp0]
  | succ t ih => simp only [run, ih, hq, hp]

/-- A periodic walk of length `n` through the opponent's states: in round `t` the player plays `a t`
while the opponent is in the state `p t`. -/
structure Cyc (B : Machine) (n : ℕ) where
  a : ℕ → Act
  p : ℕ → B.Q
  ha : ∀ t, a (t + n) = a t
  hp : ∀ t, p (t + n) = p t
  step : ∀ t, p (t + 1) = B.trans (p t) (a t)

namespace Cyc

variable {B : Machine} {n : ℕ}

/-- The payoff in round `t`. -/
def r (G : Game) (z : Cyc B n) (t : ℕ) : ℝ := G.pay (z.a t) (B.out (z.p t))

/-- The average payoff. -/
noncomputable def mean (G : Game) (z : Cyc B n) : ℝ := (∑ i ∈ range n, z.r G i) / n

theorem hr (G : Game) (z : Cyc B n) (t : ℕ) : z.r G (t + n) = z.r G t := by simp only [r, z.ha, z.hp]

theorem a_mod (z : Cyc B n) (t : ℕ) : z.a (t % n) = z.a t := (Function.Periodic.map_mod_nat z.ha t)
theorem p_mod (z : Cyc B n) (t : ℕ) : z.p (t % n) = z.p t := (Function.Periodic.map_mod_nat z.hp t)

/-- A machine with `n` states walks along a cycle of length `n`, whatever it sees. -/
theorem realize (G : Game) (z : Cyc B n) (hn : 0 < n) :
    ∃ M : Machine, M.size = n ∧ payoff G M (B.startAt (z.p 0)) = z.mean G := by
  let M : Machine :=
    { Q := Fin n, init := ⟨0, hn⟩, out := fun i => z.a i, trans := fun i _ => ⟨(i + 1) % n, Nat.mod_lt _ hn⟩ }
  have hrun : ∀ t, run M (B.startAt (z.p 0)) t = ((⟨t % n, Nat.mod_lt _ hn⟩ : Fin n), z.p t) := by
    apply run_eq M (B.startAt (z.p 0)) (fun t => (⟨t % n, Nat.mod_lt _ hn⟩ : Fin n)) z.p
    · simp [M]
    · rfl
    · intro t; apply Fin.ext; simp [M, Nat.add_mod]
    · intro t; rw [z.step]; change _ = B.trans (z.p t) (z.a (t % n)); rw [z.a_mod]
  have hst : ∀ t, stage G M (B.startAt (z.p 0)) t = z.r G t := by
    intro t; unfold stage; rw [hrun]; change G.pay (z.a (t % n)) (B.out (z.p t)) = _; rw [z.a_mod]; rfl
  refine ⟨M, by simp [Machine.size, M], ?_⟩
  rw [payoff_eq G _ _ 0 n hn (fun t _ => by rw [hst, hst, z.hr])]
  simp only [hst, zero_add]; rfl

/-- **Merging** (the argument of Abreu and Rubinstein's Theorem 1(c)). If the same action is played in
two places of the cycle and the opponent's actions there differ, one state can do the work of both. -/
theorem merge (G : Game) (z : Cyc B n) {i k : ℕ} (hi : i < n) (hk : k < n) (hik : i ≠ k)
    (hact : z.a i = z.a k) (hout : B.out (z.p i) ≠ B.out (z.p k)) :
    ∃ M : Machine, M.size = n - 1 ∧ payoff G M (B.startAt (z.p 0)) = z.mean G := by
  classical
  have hn : 0 < n := by omega
  let K : Fin n := ⟨k, hk⟩
  let I : {x : Fin n // x ≠ K} := ⟨⟨i, hi⟩, fun h => hik (by simpa [K] using h)⟩
  let κ : Fin n → {x : Fin n // x ≠ K} := fun x => if h : x = K then I else ⟨x, h⟩
  let nx : ℕ → Fin n := fun t => ⟨t % n, Nat.mod_lt _ hn⟩
  let M : Machine :=
    { Q := {x : Fin n // x ≠ K}, init := κ (nx 0), out := fun x => z.a x.1,
      trans := fun x o => if x = I ∧ o = B.out (z.p k) then κ (nx (k + 1)) else κ (nx (x.1 + 1)) }
  have hκout : ∀ t, z.a (κ (nx t)).1 = z.a t := by
    intro t
    by_cases h : nx t = K
    · have : t % n = k := congrArg Fin.val h
      simp only [κ, h, dite_true]; change z.a i = _; rw [hact, ← this, z.a_mod]
    · simp only [κ, h, dite_false]; change z.a (t % n) = _; rw [z.a_mod]
  have hnx : ∀ t, nx (t % n + 1) = nx (t + 1) := by intro t; apply Fin.ext; simp [nx, Nat.add_mod]
  have hrun : ∀ t, run M (B.startAt (z.p 0)) t = (κ (nx t), z.p t) := by
    apply run_eq M (B.startAt (z.p 0)) (fun t => κ (nx t)) z.p rfl rfl
    · intro t
      change κ (nx (t + 1)) = if κ (nx t) = I ∧ B.out (z.p t) = B.out (z.p k) then κ (nx (k + 1))
        else κ (nx ((κ (nx t)).1.1 + 1))
      by_cases h : nx t = K
      · have h1 : t % n = k := congrArg Fin.val h
        have h2 : z.p t = z.p k := by rw [← h1, z.p_mod]
        have h3 : κ (nx t) = I := by simp only [κ, h, dite_true]
        rw [ite_eq_left ⟨h3, by rw [h2]⟩, ← h1, hnx]
      · have h3 : κ (nx t) = ⟨nx t, h⟩ := by simp only [κ, h, dite_false]
        rw [ite_eq_right, h3, ← hnx]
        rintro ⟨h4, h5⟩
        rw [h3] at h4
        have h6 : t % n = i := congrArg (fun x => x.1.1) h4
        apply hout; rw [← h5, ← h6, z.p_mod]
    · intro t; rw [z.step]; change _ = B.trans (z.p t) (z.a (κ (nx t)).1); rw [hκout]
  have hst : ∀ t, stage G M (B.startAt (z.p 0)) t = z.r G t := by
    intro t; unfold stage; rw [hrun]; change G.pay (z.a (κ (nx t)).1) (B.out (z.p t)) = _; rw [hκout]; rfl
  refine ⟨M, ?_, ?_⟩
  · simp [Machine.size, M, Fintype.card_subtype_compl]
  · rw [payoff_eq G _ _ 0 n hn (fun t _ => by rw [hst, hst, z.hr])]
    simp only [hst, zero_add]; rfl

end Cyc

/-! ### Extracting a simple cycle from the play -/

variable (G : Game) (B : Machine)

/-- The state reached from `b` by playing the actions in the list. -/
def go : B.Q → List Act → B.Q
  | b, [] => b
  | b, a :: l => go (B.trans b a) l

/-- The total payoff on the way. -/
def tot : B.Q → List Act → ℝ
  | _, [] => 0
  | b, a :: l => G.pay a (B.out b) + tot (B.trans b a) l

/-- All states on the way (without the last) lie in `V`. -/
def vis (V : Set B.Q) : B.Q → List Act → Prop
  | _, [] => True
  | b, a :: l => b ∈ V ∧ vis V (B.trans b a) l

theorem go_append (b : B.Q) (l₁ l₂ : List Act) : go B b (l₁ ++ l₂) = go B (go B b l₁) l₂ := by
  induction l₁ generalizing b with
  | nil => rfl
  | cons a l ih => exact ih _

theorem tot_append (b : B.Q) (l₁ l₂ : List Act) :
    tot G B b (l₁ ++ l₂) = tot G B b l₁ + tot G B (go B b l₁) l₂ := by
  induction l₁ generalizing b with
  | nil => simp [tot, go]
  | cons a l ih => simp only [List.cons_append, tot, go, ih]; ring

theorem vis_append (V : Set B.Q) (b : B.Q) (l₁ l₂ : List Act) :
    vis B V b (l₁ ++ l₂) ↔ vis B V b l₁ ∧ vis B V (go B b l₁) l₂ := by
  induction l₁ generalizing b with
  | nil => simp [vis, go]
  | cons a l ih => simp only [List.cons_append, vis, go, ih, and_assoc]

/-- A closed walk in `V` with average at least `v`. -/
def Good (V : Set B.Q) (v : ℝ) (L : ℕ) : Prop :=
  ∃ b l, l.length = L ∧ 0 < L ∧ go B b l = b ∧ vis B V b l ∧ v * L ≤ tot G B b l

/-- A shortest closed walk with average at least `v` visits no state twice. -/
theorem good_simple (V : Set B.Q) (v : ℝ) (L : ℕ) (hmin : ∀ L' < L, ¬ Good G B V v L')
    (b : B.Q) (l : List Act) (hl : l.length = L) (hc : go B b l = b)
    (hv : vis B V b l) (ht : v * L ≤ tot G B b l) (i j : ℕ) (hij : i < j) (hj : j < L) :
    go B b (l.take i) ≠ go B b (l.take j) := by
  intro h
  obtain ⟨m, hm⟩ : ∃ m, l.take j = l.take i ++ m :=
    ⟨(l.take j).drop i, by
      conv_lhs => rw [← List.take_append_drop i (l.take j)]
      rw [List.take_take, min_eq_left hij.le]⟩
  set l₁ := l.take i with h1
  set l₃ := l.drop j with h3
  have hl1 : l₁.length = i := by rw [h1, List.length_take]; omega
  have hl3 : l₃.length = L - j := by rw [h3, List.length_drop, hl]
  have hmlen : m.length = j - i := by
    have := congrArg List.length hm
    rw [List.length_append, hl1, List.length_take] at this; omega
  have hdec : l = l₁ ++ (m ++ l₃) := by
    rw [← List.append_assoc, ← hm, h3, List.take_append_drop]
  have hmc : go B (go B b l₁) m = go B b l₁ := by rw [← go_append, ← hm, ← h]
  rw [hdec] at hc hv ht
  rw [go_append, go_append, hmc] at hc
  rw [vis_append, vis_append, hmc] at hv
  rw [tot_append, tot_append, hmc] at ht
  have hA : ¬ v * ((j - i : ℕ) : ℝ) ≤ tot G B (go B b l₁) m := fun hh =>
    hmin (j - i) (by omega) ⟨_, m, hmlen, by omega, hmc, hv.2.1, hh⟩
  have hB : ¬ v * ((L - (j - i) : ℕ) : ℝ) ≤ tot G B b (l₁ ++ l₃) := fun hh =>
    hmin (L - (j - i)) (by omega) ⟨b, l₁ ++ l₃, by rw [List.length_append, hl1, hl3]; omega, by omega,
      by rw [go_append]; exact hc, by rw [vis_append]; exact ⟨hv.1, hv.2.2⟩, hh⟩
  rw [tot_append] at hB
  push_cast [Nat.cast_sub (show j - i ≤ L by omega), Nat.cast_sub hij.le] at hA hB
  nlinarith

theorem vis_mem (V : Set B.Q) (b : B.Q) (l : List Act) (hv : vis B V b l) (i : ℕ) (hi : i < l.length) :
    go B b (l.take i) ∈ V := by
  have h : l = l.take i ++ (l[i] :: l.drop (i + 1)) := by simp
  rw [h, vis_append] at hv
  exact hv.2.1

/-- The actions of `M` in `k` consecutive rounds, as a walk in `N`. -/
theorem play_walk (M N : Machine) (s k : ℕ) :
    let l := (List.range k).map (fun i => M.out (run M N (s + i)).1)
    go N (run M N s).2 l = (run M N (s + k)).2 ∧
    tot G N (run M N s).2 l = ∑ i ∈ range k, stage G M N (s + i) ∧
    vis N {x | ∃ t, (run M N t).2 = x} (run M N s).2 l := by
  induction k with
  | zero => simp [go, tot, vis]
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, go_append, h1]; rfl
    · simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, tot_append, h1, h2,
        Finset.sum_range_succ, tot, add_zero]; rfl
    · simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, vis_append, h1, vis,
        and_true]
      exact ⟨h3, ⟨_, rfl⟩⟩

/-- Some cycle without repeated states, through states visited in the play, has at least the
average payoff of the play. -/
theorem exists_cyc (M N : Machine) : ∃ (L : ℕ) (z : Cyc N L), 0 < L ∧
    (∀ i j, i < j → j < L → z.p i ≠ z.p j) ∧ (∀ t, ∃ s, (run M N s).2 = z.p t) ∧
    payoff G M N ≤ z.mean G := by
  classical
  obtain ⟨a, L₀, hL₀, hr, hp⟩ := payoff_spec G M N
  set V : Set N.Q := {x | ∃ t, (run M N t).2 = x} with hV
  have hex : ∃ L, Good G N V (payoff G M N) L := by
    obtain ⟨h1, h2, h3⟩ := play_walk G M N a L₀
    refine ⟨L₀, _, _, by simp, hL₀, by rw [h1, hr a le_rfl], h3, ?_⟩
    rw [h2, hp, div_mul_cancel₀]; positivity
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

end MemoryCost
