import MemoryCost.Cycles

/-! # The upper limit: no semi-perfect equilibrium above the threshold -/

open Finset

namespace MemoryCost

/-! ### Costs -/

theorem Convex'.step {c : ℕ → ℝ} (hc : Convex' c) (k : ℕ) (hk : 1 ≤ k) : c 2 - c 1 ≤ c (k + 1) - c k := by
  induction k, hk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact ih.trans (hc.conv k hk)

theorem Convex'.gap {c : ℕ → ℝ} (hc : Convex' c) (k m : ℕ) (hk : 1 ≤ k) :
    (m : ℝ) * (c 2 - c 1) ≤ c (k + m) - c k := by
  induction m with
  | zero => simp
  | succ m ih => have := hc.step (k + m) (by omega); push_cast; rw [← add_assoc]; linarith

theorem Convex'.lt {c : ℕ → ℝ} (hc : Convex' c) {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n) : c k < c n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hkn
  have h1 := hc.gap k (m + 1) hk
  have h2 := hc.first
  have h3 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) * (c 2 - c 1) := mul_pos (by positivity) (by linarith)
  rw [← add_assoc] at h1; linarith

/-! ### One-state machines -/

/-- The machine with one state that always plays `x`. -/
def constM (x : Act) : Machine := { Q := Unit, init := (), out := fun _ => x, trans := fun _ _ => () }

theorem constM_size (x : Act) : (constM x).size = 1 := Fintype.card_unit

theorem size_pos (M : Machine) : 0 < M.size := Fintype.card_pos_iff.2 ⟨M.init⟩

theorem constM_D_ge {G : Game} (hG : G.Valid) (N : Machine) : G.P ≤ payoff G (constM .D) N := by
  apply payoff_ge; intro t
  change G.P ≤ G.pay .D _
  have := hG.hTR; have := hG.hRP
  cases N.out (run (constM .D) N t).2 <;> simp only [Game.pay] <;> linarith

/-! ### One player's view -/

/-- `M` is a best reply to `N` from every round of the play on. -/
def Opt (G : Game) (c : ℕ → ℝ) (M N : Machine) : Prop :=
  ∀ t M', payoff G M' (N.startAt (run M N t).2) - c M'.size ≤ payoff G M N - c M.size

theorem IsSPE.opt {G : Game} {c₁ c₂ : ℕ → ℝ} {M N : Machine} (h : IsSPE G c₁ c₂ M N) :
    Opt G c₁ M N ∧ Opt G c₂ N M := by
  constructor
  · intro t M'
    have := (h t).1 M'
    rw [payoff_startAt] at this; exact this
  · intro t N'
    have h1 := (h t).2 N'
    have h2 := payoff_startAt G N M t
    rw [run_swap M N t] at h2 ⊢
    simp only [Prod.fst_swap, Prod.snd_swap] at h2 ⊢
    rw [h2] at h1; exact h1

variable {G : Game} {c : ℕ → ℝ} {M N : Machine}

theorem card_bound {L : ℕ} (z : Cyc N L) (hinj : ∀ i j, i < j → j < L → z.p i ≠ z.p j) : L ≤ N.size := by
  have : Function.Injective (fun i : Fin L => z.p i) := by
    intro i j h
    by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h1
    · exact hinj i j h1 j.2 h
    · exact hinj j i h1 i.2 h.symm
  simpa [Machine.size] using Fintype.card_le_of_injective _ this

theorem Opt.cycle (hc : Convex' c) (h : Opt G c M N) : ∃ (L : ℕ) (z : Cyc N L),
    M.size ≤ L ∧ L ≤ N.size ∧ (∀ i j, i < j → j < L → z.p i ≠ z.p j) ∧
    (∀ t, ∃ s, (run M N s).2 = z.p t) ∧ payoff G M N ≤ z.mean G ∧
    z.mean G - c L ≤ payoff G M N - c M.size := by
  obtain ⟨L, z, hL, hinj, hvis, hm⟩ := exists_cyc G M N
  obtain ⟨M', hs, hp⟩ := z.realize G hL
  obtain ⟨s, hs0⟩ := hvis 0
  have h1 := h s M'
  rw [hs0, hp, hs] at h1
  refine ⟨L, z, ?_, card_bound z hinj, hinj, hvis, hm, h1⟩
  by_contra hlt
  have := hc.lt (show 1 ≤ L from hL) (not_le.1 hlt)
  linarith

/-- The opponent's states form one cycle of length `n` with average `v`, and no machine does better
against it, from any state. -/
structure Ham (G : Game) (c : ℕ → ℝ) (N : Machine) (n : ℕ) (v : ℝ) where
  z : Cyc N n
  hn : 0 < n
  inj : ∀ i j, i < j → j < n → z.p i ≠ z.p j
  surj : ∀ x, ∃ i, i < n ∧ z.p i = x
  mean : z.mean G = v
  opt : ∀ (x : N.Q) (M' : Machine), payoff G M' (N.startAt x) - c M'.size ≤ v - c n

theorem Opt.ham (hc : Convex' c) (h : Opt G c M N) (hs : M.size = N.size) :
    Nonempty (Ham G c N N.size (payoff G M N)) := by
  obtain ⟨L, z, h1, h2, hinj, hvis, hm, hm2⟩ := h.cycle hc
  obtain rfl : L = N.size := by omega
  have hbij : Function.Bijective (fun i : Fin N.size => z.p i) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, Fintype.card_fin _⟩
    intro i j h
    by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h1
    · exact hinj i j h1 j.2 h
    · exact hinj j i h1 i.2 h.symm
  have hsurj : ∀ x, ∃ i, i < N.size ∧ z.p i = x := fun x => by
    obtain ⟨i, hi⟩ := hbij.2 x; exact ⟨i, i.2, hi⟩
  refine ⟨⟨z, size_pos N, hinj, hsurj, ?_, ?_⟩⟩
  · rw [hs] at hm2; linarith
  · intro x M'
    obtain ⟨i, _, rfl⟩ := hsurj x
    obtain ⟨s, hs'⟩ := hvis i
    have := h s M'
    rw [hs', hs] at this; exact this

namespace Ham

variable {n : ℕ} {v : ℝ} (H : Ham G c N n v)
include H

/-- How far the player is behind the average after `t` rounds. -/
noncomputable def h (t : ℕ) : ℝ := t * v - ∑ i ∈ range t, H.z.r G i

theorem h_succ (t : ℕ) : H.h (t + 1) = H.h t + v - H.z.r G t := by
  simp only [h, Finset.sum_range_succ]; push_cast; ring

theorem h_per (t : ℕ) : H.h (t + n) = H.h t := by
  have h1 := window_shift (H.z.r G) 0 n (fun t _ => H.z.hr G t) t
  simp only [zero_add] at h1
  have h2 : ∑ i ∈ range n, H.z.r G i = n * v := by
    have hm := H.mean
    have : (n : ℝ) ≠ 0 := by have := H.hn; positivity
    rw [Cyc.mean, div_eq_iff this] at hm; linarith
  simp only [h, Finset.sum_range_add, h1, h2]; push_cast; ring

theorem h_mod (t : ℕ) : H.h (t % n) = H.h t := Function.Periodic.map_mod_nat H.h_per t

theorem h_of_p {s t : ℕ} (hp : H.z.p s = H.z.p t) : H.h s = H.h t := by
  rw [← H.z.p_mod s, ← H.z.p_mod t] at hp
  rw [← H.h_mod s, ← H.h_mod t]
  congr 1
  have h1 := Nat.mod_lt s H.hn
  have h2 := Nat.mod_lt t H.hn
  by_contra hne
  rcases lt_or_gt_of_ne hne with h3 | h3
  · exact H.inj _ _ h3 h2 hp
  · exact H.inj _ _ h3 h1 hp.symm

theorem sum_r (m d : ℕ) : ∑ i ∈ range d, H.z.r G (m + i) = d * v + H.h m - H.h (m + d) := by
  induction d with
  | zero => simp
  | succ d ih => rw [Finset.sum_range_succ, ih, ← add_assoc, H.h_succ]; push_cast; ring

/-- **The deviation bound.** Playing any action `x` in the `j`-th state of the cycle sends the
opponent to some state `p m` of the cycle and closes a walk of length `L`. -/
theorem edge (j : ℕ) (x : Act) : ∃ L m, 1 ≤ L ∧ L ≤ n ∧ H.z.p m = N.trans (H.z.p j) x ∧
    (L = n → m = j + 1) ∧ (L = 1 → H.h m = H.h j) ∧
    G.pay x (N.out (H.z.p j)) - v ≤ H.h j - H.h m - L * (c n - c L) := by
  classical
  have hn := H.hn
  obtain ⟨i, hi, hpi⟩ := H.surj (N.trans (H.z.p j) x)
  set d := (j + n - i) % n with hd
  have hdn : d < n := Nat.mod_lt _ hn
  have hdm : n * ((j + n - i) / n) + d = j + n - i := Nat.div_add_mod _ _
  have hdle : d ≤ j + n - i := Nat.mod_le _ _
  set m := j + n - d with hm
  have hmd : m + d = j + n := by omega
  have hmi : m = i + n * ((j + n - i) / n) := by omega
  have hpm : H.z.p m = N.trans (H.z.p j) x := by
    rw [← hpi, ← H.z.p_mod m, hmi, Nat.add_mul_mod_self_left, H.z.p_mod]
  have hL : 0 < d + 1 := Nat.succ_pos d
  have hmodlt : ∀ t, t % (d + 1) < d + 1 := fun t => Nat.mod_lt _ hL
  let w : Cyc N (d + 1) :=
    { a := fun t => if t % (d + 1) = d then x else H.z.a (m + t % (d + 1))
      p := fun t => H.z.p (m + t % (d + 1))
      ha := fun t => by simp
      hp := fun t => by simp
      step := fun t => by
        by_cases h : t % (d + 1) = d
        · have h3 : (t + 1) % (d + 1) = 0 := by rw [← Nat.mod_add_mod, h, Nat.mod_self]
          rw [ite_eq_left h, h3, h, add_zero, hpm, hmd, H.z.hp]
        · have h3 : (t + 1) % (d + 1) = t % (d + 1) + 1 := by
            rw [← Nat.mod_add_mod]; exact Nat.mod_eq_of_lt (by have := hmodlt t; omega)
          rw [ite_eq_right h, h3, ← add_assoc, H.z.step] }
  have hwsum : ∑ i ∈ range (d + 1), w.r G i
      = d * v + H.h m - H.h j + G.pay x (N.out (H.z.p j)) := by
    rw [Finset.sum_range_succ]
    have h1 : ∑ i ∈ range d, w.r G i = ∑ i ∈ range d, H.z.r G (m + i) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hi := Finset.mem_range.1 hi
      have h2 : i % (d + 1) = i := Nat.mod_eq_of_lt (by omega)
      change G.pay (if i % (d + 1) = d then x else H.z.a (m + i % (d + 1)))
        (N.out (H.z.p (m + i % (d + 1)))) = _
      rw [h2, ite_eq_right (by omega)]; rfl
    have h3 : w.r G d = G.pay x (N.out (H.z.p j)) := by
      have h2 : d % (d + 1) = d := Nat.mod_eq_of_lt (by omega)
      change G.pay (if d % (d + 1) = d then x else H.z.a (m + d % (d + 1)))
        (N.out (H.z.p (m + d % (d + 1)))) = _
      rw [h2, ite_eq_left rfl, hmd, H.z.hp]
    rw [h1, h3, H.sum_r, hmd, H.h_per]
  obtain ⟨M', hs, hp⟩ := w.realize G hL
  have h4 := H.opt (w.p 0) M'
  rw [hp, hs, Cyc.mean, hwsum] at h4
  refine ⟨d + 1, m, by omega, by omega, hpm, by omega, ?_, ?_⟩
  · intro h; have h0 : d = 0 := by omega
    rw [hm, h0, Nat.sub_zero, H.h_per]
  · have hLpos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
    have h5 : (d * v + H.h m - H.h j + G.pay x (N.out (H.z.p j))) / ((d + 1 : ℕ) : ℝ)
        ≤ v - (c n - c (d + 1)) := by linarith
    rw [div_le_iff₀ hLpos] at h5
    push_cast at h5 ⊢; linarith

/-- A place where the player's lead is largest. -/
theorem exists_min : ∃ j, ∀ t, H.h (j + 1) ≤ H.h t := by
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image (range n) H.h ⟨0, Finset.mem_range.2 H.hn⟩
  refine ⟨i + (n - 1), fun t => ?_⟩
  have hn := H.hn
  rw [show i + (n - 1) + 1 = i + n by omega, H.h_per, ← H.h_mod t]
  exact hi _ (Finset.mem_range.2 (Nat.mod_lt _ H.hn))

theorem floor (hG : G.Valid) : G.P - c 1 ≤ v - c n := by
  have h1 := H.opt N.init (constM .D)
  rw [constM_size] at h1
  have := constM_D_ge hG (N.startAt N.init); linarith

theorem gt_P (hG : G.Valid) (hc : Convex' c) (h2 : 2 ≤ n) : G.P < v := by
  have := H.floor hG; have := hc.lt le_rfl (show 1 < n by omega); linarith

omit H in
theorem cost_nonneg (hc : Convex' c) {L : ℕ} (h1 : 1 ≤ L) (h2 : L ≤ n) : 0 ≤ (L : ℝ) * (c n - c L) := by
  apply mul_nonneg (Nat.cast_nonneg _)
  rcases h2.eq_or_lt with h | h
  · rw [h]; simp
  · have := hc.lt h1 h; linarith

theorem no_merge (hc : Convex' c) (h2 : 2 ≤ n) (s t : ℕ) (ha : H.z.a s = H.z.a t) :
    N.out (H.z.p s) = N.out (H.z.p t) := by
  by_contra ho
  rw [← H.z.a_mod s, ← H.z.a_mod t] at ha
  rw [← H.z.p_mod s, ← H.z.p_mod t] at ho
  have hne : s % n ≠ t % n := fun h => ho (by rw [h])
  obtain ⟨M', hs, hp⟩ := H.z.merge G (Nat.mod_lt _ H.hn) (Nat.mod_lt _ H.hn) hne ha ho
  have h1 := H.opt (H.z.p 0) M'
  rw [hp, hs, H.mean] at h1
  have := hc.lt (show 1 ≤ n - 1 by omega) (show n - 1 < n by omega); linarith

/-- At the largest lead the player has just exploited the opponent. -/
theorem at_min (hG : G.Valid) (hc : Convex' c) (h2 : 2 ≤ n) (j : ℕ) (hj : ∀ t, H.h (j + 1) ≤ H.h t) :
    H.z.a j = .D ∧ N.out (H.z.p j) = .C := by
  have hv := H.gt_P hG hc h2
  have h1 := H.h_succ j
  have h3 := hj j
  have hr : H.z.r G j = G.pay (H.z.a j) (N.out (H.z.p j)) := rfl
  have := hG.hTR; have := hG.hRP; have := hG.hPS
  obtain ⟨L, m, hL1, hL2, -, -, -, he⟩ := H.edge j .D
  have h4 := hj m
  have h5 := cost_nonneg hc hL1 hL2
  rcases ha : H.z.a j with _ | _ <;> rcases ho : N.out (H.z.p j) with _ | _ <;>
    rw [ha, ho] at hr <;> rw [ho] at he <;> simp only [Game.pay] at hr he
  · exfalso; linarith
  · exfalso; linarith
  · exact ⟨rfl, rfl⟩
  · exfalso; linarith

/-- **The play lies on the opposite diagonal.** -/
theorem opposite (hG : G.Valid) (hc : Convex' c) (h2 : 2 ≤ n) (t : ℕ) : H.z.a t ≠ N.out (H.z.p t) := by
  intro h
  obtain ⟨j, hj⟩ := H.exists_min
  obtain ⟨ja, jo⟩ := H.at_min hG hc h2 j hj
  have := hG.hTR; have := hG.hRP; have := hG.hPS
  rcases ha : H.z.a t with _ | _
  · -- then the opponent always cooperates, and always defecting is better
    have hall : ∀ x, N.out x = .C := by
      intro x
      obtain ⟨i, _, rfl⟩ := H.surj x
      rcases hi : H.z.a i with _ | _
      · rw [H.no_merge hc h2 i t (by rw [hi, ha]), ← h, ha]
      · rw [H.no_merge hc h2 i j (by rw [hi, ja]), jo]
    have hT : G.T ≤ payoff G (constM .D) (N.startAt N.init) := by
      apply payoff_ge; intro t
      exact (congrArg (G.pay .D) (hall _)).ge
    have h1 := H.opt N.init (constM .D)
    rw [constM_size] at h1
    have h3 := hc.lt le_rfl (show 1 < n by omega)
    have hvT : v ≤ G.T := by
      rw [← H.mean, Cyc.mean, div_le_iff₀ (by have := H.hn; positivity)]
      have := Finset.sum_le_card_nsmul (range n) (H.z.r G) G.T (fun i _ => by
        unfold Cyc.r; rw [hall]; cases H.z.a i <;> simp only [Game.pay] <;> linarith)
      simp only [card_range, nsmul_eq_mul] at this; linarith
    linarith
  · have := H.no_merge hc h2 t j (by rw [ha, ja])
    rw [← h, ha, jo] at this; exact absurd this (by decide)

/-- **The bound by `T - R`.** -/
theorem bound (hG : G.Valid) (hc : Convex' c) (h2 : 2 ≤ n) (hvT : v < G.T) :
    ((n : ℝ) - 1) * (c 2 - c 1) ≤ G.T - G.R ∧ (n = 2 → 2 * (c 2 - c 1) ≤ G.T - G.R) := by
  classical
  obtain ⟨j, hj⟩ := H.exists_min
  obtain ⟨ja, jo⟩ := H.at_min hG hc h2 j hj
  have hδ := hc.first
  have hrj : H.z.r G j = G.T := by unfold Cyc.r; rw [ja, jo]; rfl
  have h1 := H.h_succ j
  rw [hrj] at h1
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast h2
  -- the next round: the opponent strikes back
  have hja1 : H.z.a (j + 1) = .C ∧ N.out (H.z.p (j + 1)) = .D := by
    have h3 := H.h_succ (j + 1)
    have h4 := hj (j + 1 + 1)
    have h5 := H.opposite hG hc h2 (j + 1)
    have hr : H.z.r G (j + 1) = G.pay (H.z.a (j + 1)) (N.out (H.z.p (j + 1))) := rfl
    rcases ha : H.z.a (j + 1) with _ | _ <;> rcases ho : N.out (H.z.p (j + 1)) with _ | _ <;>
      rw [ha, ho] at hr h5
    · exact absurd rfl h5
    · exact ⟨rfl, rfl⟩
    · simp only [Game.pay] at hr; linarith
    · exact absurd rfl h5
  obtain ⟨L, m, hL1, hL2, hpm, hLn, hL1', he⟩ := H.edge j .C
  rw [jo] at he; simp only [Game.pay] at he
  have hm := hj m
  rcases hL2.eq_or_lt with hLe | hLt
  · -- the opponent does not react: merge two states
    have hmj := hLn hLe
    rw [hmj] at hpm
    let w : Cyc N n :=
      { a := fun t => if t % n = 0 then .C else H.z.a (j + t)
        p := fun t => H.z.p (j + t)
        ha := fun t => by simp only [Nat.add_mod_right, ← add_assoc, H.z.ha]
        hp := fun t => by simp only [← add_assoc, H.z.hp]
        step := fun t => by
          by_cases h : t % n = 0
          · have h3 : H.z.p (j + t) = H.z.p j := by
              rw [← H.z.p_mod, Nat.add_mod, h, add_zero, Nat.mod_mod, H.z.p_mod]
            have h4 : H.z.p (j + (t + 1)) = H.z.p (j + 1) := by
              rw [← add_assoc, H.z.step, h3, H.z.step]
              congr 1
              rw [← H.z.a_mod, Nat.add_mod, h, add_zero, Nat.mod_mod, H.z.a_mod]
            rw [ite_eq_left h, h3, h4, hpm]
          · rw [ite_eq_right h, ← add_assoc, H.z.step] }
    have hw1 : (1 : ℕ) % n = 1 := Nat.mod_eq_of_lt (by omega)
    have hwa : w.a 0 = w.a 1 := by
      change (if 0 % n = 0 then Act.C else H.z.a (j + 0)) = (if 1 % n = 0 then Act.C else H.z.a (j + 1))
      rw [hw1, hja1.1]; simp
    have hwo : N.out (w.p 0) ≠ N.out (w.p 1) := by
      change N.out (H.z.p (j + 0)) ≠ N.out (H.z.p (j + 1))
      rw [add_zero, jo, hja1.2]; decide
    obtain ⟨M', hs, hp⟩ := w.merge G (show 0 < n by omega) (show 1 < n by omega) (by omega) hwa hwo
    have h3 := H.opt (w.p 0) M'
    have hsum : ∑ i ∈ range n, w.r G i = n * v - (G.T - G.R) := by
      have h4 : ∀ i ∈ range n, w.r G i = H.z.r G (j + i) - (if i = 0 then G.T - G.R else 0) := by
        intro i hi
        have hi := Nat.mod_eq_of_lt (Finset.mem_range.1 hi)
        change G.pay (if i % n = 0 then .C else H.z.a (j + i)) (N.out (H.z.p (j + i))) = _
        rw [hi]
        by_cases h0 : i = 0
        · subst h0; rw [ite_eq_left rfl, ite_eq_left rfl, add_zero, hrj, jo]; simp only [Game.pay]; ring
        · rw [ite_eq_right h0, ite_eq_right h0, sub_zero]; rfl
      rw [Finset.sum_congr rfl h4, Finset.sum_sub_distrib, H.sum_r, H.h_per,
        Finset.sum_ite_eq' (range n) 0 (fun _ => G.T - G.R), ite_eq_left (Finset.mem_range.2 (by omega))]
      ring
    rw [hp, hs, Cyc.mean, hsum] at h3
    have hnp : (0 : ℝ) < n := by linarith
    have h5 := hc.step (n - 1) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at h5
    have h6 : (n * v - (G.T - G.R)) / n ≤ v - (c 2 - c 1) := by linarith
    rw [div_le_iff₀ hnp] at h6
    have h7 : (n : ℝ) * (c 2 - c 1) ≤ G.T - G.R := by linarith
    refine ⟨by linarith, fun h => ?_⟩
    rw [h] at h7; exact_mod_cast h7
  · -- the opponent jumps to another point of the cycle
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hLt
    have h3 := hc.gap L (k + 1) hL1
    rw [← add_assoc, ← hk] at h3
    have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL1
    have hkr : (n : ℝ) = L + k + 1 := by exact_mod_cast hk
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h4 : (L : ℝ) * (((k + 1 : ℕ) : ℝ) * (c 2 - c 1)) ≤ L * (c n - c L) :=
      mul_le_mul_of_nonneg_left h3 (by linarith)
    have h5 : (L : ℝ) * (c n - c L) ≤ G.T - G.R := by linarith
    push_cast at h4
    refine ⟨?_, fun h => ?_⟩
    · have h6 : ((n : ℝ) - 1) ≤ L * (k + 1) := by rw [hkr]; nlinarith
      have h7 := mul_le_mul_of_nonneg_right h6 (show 0 ≤ c 2 - c 1 by linarith)
      linarith
    · -- `n = 2`, `L = 1`: cooperating forever would earn `R`
      exfalso
      have hL : L = 1 := by omega
      have h6 := hL1' hL
      have h7 := H.h_succ (j + 1)
      have h8 : H.h (j + 1 + 1) = H.h j := by
        rw [← H.h_per j]; congr 1; omega
      have h9 : H.z.r G (j + 1) = G.S := by unfold Cyc.r; rw [hja1.1, hja1.2]; rfl
      have h10 := cost_nonneg hc hL1 hL2
      have h11 := hc.lt hL1 hLt
      have := hG.hTS
      have h12 : c n = c 2 := by rw [h]
      have h13 : c L = c 1 := by rw [hL]
      have h14 : (L : ℝ) = 1 := by rw [hL]; norm_num
      rw [h12, h13, h14] at he
      linarith

end Ham

/-! ### The actual play follows the cycle -/

theorem pay_inj (hG : G.Valid) {x y o : Act} (h : G.pay x o = G.pay y o) : x = y := by
  have := hG.hTR; have := hG.hRP; have := hG.hPS
  cases x <;> cases y <;> cases o <;> simp only [Game.pay] at h <;> first | rfl | (exfalso; linarith)

theorem Ham.payoff_sum {n : ℕ} (hG : G.Valid) (hc : Convex' c) (H : Ham G c N n (payoff G M N))
    (h2 : 2 ≤ n) : payoff G M N + payoff G N M = G.T + G.S := by
  classical
  set v := payoff G M N with hv
  choose idx hidx hpidx using H.surj
  set φ : ℕ → ℝ := fun t => H.h (idx (run M N t).2) with hφ
  have key : ∀ t, stage G M N t ≤ v + φ t - φ (t + 1) ∧
      (M.out (run M N t).1 ≠ H.z.a (idx (run M N t).2) → stage G M N t < v + φ t - φ (t + 1)) := by
    intro t
    set x := (run M N t).2 with hx
    set u := M.out (run M N t).1 with hu
    have hst : stage G M N t = G.pay u (N.out (H.z.p (idx x))) := by rw [hpidx]; rfl
    have hnext : (run M N (t + 1)).2 = N.trans (H.z.p (idx x)) u := by rw [hpidx]; rfl
    by_cases ha : u = H.z.a (idx x)
    · have h1 : φ (t + 1) = H.h (idx x + 1) := by
        apply H.h_of_p; rw [hpidx, hnext, H.z.step, ha]
      have h3 := H.h_succ (idx x)
      have h4 : H.z.r G (idx x) = stage G M N t := by rw [hst, ha]; rfl
      refine ⟨?_, fun h => absurd ha h⟩
      change _ ≤ v + H.h (idx x) - _
      rw [h1]; linarith
    · obtain ⟨L, m, hL1, hL2, hpm, hLn, -, he⟩ := H.edge (idx x) u
      have h1 : φ (t + 1) = H.h m := by apply H.h_of_p; rw [hpidx, hnext, hpm]
      have hlt : stage G M N t < v + φ t - φ (t + 1) := by
        change _ < v + H.h (idx x) - _
        rw [h1, hst]
        rcases hL2.eq_or_lt with h | h
        · rw [hLn h] at he ⊢
          have h3 := H.h_succ (idx x)
          have h4 : H.z.r G (idx x) ≠ G.pay u (N.out (H.z.p (idx x))) :=
            fun h => ha (pay_inj hG h).symm
          have h5 : L * (c n - c L) = 0 := by rw [h]; ring
          rw [h5] at he
          rcases lt_or_gt_of_ne h4 with h6 | h6 <;> linarith
        · have h3 := hc.lt hL1 h
          have h4 : (0 : ℝ) < L * (c n - c L) := mul_pos (by exact_mod_cast hL1) (by linarith)
          linarith
      exact ⟨hlt.le, fun _ => hlt⟩
  obtain ⟨a, L, hL, hr, hp⟩ := payoff_spec G M N
  have hLp : (0 : ℝ) < L := by positivity
  have htel : ∀ k, ∑ i ∈ range k, (v + φ (a + i) - φ (a + i + 1)) = k * v + φ a - φ (a + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; rw [← add_assoc]; ring
  have hφL : φ (a + L) = φ a := by simp only [hφ, hr a le_rfl]
  have hsum : ∑ i ∈ range L, stage G M N (a + i) = L * v := by
    rw [hv, hp]; field_simp
  have hact : ∀ i ∈ range L, M.out (run M N (a + i)).1 = H.z.a (idx (run M N (a + i)).2) := by
    intro i hi
    by_contra hne
    have := Finset.sum_lt_sum (fun i _ => (key (a + i)).1) ⟨i, hi, (key (a + i)).2 hne⟩
    rw [htel, hsum, hφL] at this; linarith
  have hopp : ∀ i ∈ range L, stage G M N (a + i) + stage G N M (a + i) = G.T + G.S := by
    intro i hi
    have h1 := H.opposite hG hc h2 (idx (run M N (a + i)).2)
    rw [hpidx, ← hact i hi] at h1
    simp only [stage, run_swap M N (a + i), Prod.fst_swap, Prod.snd_swap]
    rcases h3 : M.out (run M N (a + i)).1 with _ | _ <;> rcases h4 : N.out (run M N (a + i)).2 with _ | _ <;>
      rw [h3, h4] at h1 <;> first | exact absurd rfl h1 | (simp only [Game.pay] <;> ring)
  have hp2 : payoff G N M = (∑ i ∈ range L, stage G N M (a + i)) / L := by
    apply payoff_eq G N M a L hL
    intro t ht; simp only [stage, run_swap M N, hr t ht]
  rw [hv, hp, hp2, ← add_div, ← Finset.sum_add_distrib, Finset.sum_congr rfl hopp]
  simp only [sum_const, card_range, nsmul_eq_mul]; field_simp

/-! ### Machines with one state -/

theorem one_state (hG : G.Valid) (h : Opt G c M N) (hM : M.size = 1) (hN : N.size = 1) :
    M.out M.init = .D := by
  have hsub : ∀ K : Machine, K.size = 1 → ∀ q : K.Q, q = K.init := fun K hK q => by
    have := Fintype.card_le_one_iff_subsingleton.1 (le_of_eq hK); exact Subsingleton.elim _ _
  have hout : ∀ (x : Act) (K : Machine), K.size = 1 → K.out K.init = x → ∀ n : N.Q,
      payoff G K (N.startAt n) = G.pay x (N.out N.init) := by
    intro x K hK hx n
    have hst : ∀ t, stage G K (N.startAt n) t = G.pay x (N.out N.init) := by
      intro t; unfold stage; rw [hsub K hK (run K (N.startAt n) t).1, hx]
      congr 1; change N.out _ = _; congr 1; exact hsub N hN _
    exact le_antisymm (payoff_le G _ _ _ (fun _ => 0) (fun t => by rw [hst]; simp))
      (payoff_ge G _ _ _ (fun t => by rw [hst]))
  by_contra hne
  have hC : M.out M.init = .C := by cases h1 : M.out M.init with | C => rfl | D => exact absurd h1 hne
  have h1 := h 0 (constM .D)
  rw [constM_size, hM, hout .D (constM .D) (constM_size _) rfl] at h1
  have h2 := hout .C M hM hC N.init
  have h3 : N.startAt N.init = N := rfl
  rw [h3] at h2; rw [h2] at h1
  have := hG.hTR; have := hG.hPS
  cases h4 : N.out N.init <;> rw [h4] at h1 <;> simp only [Game.pay] at h1 <;> linarith

/-! ### The result -/

/-- **Theorem 2(a), upper limit.** For increasing convex costs, both machines of a semi-perfect
equilibrium with a payoff different from `(P, P)` have the same number `n ≥ 2` of states, and
`(n - 1) δᵢ ≤ 2 λ_alt` for both players, with `δᵢ ≤ λ_alt` if `n = 2`. -/
theorem spe_bound (hG : G.Valid) {c₁ c₂ : ℕ → ℝ} (hc₁ : Convex' c₁) (hc₂ : Convex' c₂)
    (h : IsSPE G c₁ c₂ M N) (hne : Nontrivial' G M N) :
    M.size = N.size ∧ 2 ≤ N.size ∧
    ((N.size : ℝ) - 1) * max (c₁ 2 - c₁ 1) (c₂ 2 - c₂ 1) ≤ 2 * lamAlt G ∧
    (N.size = 2 → max (c₁ 2 - c₁ 1) (c₂ 2 - c₂ 1) ≤ lamAlt G) := by
  obtain ⟨o₁, o₂⟩ := h.opt
  have hs : M.size = N.size := by
    obtain ⟨_, _, h1, h2, _⟩ := o₁.cycle hc₁
    obtain ⟨_, _, h3, h4, _⟩ := o₂.cycle hc₂
    omega
  have h2 : 2 ≤ N.size := by
    by_contra hlt
    have hN : N.size = 1 := by have := size_pos N; omega
    have hM : M.size = 1 := by omega
    have hMD := one_state hG o₁ hM hN
    have hND := one_state hG o₂ hN hM
    apply hne
    have hsub : ∀ K : Machine, K.size = 1 → ∀ q : K.Q, q = K.init := fun K hK q => by
      have := Fintype.card_le_one_iff_subsingleton.1 (le_of_eq hK); exact Subsingleton.elim _ _
    have hP : ∀ K K' : Machine, K.size = 1 → K'.size = 1 → K.out K.init = .D → K'.out K'.init = .D →
        payoff G K K' = G.P := by
      intro K K' hK hK' h1 h1'
      have hst : ∀ t, stage G K K' t = G.P := fun t => by
        unfold stage; rw [hsub K hK (run K K' t).1, hsub K' hK' (run K K' t).2, h1, h1']; rfl
      exact le_antisymm (payoff_le G _ _ _ (fun _ => 0) (fun t => by rw [hst]; simp))
        (payoff_ge G _ _ _ (fun t => by rw [hst]))
    rw [hP M N hM hN hMD hND, hP N M hN hM hND hMD]
  obtain ⟨H₁⟩ := o₁.ham hc₁ hs
  obtain ⟨H₂⟩ := o₂.ham hc₂ hs.symm
  have h2' : 2 ≤ M.size := by omega
  have hsum := H₁.payoff_sum hG hc₁ h2
  have hP1 := H₁.gt_P hG hc₁ h2
  have hP2 := H₂.gt_P hG hc₂ h2'
  have hPS := hG.hPS
  obtain ⟨b1, b1'⟩ := H₁.bound hG hc₁ h2 (by linarith)
  obtain ⟨b2, b2'⟩ := H₂.bound hG hc₂ h2' (by linarith)
  have f1 := H₁.floor hG
  have f2 := H₂.floor hG
  have g1 := hc₁.gap 1 (N.size - 1) le_rfl
  have g2 := hc₂.gap 1 (M.size - 1) le_rfl
  rw [Nat.add_sub_cancel' (by omega), Nat.cast_sub (by omega)] at g1 g2
  rw [hs] at b2 b2' f2 g2
  push_cast at g1 g2
  have hn : (2 : ℝ) ≤ N.size := by exact_mod_cast h2
  refine ⟨hs, h2, ?_, ?_⟩
  · rw [lamAlt, mul_max_of_nonneg _ _ (by linarith), mul_min_of_nonneg _ _ (by norm_num)]
    refine max_le (le_min ?_ ?_) (le_min ?_ ?_) <;> linarith
  · intro hn2
    have hv : payoff G M N = (G.T + G.S) / 2 ∧ payoff G N M = (G.T + G.S) / 2 := by
      have aux : ∀ {K : Machine} {c : ℕ → ℝ} {v : ℝ} {n : ℕ}, n = 2 → Convex' c → Ham G c K n v →
          v = (G.T + G.S) / 2 := by
        intro K c v n hn hc H
        subst hn
        obtain ⟨j, hj⟩ := H.exists_min
        obtain ⟨ja, jo⟩ := H.at_min hG hc le_rfl j hj
        have h3 := H.h_succ j
        have h4 := H.h_succ (j + 1)
        have h5 : H.h (j + 1 + 1) = H.h j := H.h_per j
        have h6 : H.z.r G j = G.T := by unfold Cyc.r; rw [ja, jo]; rfl
        have h7 := H.opposite hG hc le_rfl (j + 1)
        have h8 : H.z.r G (j + 1) = G.pay (H.z.a (j + 1)) (K.out (H.z.p (j + 1))) := rfl
        have hvT : v = G.T ∨ v = (G.T + G.S) / 2 := by
          rcases ha : H.z.a (j + 1) with _ | _ <;> rcases ho : K.out (H.z.p (j + 1)) with _ | _ <;>
            rw [ha, ho] at h7 h8 <;> simp only [Game.pay] at h8
          · exact absurd rfl h7
          · right; linarith
          · left; linarith
          · exact absurd rfl h7
        rcases hvT with h9 | h9
        · exfalso
          -- an average of `T` needs the same action and output in both places, so one state suffices
          have h10 : H.z.r G (j + 1) = G.T := by linarith
          have h11 : H.z.a (j + 1) = .D ∧ K.out (H.z.p (j + 1)) = .C := by
            have := hG.hTR; have := hG.hRP; have := hG.hPS
            rcases ha : H.z.a (j + 1) with _ | _ <;> rcases ho : K.out (H.z.p (j + 1)) with _ | _ <;>
              rw [ha, ho] at h8 <;> simp only [Game.pay] at h8
            · linarith
            · linarith
            · exact ⟨rfl, rfl⟩
            · linarith
          have hall : ∀ x, K.out x = .C := by
            intro x
            obtain ⟨i, _, rfl⟩ := H.surj x
            rcases hi : H.z.a i with _ | _
            · have h12 : i % 2 = j % 2 ∨ i % 2 = (j + 1) % 2 := by omega
              rcases h12 with h12 | h12
              · rw [← H.z.a_mod, h12, H.z.a_mod, ja] at hi; exact absurd hi (by decide)
              · rw [← H.z.a_mod, h12, H.z.a_mod, h11.1] at hi; exact absurd hi (by decide)
            · rw [H.no_merge hc le_rfl i j (by rw [hi, ja]), jo]
          have hT : G.T ≤ payoff G (constM .D) (K.startAt K.init) := by
            apply payoff_ge; intro t
            exact (congrArg (G.pay .D) (hall _)).ge
          have h13 := H.opt K.init (constM .D)
          rw [constM_size] at h13
          have := hc.first; linarith
        · exact h9
      exact ⟨aux hn2 hc₁ H₁, aux (by omega) hc₂ H₂⟩
    have b1'' := b1' hn2
    have b2'' := b2' hn2
    rw [hn2] at g1 g2 f1 f2
    push_cast at g1 g2
    rw [hv.1] at f1; rw [hv.2] at f2
    rw [lamAlt]
    refine max_le (le_min ?_ ?_) (le_min ?_ ?_) <;> linarith

end MemoryCost
