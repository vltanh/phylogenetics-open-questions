import AffineDeletion.Defs

namespace AffineDeletion

open Classical

theorem step_bound (old new : Symbol) (bo bn : Bool) (h : Allowed old new) :
    opening bn new + pending (nextFlag bn new) (nextFlag bo old) ≤
      opening bo old + childErasure old new + pending bn bo := by
  cases old <;> cases new <;> cases bo <;> cases bn <;>
    simp_all [Allowed, opening, nextFlag, pending, childErasure]

theorem runs_change_bound (s : List (Symbol × Symbol))
    (h : ∀ p ∈ s, Allowed p.1 p.2) (bo bn : Bool) :
    runs bn (s.map Prod.snd) ≤ runs bo (s.map Prod.fst) +
      (s.map (fun p => childErasure p.1 p.2)).sum + pending bn bo := by
  induction s generalizing bo bn with
  | nil => simp [runs, pending]
  | cons p s ih =>
      rcases p with ⟨old, new⟩
      have hs : ∀ p ∈ s, Allowed p.1 p.2 := by
        intro p hp
        exact h p (List.mem_cons_of_mem _ hp)
      have hlocal := step_bound old new bo bn (h (old, new) (by simp))
      have htail := ih hs (nextFlag bo old) (nextFlag bn new)
      simp only [List.map_cons, runs, List.sum_cons]
      omega

theorem encode_allowed (po co pn cn : Bool)
    (hp : pn = true → po = true) (hc : cn = true → co = true) :
    Allowed (encode po co) (encode pn cn) := by
  cases po <;> cases co <;> cases pn <;> cases cn <;> simp_all [encode, Allowed]

theorem encode_erasure (po co pn cn : Bool) :
    childErasure (encode po co) (encode pn cn) =
      if co = true ∧ cn = false then 1 else 0 := by
  cases po <;> cases co <;> cases pn <;> cases cn <;> simp [encode, childErasure]

/-- The exact event-count inequality, proved from the scan, not postulated. -/
theorem events_nested {m : ℕ} (P C P' C' : Row m)
    (hp : Included P' P) (hc : Included C' C) :
    events P' C' ≤ events P C + erasedN C' C := by
  let s := List.ofFn (fun i : Fin m => (encode (P i) (C i), encode (P' i) (C' i)))
  have hs : ∀ p ∈ s, Allowed p.1 p.2 := by
    intro p hmem
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hmem
    exact encode_allowed _ _ _ _ (hp i) (hc i)
  have hh := runs_change_bound s hs false false
  simpa [s, events, edgeWord, List.map_ofFn, List.sum_ofFn,
    encode_erasure, erasedN, pending, Function.comp_def] using hh

theorem size_difference {m : ℕ} (C A : Row m) (h : Included C A) :
    size A - size C = erased C A := by
  classical
  simp only [size, erased, erasedN, Nat.cast_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hi := h i
  cases ha : A i <;> cases hc : C i <;> simp_all

theorem length_is_deleted_residues {m : ℕ} (P C : Row m) (h : Included C P) :
    size P - size C = (lostLength P C : ℝ) := by
  simpa [erased, erasedN, lostLength] using size_difference C P h

theorem erased_nonneg {m : ℕ} (C A : Row m) : 0 ≤ erased C A := by
  exact Nat.cast_nonneg _

theorem erased_self {m : ℕ} (A : Row m) : erased A A = 0 := by
  simp [erased, erasedN]

theorem erased_pos {m : ℕ} (C A : Row m) (h : Included C A) (hne : C ≠ A) :
    0 < erased C A := by
  classical
  have hex : ∃ i, A i = true ∧ C i = false := by
    by_contra hn
    apply hne
    funext i
    have hi := h i
    have hni : ¬ (A i = true ∧ C i = false) := by
      intro hh
      exact hn ⟨i, hh⟩
    cases ha : A i <;> cases hc : C i <;> simp_all
  obtain ⟨i, hi⟩ := hex
  have hn : 0 < erasedN C A := by
    unfold erasedN
    apply Finset.sum_pos'
    · intro j _
      exact Nat.zero_le _
    · exact ⟨i, Finset.mem_univ i, by simp [hi.1, hi.2]⟩
  exact Nat.cast_pos.mpr hn

theorem edge_gap {m : ℕ} (P C P' C' : Row m) (α β : ℝ)
    (ha : 0 ≤ α) (hp : Included P' P) (hc : Included C' C) :
    α * erased C' C - β * (erased P' P - erased C' C) ≥
      edgeCost α β P' C' - edgeCost α β P C := by
  have hev : (events P' C' : ℝ) ≤ (events P C : ℝ) + erased C' C := by
    simpa only [erased, Nat.cast_add] using
      (Nat.cast_le (α := ℝ)).mpr (events_nested P C P' C' hp hc)
  have hmul := mul_le_mul_of_nonneg_left hev ha
  have hp' := size_difference P' P hp
  have hc' := size_difference C' C hc
  unfold edgeCost
  rw [← hc'] at hmul
  rw [← hp', ← hc']
  ring_nf at hmul ⊢
  linarith

variable {V E : Type*} [Fintype V] [Fintype E]

theorem push_sum (f : E → V) (w : E → ℝ) (s : V → ℝ) :
    (∑ v, (∑ e, if f e = v then w e else 0) * s v) = ∑ e, w e * s (f e) := by
  classical
  calc
    _ = ∑ v, ∑ e, if f e = v then w e * s v else 0 := by
      apply Finset.sum_congr rfl
      intro v _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro e _
      split_ifs <;> simp_all
    _ = ∑ e, ∑ v, if f e = v then w e * s v else 0 := Finset.sum_comm
    _ = _ := by simp

theorem incidence_identity (src dst : E → V) (α β : E → ℝ) (s : V → ℝ) :
    (∑ e, (β e * (s (src e) - s (dst e)) - α e * s (dst e))) =
      ∑ v, coefficient src dst α β v * s v := by
  classical
  symm
  simp only [coefficient, sub_mul, Finset.sum_sub_distrib]
  rw [push_sum src β s, push_sum dst (fun e => β e + α e) s]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  ring

theorem eventSlack_nonneg {m : ℕ} (P C P' C' : Row m)
    (hp : Included P' P) (hc : Included C' C) :
    0 ≤ eventSlack P C P' C' := by
  have hh : (events P' C' : ℝ) ≤ (events P C : ℝ) + erased C' C := by
    simpa only [erased, Nat.cast_add] using
      (Nat.cast_le (α := ℝ)).mpr (events_nested P C P' C' hp hc)
  unfold eventSlack
  linarith

theorem cost_decomposition {m : ℕ} (src dst : E → V) (α β : E → ℝ)
    (A C : V → Row m) (hsub : ∀ v, Included (C v) (A v)) :
    totalCost src dst α β A - totalCost src dst α β C =
      (∑ v, coefficient src dst α β v * erased (C v) (A v)) +
      ∑ e, α e * eventSlack (A (src e)) (A (dst e)) (C (src e)) (C (dst e)) := by
  rw [← incidence_identity]
  simp only [totalCost, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  have hp := size_difference (C (src e)) (A (src e)) (hsub (src e))
  have hc := size_difference (C (dst e)) (A (dst e)) (hsub (dst e))
  unfold edgeCost eventSlack
  rw [← hp, ← hc]
  ring

theorem exact_optimizer_criterion {m : ℕ} (src dst : E → V) (α β : E → ℝ)
    (A C : V → Row m) (hsub : ∀ v, Included (C v) (A v))
    (ha : ∀ e, 0 ≤ α e)
    (hc : ∀ v, 0 ≤ coefficient src dst α β v * erased (C v) (A v)) :
    totalCost src dst α β A = totalCost src dst α β C ↔
      (∀ v, coefficient src dst α β v * erased (C v) (A v) = 0) ∧
      (∀ e, α e * eventSlack (A (src e)) (A (dst e)) (C (src e)) (C (dst e)) = 0) := by
  have he : ∀ e, 0 ≤ α e * eventSlack (A (src e)) (A (dst e))
      (C (src e)) (C (dst e)) := by
    intro e
    exact mul_nonneg (ha e) (eventSlack_nonneg _ _ _ _ (hsub (src e)) (hsub (dst e)))
  have hd := cost_decomposition src dst α β A C hsub
  have hvsum := Finset.sum_nonneg (fun v (_ : v ∈ Finset.univ) => hc v)
  have hesum := Finset.sum_nonneg (fun e (_ : e ∈ Finset.univ) => he e)
  constructor
  · intro heq
    constructor
    · intro v
      have hle := Finset.single_le_sum (fun w (_ : w ∈ Finset.univ) => hc w)
        (Finset.mem_univ v)
      have hv := hc v
      linarith
    · intro e
      have hle := Finset.single_le_sum (fun f (_ : f ∈ Finset.univ) => he f)
        (Finset.mem_univ e)
      have he' := he e
      linarith
  · rintro ⟨hv, he'⟩
    simp_rw [hv, he'] at hd
    simp only [Finset.sum_const_zero, add_zero] at hd
    linarith

/-- Quantitative certificate for any finite edge system and nested configurations. -/
theorem cost_gap {m : ℕ} (src dst : E → V) (α β : E → ℝ)
    (A C : V → Row m) (ha : ∀ e, 0 ≤ α e) (hsub : ∀ v, Included (C v) (A v)) :
    (∑ v, coefficient src dst α β v * erased (C v) (A v)) ≤
      totalCost src dst α β A - totalCost src dst α β C := by
  have he : ∀ e, β e * (erased (C (src e)) (A (src e)) -
      erased (C (dst e)) (A (dst e))) - α e * erased (C (dst e)) (A (dst e)) ≤
      edgeCost (α e) (β e) (A (src e)) (A (dst e)) -
      edgeCost (α e) (β e) (C (src e)) (C (dst e)) := by
    intro e
    have hh := edge_gap (A (src e)) (A (dst e)) (C (src e)) (C (dst e))
      (α e) (β e) (ha e) (hsub (src e)) (hsub (dst e))
    linarith
  have hs := Finset.sum_le_sum (fun e (_ : e ∈ Finset.univ) => he e)
  rw [incidence_identity src dst α β (fun v => erased (C v) (A v))] at hs
  simpa [totalCost, Finset.sum_sub_distrib] using hs

theorem reach_presence {m : ℕ} (src dst : E → V) (A : V → Row m)
    (hA : Feasible src dst A) {v w : V} (h : Reach src dst v w) (i : Fin m)
    (hw : A w i = true) : A v i = true := by
  induction h with
  | refl => exact hw
  | step e h ih => exact hA e i (ih hw)

theorem reach_from_leaf (src dst : E → V) {v w : V} (hv : NoOut src v)
    (h : Reach src dst v w) : v = w := by
  cases h with
  | refl => rfl
  | step e h => exact False.elim (hv e rfl)

theorem canonical_true_iff {m : ℕ} (src dst : E → V) (obs : V → Row m)
    (v : V) (i : Fin m) :
    canonical src dst obs v i = true ↔
      ∃ l, NoOut src l ∧ Reach src dst v l ∧ obs l i = true := by
  classical
  simp [canonical]

theorem canonical_feasible {m : ℕ} (src dst : E → V) (obs : V → Row m) :
    Feasible src dst (canonical src dst obs) := by
  intro e i hi
  obtain ⟨l, hl, hr, ho⟩ := (canonical_true_iff src dst obs _ _).mp hi
  exact (canonical_true_iff src dst obs _ _).mpr ⟨l, hl, Reach.step e hr, ho⟩

theorem canonical_at_leaf {m : ℕ} (src dst : E → V) (obs : V → Row m)
    (v : V) (hv : NoOut src v) : canonical src dst obs v = obs v := by
  classical
  funext i
  have hiff : canonical src dst obs v i = true ↔ obs v i = true := by
    rw [canonical_true_iff]
    constructor
    · rintro ⟨l, _, hr, ho⟩
      have hh := reach_from_leaf src dst hv hr
      simpa [hh] using ho
    · intro ho
      exact ⟨v, hv, Reach.refl v, ho⟩
  cases hc : canonical src dst obs v i <;> cases ho : obs v i <;> simp_all

theorem canonical_below {m : ℕ} (src dst : E → V) (obs A : V → Row m)
    (hA : Feasible src dst A) (hfit : FitsLeaves src obs A) :
    ∀ v, Included (canonical src dst obs v) (A v) := by
  intro v i hi
  obtain ⟨l, hl, hr, ho⟩ := (canonical_true_iff src dst obs _ _).mp hi
  apply reach_presence src dst A hA hr i
  simpa [hfit l hl] using ho

/-- Earliest deletion is globally optimal throughout the nonnegative incidence cone. -/
theorem canonical_optimal {m : ℕ} (src dst : E → V) (α β : E → ℝ)
    (obs A : V → Row m) (ha : ∀ e, 0 ≤ α e)
    (hc : ∀ v, ¬ NoOut src v → 0 ≤ coefficient src dst α β v)
    (hA : Feasible src dst A) (hfit : FitsLeaves src obs A) :
    totalCost src dst α β (canonical src dst obs) ≤ totalCost src dst α β A := by
  classical
  have hgap := cost_gap src dst α β A (canonical src dst obs) ha
    (canonical_below src dst obs A hA hfit)
  have hnon : 0 ≤ ∑ v, coefficient src dst α β v *
      erased (canonical src dst obs v) (A v) := by
    apply Finset.sum_nonneg
    intro v _
    by_cases hv : NoOut src v
    · rw [canonical_at_leaf src dst obs v hv, hfit v hv, erased_self]
      simp
    · exact mul_nonneg (hc v hv) (erased_nonneg _ _)
  linarith

/-- A strict cone gives uniqueness of all ancestral rows, not an ordering of events. -/
theorem canonical_unique {m : ℕ} (src dst : E → V) (α β : E → ℝ)
    (obs A : V → Row m) (ha : ∀ e, 0 ≤ α e)
    (hc : ∀ v, ¬ NoOut src v → 0 < coefficient src dst α β v)
    (hA : Feasible src dst A) (hfit : FitsLeaves src obs A)
    (heq : totalCost src dst α β A = totalCost src dst α β (canonical src dst obs)) :
    A = canonical src dst obs := by
  classical
  have hsub := canonical_below src dst obs A hA hfit
  have hgap := cost_gap src dst α β A (canonical src dst obs) ha hsub
  rw [heq, sub_self] at hgap
  have hnon : ∀ v, 0 ≤ coefficient src dst α β v *
      erased (canonical src dst obs v) (A v) := by
    intro v
    by_cases hv : NoOut src v
    · rw [canonical_at_leaf src dst obs v hv, hfit v hv, erased_self]
      simp
    · exact mul_nonneg (le_of_lt (hc v hv)) (erased_nonneg _ _)
  funext v
  by_contra hne
  have hv : ¬ NoOut src v := by
    intro hv
    apply hne
    rw [canonical_at_leaf src dst obs v hv, hfit v hv]
  have hpos : 0 < coefficient src dst α β v *
      erased (canonical src dst obs v) (A v) :=
    mul_pos (hc v hv) (erased_pos _ _ (hsub v) (Ne.symm hne))
  have hle := Finset.single_le_sum (fun w (_ : w ∈ Finset.univ) => hnon w)
    (Finset.mem_univ v)
  linarith

theorem canonical_root_fixed {m : ℕ} (src dst : E → V) (obs A : V → Row m)
    (hA : Feasible src dst A) (hfit : FitsLeaves src obs A) (r : V)
    (hcover : ∀ i, ∃ l, NoOut src l ∧ Reach src dst r l ∧ obs l i = true) :
    canonical src dst obs r = A r := by
  funext i
  have hc : canonical src dst obs r i = true :=
    (canonical_true_iff src dst obs r i).mpr (hcover i)
  have ha := canonical_below src dst obs A hA hfit r i hc
  exact hc.trans ha.symm

/-- This version allows fixed root and leaf rows to have zero or negative coefficients. -/
theorem canonical_unique_with_fixed {m : ℕ} (src dst : E → V) (α β : E → ℝ)
    (obs A : V → Row m) (ha : ∀ e, 0 ≤ α e)
    (hc : ∀ v, canonical src dst obs v = A v ∨ 0 < coefficient src dst α β v)
    (hA : Feasible src dst A) (hfit : FitsLeaves src obs A)
    (heq : totalCost src dst α β A = totalCost src dst α β (canonical src dst obs)) :
    A = canonical src dst obs := by
  classical
  have hsub := canonical_below src dst obs A hA hfit
  have hgap := cost_gap src dst α β A (canonical src dst obs) ha hsub
  have hnon : ∀ v, 0 ≤ coefficient src dst α β v *
      erased (canonical src dst obs v) (A v) := by
    intro v
    rcases hc v with he | hp
    · rw [he, erased_self]
      simp
    · exact mul_nonneg hp.le (erased_nonneg _ _)
  funext v
  rcases hc v with he | hp
  · exact he.symm
  · by_contra hne
    have hpos := mul_pos hp (erased_pos _ _ (hsub v) (Ne.symm hne))
    have hle := Finset.single_le_sum (fun w (_ : w ∈ Finset.univ) => hnon w)
      (Finset.mem_univ v)
    rw [heq, sub_self] at hgap
    linarith

theorem coefficient_uniform (src dst : E → V) (α β : ℝ) (v : V) :
    coefficient src dst (fun _ => α) (fun _ => β) v =
      (degree src v : ℝ) * β - (degree dst v : ℝ) * (β + α) := by
  classical
  have hs (f : E → V) (w : ℝ) :
      (∑ e, if f e = v then w else 0) = (degree f v : ℝ) * w := by
    rw [← Finset.sum_filter]
    simp [degree]
  unfold coefficient
  rw [hs src β, hs dst (β + α)]

theorem uniform_coefficient_bound (src dst : E → V) (α β : ℝ) (v : V)
    (d : ℕ) (ha : 0 ≤ α) (hb : 0 ≤ β)
    (hin : degree dst v ≤ 1) (hout : d ≤ degree src v) :
    ((d : ℝ) - 1) * β - α ≤ coefficient src dst (fun _ => α) (fun _ => β) v := by
  rw [coefficient_uniform]
  have hi : (degree dst v : ℝ) ≤ 1 := by exact_mod_cast hin
  have ho : (d : ℝ) ≤ (degree src v : ℝ) := by exact_mod_cast hout
  have hi' := mul_le_mul_of_nonneg_right hi (add_nonneg hb ha)
  have ho' := mul_le_mul_of_nonneg_right ho hb
  nlinarith

/-- In particular, this applies to every rooted tree of minimum internal outdegree d. -/
theorem common_cost_optimal {m : ℕ} (src dst : E → V) (obs A : V → Row m)
    (d : ℕ) (α β : ℝ) (ha : 0 ≤ α) (hb : 0 ≤ β)
    (hthreshold : α ≤ ((d : ℝ) - 1) * β)
    (hdegree : ∀ v, ¬ NoOut src v → degree dst v ≤ 1 ∧ d ≤ degree src v)
    (hA : Feasible src dst A) (hfit : FitsLeaves src obs A) :
    totalCost src dst (fun _ => α) (fun _ => β) (canonical src dst obs) ≤
      totalCost src dst (fun _ => α) (fun _ => β) A := by
  apply canonical_optimal src dst (fun _ => α) (fun _ => β) obs A (fun _ => ha)
  · intro v hv
    have hh := uniform_coefficient_bound src dst α β v d ha hb
      (hdegree v hv).1 (hdegree v hv).2
    linarith
  · exact hA
  · exact hfit

theorem common_cost_unique {m : ℕ} (src dst : E → V) (obs A : V → Row m)
    (d : ℕ) (α β : ℝ) (ha : 0 ≤ α) (hb : 0 ≤ β)
    (hthreshold : α < ((d : ℝ) - 1) * β)
    (hdegree : ∀ v, ¬ NoOut src v → degree dst v ≤ 1 ∧ d ≤ degree src v)
    (hA : Feasible src dst A) (hfit : FitsLeaves src obs A)
    (heq : totalCost src dst (fun _ => α) (fun _ => β) A =
      totalCost src dst (fun _ => α) (fun _ => β) (canonical src dst obs)) :
    A = canonical src dst obs := by
  apply canonical_unique src dst (fun _ => α) (fun _ => β) obs A (fun _ => ha)
  · intro v hv
    have hh := uniform_coefficient_bound src dst α β v d ha hb
      (hdegree v hv).1 (hdegree v hv).2
    linarith
  · exact hA
  · exact hfit
  · exact heq

theorem fork_cost_identity {K : Type*} [Fintype K] (a b : ℝ) (α β : K → ℝ)
    (side : K → Bool) :
    forkCost a b α β side earlyRow - forkCost a b α β side fullRow =
      a - ((∑ k, β k) - b) := by
  have hfull : size fullRow = 3 := by
    simp only [size, fullRow, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Bool.true_eq, if_true, Finset.univ_eq_empty, Finset.sum_empty]
    norm_num
  have hearly : size earlyRow = 2 := by
    simp only [size, earlyRow, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Bool.true_eq, Bool.false_eq_true, if_true, if_false, Finset.univ_eq_empty, Finset.sum_empty]
    norm_num
  have hrows : ∀ k, edgeCost (α k) (β k) earlyRow (tipRow (side k)) -
      edgeCost (α k) (β k) fullRow (tipRow (side k)) = - β k := by
    intro k
    cases hb : side k <;>
      simp [tipRow, hb, edgeCost, events, edgeWord, runs, nextFlag, opening,
        encode, fullRow, earlyRow, leftRow, rightRow, Fin.sum_univ_succ,
        List.ofFn_succ] <;> change β k * (size earlyRow - _) - β k * (size fullRow - _) = _
    all_goals rw [hfull, hearly] <;> ring
  have hin : edgeCost a b fullRow earlyRow - edgeCost a b fullRow fullRow = a + b := by
    simp [edgeCost, events, edgeWord, runs, nextFlag, opening, encode, fullRow, earlyRow, Fin.sum_univ_succ, List.ofFn_succ]
    change b * (size fullRow - size earlyRow) = b
    rw [hfull, hearly]
    ring
  unfold forkCost
  have hs : (∑ k, edgeCost (α k) (β k) earlyRow (tipRow (side k))) -
      (∑ k, edgeCost (α k) (β k) fullRow (tipRow (side k))) = - ∑ k, β k := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [hrows]
    simp
  linarith

theorem fork_strict_obstruction {K : Type*} [Fintype K] (a b : ℝ)
    (α β : K → ℝ) (side : K → Bool) (h : (∑ k, β k) - b < a) :
    forkCost a b α β side fullRow < forkCost a b α β side earlyRow := by
  have hh := fork_cost_identity a b α β side
  linarith

theorem fork_boundary_tie {K : Type*} [Fintype K] (a b : ℝ)
    (α β : K → ℝ) (side : K → Bool) (h : (∑ k, β k) - b = a) :
    forkCost a b α β side fullRow = forkCost a b α β side earlyRow := by
  have hh := fork_cost_identity a b α β side
  linarith

theorem common_fork_gap (d : ℕ) (α β : ℝ) (side : Fin d → Bool) :
    forkCost α β (fun _ => α) (fun _ => β) side earlyRow -
      forkCost α β (fun _ => α) (fun _ => β) side fullRow =
      α - ((d : ℝ) - 1) * β := by
  rw [fork_cost_identity]
  simp
  ring

end AffineDeletion
