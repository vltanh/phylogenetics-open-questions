module
public import LibraryTrace.Definitions
public import LibraryTrace.Extend
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LibraryTrace
open Finset Filter
open scoped Classical

lemma score_maximum {k : ℕ} {width : Layout k} (weights : Weights width) :
    ∃ best : Trace width, ∀ t, score weights t ≤ score weights best := by
  let t : Trace width := ⟨fun _ x => x.val,fun _ _ _ h => h⟩
  let S := Set.range (score weights)
  have nonempty : S.Nonempty := ⟨_,t,rfl⟩
  have bounded : BddAbove S := by
    refine ⟨∑ i, ∑ j, ∑ x, ∑ y, weights i j x y,?_⟩
    rintro a ⟨T,rfl⟩
    unfold score
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    split
    · exact sum_le_sum fun x _ => sum_le_sum fun y _ => by split <;> simp
    · exact Nat.zero_le _
  obtain ⟨best,e⟩ := Nat.sSup_mem nonempty bounded
  exact ⟨best,fun T => e.symm ▸ le_csSup bounded (show score weights T ∈ S from ⟨T,rfl⟩)⟩

private lemma sum_update {I : Type} [DecidableEq I] [Fintype I] (A : I → Type)
    [∀ i, Fintype (A i)] (i : I) (f : ((i : I) → A i) → ℚ) :
    (∑ z, f z) * (Fintype.card (A i) : ℚ) = ∑ z, ∑ a, f (Function.update z i a) := by
  let swap (p : ((j : I) → A j) × A i) := (Function.update p.1 i p.2, p.1 i)
  have inv : Function.Involutive swap := by
    intro p
    simp [swap]
  let g (p : ((j : I) → A j) × A i) := f p.1
  calc
    _ = ∑ p, g p := by
      rw [Fintype.sum_prod_type]
      simp only [g, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
      rw [mul_comm]
    _ = ∑ p, g (swap p) := (Equiv.sum_comp (inv.toPerm swap) g).symm
    _ = _ := by rw [Fintype.sum_prod_type]

theorem greedy_average {I : Type} [LinearOrder I] [Fintype I] (A : I → Type)
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (f : ((i : I) → A i) → ℚ) :
    ∃ z : (i : I) → A i,
      (∀ i (a : A i),
        (∑ x : (j : I) → A j, f (fun j => if j < i then z j else Function.update x i a j)) ≤
          ∑ x : (j : I) → A j, f (fun j => if j ≤ i then z j else x j)) ∧
      (∑ x, f x) / (Fintype.card ((i : I) → A i) : ℚ) ≤ f z := by
  let P := (i : I) → A i
  let trial (z : P) (i : I) (a : A i) :=
    ∑ x : P, f (fun j => if j < i then z j else Function.update x i a j)
  have choose (s : Finset I) : ∃ z : P, ∀ i ∈ s, ∀ a, trial z i a ≤ trial z i (z i) := by
    induction s using Finset.induction_on_max with
    | empty => exact ⟨fun _ => Classical.arbitrary _, by simp⟩
    | insert i s lt ih =>
      obtain ⟨z,hz⟩ := ih
      obtain ⟨v,_,hv⟩ := exists_max_image univ (trial z i) univ_nonempty
      have stable (u : I) (hu : u ≤ i) (a : A u) :
          trial (Function.update z i v) u a = trial z u a := by
        unfold trial
        refine sum_congr rfl fun x _ => congrArg f ?_
        funext j
        split
        · next hj => exact Function.update_of_ne (hj.trans_le hu).ne _ _
        · rfl
      refine ⟨Function.update z i v, fun u hu a => ?_⟩
      rcases mem_insert.mp hu with rfl|h
      · rw [stable _ le_rfl, Function.update_self, stable _ le_rfl]
        exact hv a (mem_univ _)
      · rw [stable _ (lt u h).le, stable _ (lt u h).le, Function.update_of_ne (lt u h).ne]
        exact hz u h a
  obtain ⟨z,hz⟩ := choose univ
  have greedy (i : I) (a : A i) :
      trial z i a ≤ ∑ x : P, f (fun j => if j ≤ i then z j else x j) := by
    refine (hz i (mem_univ _) a).trans_eq ?_
    unfold trial
    refine sum_congr rfl fun x _ => congrArg f ?_
    funext j
    rcases lt_trichotomy j i with h|rfl|h
    · simp [h,h.le]
    · simp
    · simp [h.not_ge,h.not_gt,Function.update_of_ne h.ne']
  have grow (s : Finset I) (initial : ∀ i ∈ s, ∀ j < i, j ∈ s) :
      (∑ x, f x) ≤ ∑ x : P, f (fun j => if j ∈ s then z j else x j) := by
    induction s using Finset.induction_on_max with
    | empty => simp [P]
    | insert i s lt ih =>
      have mem (j : I) : j ∈ s ↔ j < i := by
        refine ⟨lt j, fun h => ?_⟩
        exact (mem_insert.mp (initial i (mem_insert_self _ _) j h)).resolve_left h.ne
      have ins (j : I) : j ∈ insert i s ↔ j ≤ i := by
        rw [mem_insert,mem,or_comm,le_iff_lt_or_eq]
      refine (ih (fun u hu j hj => (mem j).mpr (hj.trans (lt u hu)))).trans ?_
      simp only [mem,ins]
      let g (x : P) := f (fun j => if j < i then z j else x j)
      apply le_of_mul_le_mul_right _ (show 0 < (Fintype.card (A i) : ℚ) by positivity)
      rw [sum_update A i g,sum_comm]
      refine (sum_le_sum (s := univ) fun a _ => greedy i a).trans_eq ?_
      rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]
  refine ⟨z,greedy,(div_le_iff₀ (by positivity)).mpr ?_⟩
  refine (grow univ (by simp)).trans_eq ?_
  simp [P, mul_comm]

private lemma sum_pair {I : Type} [DecidableEq I] [Fintype I] (A : I → Type)
    [∀ i, Fintype (A i)] (i j : I) (ne : i ≠ j)
    (hi : 0 < Fintype.card (A i)) (hj : 0 < Fintype.card (A j)) (f : A i → A j → ℚ) :
    (∑ z : (u : I) → A u, f (z i) (z j)) =
      (Fintype.card ((u : I) → A u) : ℚ) *
        ((∑ a, ∑ b, f a b) / ((Fintype.card (A i) : ℚ) * (Fintype.card (A j) : ℚ))) := by
  rw [← mul_div_assoc, eq_div_iff (by positivity), ← mul_assoc,
    sum_update A i (fun z => f (z i) (z j))]
  simp_rw [Function.update_self,Function.update_of_ne ne.symm]
  rw [sum_update A j (fun z => ∑ a, f a (z j))]
  simp_rw [Function.update_self]
  rw [sum_const,card_univ,nsmul_eq_mul,sum_comm (s := (univ : Finset (A j)))]

lemma pair_average {k : ℕ} {width : Layout k} (b : Backbone width)
    (w : Weights width) (i j : Fin k) (ne : i ≠ j) (x : Fin (width i)) (y : Fin (width j)) :
    (∑ z : (u : Fin k) → Fin (max 1 (b.count u)),
      if coincides (pickedSlot b (fun u => (z u).val) i x) (pickedSlot b (fun u => (z u).val) j y)
        then (w i j x y : ℚ) else 0) =
    (Fintype.card ((u : Fin k) → Fin (max 1 (b.count u))) : ℚ) *
      (((w i j x y : ℚ) * (contribution b i j x y : ℚ)) /
        ((b.count i : ℚ) * (b.count j : ℚ))) := by
  let f (u : Fin k) (a : ℕ) (r : Fin (width u)) :=
    if h : a < b.count u then b.slot u ⟨a,h⟩ r else none
  let g (a d : ℕ) : ℚ :=
    if coincides (f i a x) (f j d y) then (w i j x y : ℚ) else 0
  let A (u : Fin k) := Fin (max 1 (b.count u))
  have pos (u : Fin k) : 0 < Fintype.card (A u) := by
    simp [A]
  refine (sum_pair A i j ne (pos i) (pos j) (fun a d => g a.val d.val)).trans ?_
  simp only [A, Fintype.card_fin]
  by_cases hi : b.count i = 0
  · simp [g,f,hi,coincides]
  by_cases hj : b.count j = 0
  · simp [g,f,hj,coincides]
  rw [max_eq_right (Nat.one_le_iff_ne_zero.mpr hi),max_eq_right (Nat.one_le_iff_ne_zero.mpr hj)]
  congr 2
  unfold contribution
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_sum]
  simp [g,f]

theorem representative_certificate {k : ℕ} {width : Layout k}
    (b : Backbone width) (w : Weights width) :
    ∃ (pick : Fin k → ℕ) (t : Trace width), respectsProjection b pick t ∧
      certificate b w ≤ (score w t : ℚ) := by
  let A := (u : Fin k) → Fin (max 1 (b.count u))
  let pick (z : A) (i : Fin k) := (z i).val
  let G (z : A) (i j : Fin k) (x : Fin (width i)) (y : Fin (width j)) : ℚ :=
    if coincides (pickedSlot b (pick z) i x) (pickedSlot b (pick z) j y) then
      (w i j x y : ℚ) else 0
  let W (z : A) : ℚ := ∑ i, ∑ j, if i < j then ∑ x, ∑ y, G z i j x y else 0
  have sumW : (∑ z : A, W z) = (Fintype.card A : ℚ) * certificate b w := by
    unfold W certificate
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : i < j
    · simp only [ite_eq_left h]
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_comm, mul_sum]
      exact sum_congr rfl fun y _ => pair_average b w i j h.ne x y
    · simp [h]
  have nonempty (u : Fin k) : Nonempty (Fin (max 1 (b.count u))) := ⟨⟨0,by omega⟩⟩
  obtain ⟨z,_,hz⟩ := greedy_average (fun u => Fin (max 1 (b.count u))) W
  obtain ⟨t,ht⟩ := extend_representatives b (pick z)
  have pos : 0 < (Fintype.card A : ℚ) := by exact_mod_cast (Fintype.card_pos (α := A))
  rw [sumW, mul_div_cancel_left₀ _ pos.ne'] at hz
  refine ⟨pick z,t,ht,hz.trans ?_⟩
  unfold W score
  simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_zero]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  by_cases h : i < j
  · simp only [ite_eq_left h]
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    unfold G
    split
    · next e => rw [ite_eq_left (ht _ _ _ _ e)]
    · split <;> positivity
  · simp [h]

lemma certificate_le_maximum {k : ℕ} {width : Layout k} (b : Backbone width)
    (w : Weights width) (best : Trace width) (hbest : ∀ t, score w t ≤ score w best) :
    certificate b w ≤ (score w best : ℚ) := by
  obtain ⟨_,t,_,ht⟩ := representative_certificate b w
  exact ht.trans (Nat.cast_le.mpr (hbest t))

theorem library_certificate {k B : ℕ} {width : Layout k}
    (library : Fin B → Backbone width) :
    ∃ trace : Trace width, ∀ b, certificate (library b) (libraryWeights library) ≤
      (score (libraryWeights library) trace : ℚ) := by
  by_cases h : (univ : Finset (Fin B)).Nonempty
  · choose pick t ht using fun i => representative_certificate (library i) (libraryWeights library)
    obtain ⟨i,_,hi⟩ := exists_max_image univ (fun b => score (libraryWeights library) (t b)) h
    exact ⟨t i, fun b => (ht b).2.trans (Nat.cast_le.mpr (hi b (mem_univ b)))⟩
  · exact ⟨⟨fun _ x => x.val,fun _ _ _ lt => lt⟩,fun b => (h ⟨b,mem_univ b⟩).elim⟩

end LibraryTrace
