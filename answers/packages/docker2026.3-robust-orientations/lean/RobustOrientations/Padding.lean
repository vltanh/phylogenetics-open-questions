module

public import RobustOrientations.Complete

public section

namespace RobustOrientations
open Finset

variable {V E : Type} (G : Graph V E) (d : E → Bool)

/-- Two one-edge omissions with the same omitted tail suffice for a global rank. -/
theorem merge_ranks (a b : E) (hab : a ≠ b) (ht : G.tail d a = G.tail d b)
    (ha : OmitRank G d a) (hb : OmitRank G d b) : Ranked G d := by
  obtain ⟨r,hr⟩ := ha
  obtain ⟨s,hs⟩ := hb
  let x := G.tail d a
  let u := fun v => r v - r x
  let v := fun y => s y - s x
  have first (e : E) (h : e ≠ a) : u (G.tail d e) < u (G.head d e) :=
    sub_lt_sub_right (hr e h) _
  have second (e : E) (h : e ≠ b) : v (G.tail d e) < v (G.head d e) :=
    sub_lt_sub_right (hs e h) _
  have hx : u x = v x := by simp [u,v]
  refine ⟨fun y => max (u y) (v y),fun e => ?_⟩
  by_cases he : e = a
  · subst e
    change max (u x) (v x) < _
    rw [hx,max_self]
    exact (second a hab).trans_le (le_max_right _ _)
  by_cases h : e = b
  · subst e
    have heq : u (G.tail d b) = v (G.tail d b) := by rw [← ht]; exact hx
    change max (u (G.tail d b)) (v (G.tail d b)) < _
    rw [← heq,max_self]
    exact (first b he).trans_le (le_max_left _ _)
  exact max_lt_max (first _ he) (second _ h)

variable [Fintype V] [Fintype E] [DecidableEq E]

theorem spare_iff_exact (k : ℕ) (many : Fintype.card V + k < Fintype.card E) :
    Spare G d k ↔ ExactlyRobust G d k := by
  constructor
  · intro h A ha
    have big : (univ : Finset V).card < Aᶜ.card := by
      rw [card_univ,card_compl,ha]
      omega
    obtain ⟨a,ha',b,hb',ne,ht⟩ := exists_ne_map_eq_of_card_lt_of_maps_to big
      (f := G.tail (flip d A)) (fun _ _ => mem_univ _)
    exact merge_ranks G _ a b ne ht (h A ha _ (mem_compl.mp ha')) (h A ha _ (mem_compl.mp hb'))
  · intro h A ha e _
    obtain ⟨r,hr⟩ := h A ha
    exact ⟨r,fun f _ => hr f⟩

theorem exact_iff_robust (k : ℕ) (many : Fintype.card V + k ≤ Fintype.card E) :
    ExactlyRobust G d k ↔ Robust G d k := by
  refine ⟨?_,fun h A ha => h A ha.le⟩
  induction k with
  | zero => exact fun h A ha => h A (by omega)
  | succ k ih =>
    intro h A ha
    by_cases full : A.card = k+1
    · exact h A full
    apply ih (by omega) _ A (by omega)
    apply (spare_iff_exact G d k (by omega)).mp
    intro B hB e he
    obtain ⟨r,hr⟩ := h (insert e B) (by rw [card_insert_of_notMem he,hB])
    exact ⟨r,fun f hf => by simpa [Graph.tail, Graph.head,flip,hf] using hr f⟩

theorem exact_dense (n k r : ℕ) (hr : r < n+1)
    (many : Fintype.card V + k < Fintype.card E) :
    ExactlyRobust (subdivide G n) (lift d n) ((n+1)*k+r) ↔ Robust G d k := by
  rw [← exact_iff_robust G d k many.le]
  by_cases h : r = 0
  · rw [h,add_zero,exact_multiple]
  · exact (exact_remainder G n d k r (by omega) hr).trans (spare_iff_exact G d k many)

theorem exists_exact_dense (s t : V) (n k r : ℕ) (hr : r < n+1)
    (many : Fintype.card V + k < Fintype.card E) :
    (∃ b : SubEdge E n → Bool, ST (subdivide G n) b (Sum.inl s) (Sum.inl t) ∧
       ExactlyRobust (subdivide G n) b ((n+1)*k+r)) ↔
    (∃ a : E → Bool, ST G a s t ∧ Robust G a k) := by
  constructor
  · rintro ⟨b,hst,h⟩
    obtain ⟨a,rfl⟩ := bipolar_coherent G n hst.1
    exact ⟨a,(st_lift_iff G n a s t).mp hst,(exact_dense G a n k r hr many).mp h⟩
  · rintro ⟨a,hst,h⟩
    exact ⟨lift a n,(st_lift_iff G n a s t).mpr hst,(exact_dense G a n k r hr many).mpr h⟩

end RobustOrientations
