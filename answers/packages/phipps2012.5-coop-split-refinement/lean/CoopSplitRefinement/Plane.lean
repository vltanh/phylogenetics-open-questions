module

public import CoopSplitRefinement.Defs

set_option autoImplicit false

@[expose] public section

namespace CoopSplitRefinement
open Finset
open scoped BigOperators NNReal
noncomputable section

variable {m : ℕ} {G H : Graph m} {w : Fin m → ℝ≥0}
  {a b c : ℝ≥0} {x y z : ℕ} {s : Fin m} {tags : Finset (Fin m)}

namespace Plane

def oneSide (a b p q : Point) : Prop :=
  (turn a b p ≠ 0 ∨ turn a b q ≠ 0) ∧ 0 ≤ turn a b p * turn a b q

instance {a b p q : Point} : Decidable (oneSide a b p q) := by unfold oneSide; infer_instance

def separate (P : ℕ → Point) (e f : Edge m) : Prop :=
  oneSide (P e.tail) (P e.head) (P f.tail) (P f.head)

instance {P : ℕ → Point} {e f : Edge m} : Decidable (separate P e f) := by
  unfold separate
  infer_instance

def plain (G : Graph m) (P : ℕ → Point) : Prop :=
  (∀ u ∈ vertices G, ∀ v ∈ vertices G, P u = P v → u = v) ∧
  (∀ e ∈ G, ∀ v ∈ vertices G, turn (P e.tail) (P e.head) (P v) = 0 →
      v = e.tail ∨ v = e.head) ∧
  (∀ e ∈ G, ∀ f ∈ G, e ≠ f → separate P e f ∨ separate P f e)

instance {P : ℕ → Point} : Decidable (plain G P) := by unfold plain; infer_instance

lemma segment_zero {a b p : Point} (h : onSegment a b p) : turn a b p = 0 := by
  obtain ⟨t, _, _, h1,h2⟩ := h
  unfold turn
  rw [h1,h2]
  ring

lemma end_parameter (u v t : ℚ) (hn : u ≠ 0 ∨ v ≠ 0) (hs : 0 ≤ u*v)
    (h0 : 0 ≤ t) (h1 : t ≤ 1) (h : (1-t)*u+t*v = 0) : t = 0 ∨ t = 1 := by
  by_contra! h'
  have a : 0 < 1-t := sub_pos.mpr (lt_of_le_of_ne h1 h'.2)
  have b : 0 < t := lt_of_le_of_ne h0 (Ne.symm h'.1)
  rcases lt_trichotomy u 0 with hu|hu|hu
  · have hv : v ≤ 0 := le_of_not_gt fun h => (not_lt_of_ge hs) (mul_neg_of_neg_of_pos hu h)
    exact (add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg a hu)
      (mul_nonpos_of_nonneg_of_nonpos b.le hv)).ne h
  · subst u
    simp only [mul_zero, zero_add, mul_eq_zero] at h
    exact hn.elim (fun t => t rfl) (fun hv => hv (h.resolve_left b.ne'))
  · have hv : 0 ≤ v := le_of_not_gt fun h => (not_lt_of_ge hs) (mul_neg_of_pos_of_neg hu h)
    exact (add_pos_of_pos_of_nonneg (mul_pos a hu) (mul_nonneg b.le hv)).ne' h

lemma end_point {a b p q z : Point} (h : oneSide a b p q)
    (e : onSegment a b z) (f : onSegment p q z) : p = z ∨ q = z := by
  obtain ⟨t,h0,h1,hx,hy⟩ := f
  have eq : turn a b z = (1-t)*turn a b p+t*turn a b q := by
    unfold turn
    rw [hx,hy]
    ring
  rw [segment_zero e] at eq
  rcases end_parameter _ _ t h.1 h.2 h0 h1 eq.symm with rfl|rfl
  · exact .inl (Prod.ext (by simpa using hx.symm) (by simpa using hy.symm))
  · exact .inr (Prod.ext (by simpa using hx.symm) (by simpa using hy.symm))

lemma endpoints {e : Edge m} (h : e ∈ G) : e.tail ∈ vertices G ∧ e.head ∈ vertices G := by
  simp only [vertices, List.mem_toFinset, List.mem_flatMap]
  exact ⟨⟨e, h, by simp⟩, ⟨e,h,by simp⟩⟩

lemma plain.plane {P : ℕ → Point} (h : plain G P) : hasPlaneDrawing G P := by
  have incidence : ∀ e ∈ G, ∀ v ∈ vertices G, onSegment (P e.tail) (P e.head) (P v) →
      v = e.tail ∨ v = e.head :=
    fun e he v hv hz => h.2.1 e he v hv (segment_zero hz)
  refine ⟨h.1, incidence, ?_⟩
  intro e he f hf ne z p q
  rcases h.2.2 e he f hf ne with r|r
  · rcases end_point r p q with rfl|rfl
    · exact ⟨_, incidence e he _ (endpoints hf).1 p, .inl rfl, rfl⟩
    · exact ⟨_, incidence e he _ (endpoints hf).2 p, .inr rfl, rfl⟩
  · rcases end_point r q p with rfl|rfl
    · exact ⟨_, .inl rfl, incidence f hf _ (endpoints he).1 q, rfl⟩
    · exact ⟨_, .inr rfl, incidence f hf _ (endpoints he).2 q, rfl⟩

def straight (G : Graph m) (P : ℕ → Point) (u : Fin m → Point) : Prop :=
  ∀ e ∈ G, ∀ s ∈ e.labels,
    let x := (P e.head).1 - (P e.tail).1
    let y := (P e.head).2 - (P e.tail).2
    (x = (u s).1 ∧ y = (u s).2) ∨ (x = -(u s).1 ∧ y = -(u s).2)

instance {P : ℕ → Point} {u : Fin m → Point} : Decidable (straight G P u) := by
  unfold straight
  infer_instance

lemma straight.parallel {P : ℕ → Point} {u : Fin m → Point} (h : straight G P u) :
    parallelDirections G P u := by
  intro e he s hs
  rcases h e he s hs with k|k
  · exact ⟨1, .inl rfl, by simpa using k⟩
  · exact ⟨-1, .inr rfl, by simpa using k⟩

end Plane

end

end CoopSplitRefinement
