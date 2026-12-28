module

public import QuartetBlob.DualDefs
public import QuartetBlob.Lift
public import Mathlib.Data.Finset.Max

set_option autoImplicit false

@[expose] public section

namespace QuartetBlobProof

open QuartetBlob

variable {n : ℕ}

open Finset

variable {cap a b k : ℕ} {P : Drawing}

def nested (P : Drawing) :=
  ∀ d ∈ P, ∀ e ∈ P, encloses d e ∨ encloses e d ∨ d.2 ≤ e.1 ∨ e.2 ≤ d.1

lemma laminar (h : Region cap a b P k) : nested P := by
  induction h with
  | border h =>
    intro d hd e he
    obtain rfl := mem_singleton.mp hd
    obtain rfl := mem_singleton.mp he
    exact Or.inl ⟨le_rfl,le_rfl⟩
  | @join a b c L R i j l r g p q =>
    have ac := (segment_bounds l).1
    have cb := (segment_bounds r).1
    intro d hd e he
    simp only [mem_insert,mem_union] at hd he
    rcases hd with rfl|dl|dr <;> rcases he with rfl|el|er
    · exact Or.inl ⟨le_rfl,le_rfl⟩
    · exact Or.inl ⟨((segment_bounds l).2 _ el).1,((segment_bounds l).2 _ el).2.2.1.trans cb.le⟩
    · exact Or.inl ⟨ac.le.trans ((segment_bounds r).2 _ er).1,((segment_bounds r).2 _ er).2.2.1⟩
    · exact Or.inr (Or.inl ⟨((segment_bounds l).2 _ dl).1,
        ((segment_bounds l).2 _ dl).2.2.1.trans cb.le⟩)
    · exact p _ dl _ el
    · exact Or.inr (Or.inr (Or.inl
        (((segment_bounds l).2 _ dl).2.2.1.trans ((segment_bounds r).2 _ er).1)))
    · exact Or.inr (Or.inl ⟨ac.le.trans ((segment_bounds r).2 _ dr).1,
        ((segment_bounds r).2 _ dr).2.2.1⟩)
    · exact Or.inr (Or.inr (Or.inr
        (((segment_bounds l).2 _ el).2.2.1.trans ((segment_bounds r).2 _ dr).1)))
    exact q _ dr _ er

lemma least_exists {D : Chord → Prop} (h : nested P)
    (together : ∀ d ∈ P, D d → ∀ e ∈ P, D e → d.1 < e.2 ∧ e.1 < d.2) :
    leastInterval P D (locate P D) := by
  classical
  refine Classical.epsilon_spec (p:=leastInterval P D) ?_
  by_cases good : (P.filter D).Nonempty
  · obtain ⟨d,hd,small⟩ := (P.filter D).exists_min_image (fun x => x.2 - x.1) good
    obtain ⟨m,dd⟩ := mem_filter.mp hd
    refine ⟨some ⟨d,m⟩,dd,?_⟩
    intro e he de
    have := together d m dd e he de
    have := together d m dd d m dd
    have := together e he de e he de
    have := small e (mem_filter.mpr ⟨he,de⟩)
    have := h d m e he
    change encloses e d
    unfold encloses at *
    omega
  refine ⟨none,?_⟩
  exact fun d hd g => good ⟨d,mem_filter.mpr ⟨hd,g⟩⟩

lemma parent_spec (h : Region cap a b P k) (d : Side P) :
    leastInterval P (fun e => e ≠ d.val ∧ encloses e d.val) (parentOf P d) := by
  refine least_exists (laminar h) ?_
  intro x _ g y _ z
  have := ((segment_bounds h).2 _ d.property).2.1
  unfold encloses at g z
  omega

lemma leaf_spec (h : Region cap a b P k) (w : Switch) (x : Gap n) :
    leastInterval P (fun e => coversCopy w e x) (leafAt P w x) := by
  refine least_exists (laminar h) ?_
  intro e _ g d _ j
  unfold coversCopy at *
  omega

def under {P : Drawing} (e : Side P) (v : Vertex P) :=
  match v with
  | none => False
  | some d => encloses e.val d.val

lemma under_leaf (h : Region cap a b P k) (w : Switch) (x : Gap n) (e : Side P) :
    under e (leafAt P w x) ↔ coversCopy w e.val x := by
  have spec := leaf_spec h w x
  cases g : leafAt P w x with
  | none =>
    rw [g] at spec
    exact iff_of_false id (spec e.val e.property)
  | some d =>
    rw [g] at spec
    obtain ⟨m,f⟩ := spec
    refine ⟨?_,f e.val e.property⟩
    intro p
    change encloses e.val d.val at p
    unfold encloses at p
    unfold coversCopy at *
    omega

end QuartetBlobProof
