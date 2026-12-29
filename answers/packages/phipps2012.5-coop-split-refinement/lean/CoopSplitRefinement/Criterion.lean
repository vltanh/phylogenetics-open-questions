module

public import CoopSplitRefinement.Plane

set_option autoImplicit false

@[expose] public section

namespace CoopSplitRefinement
open Finset
open scoped BigOperators NNReal
noncomputable section

variable {m : ℕ} {G H : Graph m} {w : Fin m → ℝ≥0}
  {a b c : ℝ≥0} {x y z : ℕ} {s : Fin m} {tags : Finset (Fin m)}

open Choices

namespace Choices

variable {n : ℕ} {F : Options n m} {P : Pick n → ℕ → Point} {p : Pick n}
  {u : Fin m → Point} {e f : Edge m} {A B : ℕ → Point}

lemma inc (h : ∀ e ∈ G, e ∈ H) : vertices G ⊆ vertices H := by
  intro v hv
  obtain ⟨e,he,k⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hv)
  exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨e, h _ he,k⟩)

lemma draws.shrink (h : draws G A u) (sub : ∀ e ∈ H, e ∈ G) : draws H A u := by
  obtain ⟨⟨hi,hj,hk⟩,d⟩ := h
  exact ⟨⟨fun a ha b hb => hi _ (inc sub ha) _ (inc sub hb),
    fun e he a ha => hj _ (sub _ he) a (inc sub ha),
    fun e he f hf => hk _ (sub _ he) _ (sub _ hf)⟩, fun e he => d _ (sub e he)⟩

lemma draws.congr (h : draws G A u) (eq : ∀ v ∈ vertices G, A v = B v) : draws G B u := by
  obtain ⟨⟨hi,hj,hk⟩,d⟩ := h
  have l (e : Edge m) (he : e ∈ G) := eq _ (Plane.endpoints he).1
  have r (e : Edge m) (he : e ∈ G) := eq _ (Plane.endpoints he).2
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro a ha b hb h
    exact hi a ha b hb (by rw [eq a ha,eq b hb,h])
  · intro e he v hv
    rw [← l e he, ← r e he, ← eq v hv]
    exact hj e he v hv
  · intro e he f hf hn z hx hy
    rw [← l e he, ← r e he] at hx
    rw [← l f hf, ← r f hf] at hy
    obtain ⟨v,k,g,j⟩ := hk e he f hf hn z hx hy
    have hv : v ∈ vertices G := k.elim
      (fun h => h.symm ▸ (Plane.endpoints he).1)
      (fun h => h.symm ▸ (Plane.endpoints he).2)
    exact ⟨v,k,g,(eq v hv).symm.trans j⟩
  · intro e he s hs
    rw [← l e he, ← r e he]
    exact d e he s hs

lemma in_part : e ∈ assemble F p ↔ ∃ i, e ∈ F i (p i) := by
  simp [assemble, List.mem_flatMap]

lemma in_vertices : x ∈ vertices (assemble F p) ↔ ∃ i, x ∈ vertices (F i (p i)) := by
  constructor
  · intro h
    obtain ⟨e,he,k⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp h)
    obtain ⟨i,hi⟩ := in_part.mp he
    exact ⟨i, List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨e,hi,k⟩)⟩
  · rintro ⟨i,hi⟩
    exact inc (fun _ he => in_part.mpr ⟨i,he⟩) hi

lemma left (h : x ∈ vertices G) (H : Graph m) : x ∈ vertices (G ++ H) :=
  inc (fun _ he => List.mem_append_left _ he) h

lemma right (G : Graph m) (h : x ∈ vertices H) : x ∈ vertices (G ++ H) :=
  inc (fun _ he => List.mem_append_right _ he) h

lemma pairwise :
    draws (assemble F p) A u ↔ ∀ i j, draws (F i (p i) ++ F j (p j)) A u := by
  constructor
  · intro h i j
    exact h.shrink fun e he => in_part.mpr ((List.mem_append.mp he).elim
      (fun k => ⟨i,k⟩) (fun k => ⟨j,k⟩))
  · intro h
    refine ⟨⟨?_,?_,?_⟩,?_⟩
    · intro x hx y hy
      obtain ⟨i,hx'⟩ := in_vertices.mp hx
      obtain ⟨j,hy'⟩ := in_vertices.mp hy
      exact (h i j).1.1 x (left hx' _) y (right _ hy')
    · intro e he v hv
      obtain ⟨i,hi⟩ := in_part.mp he
      obtain ⟨j,hj⟩ := in_vertices.mp hv
      exact (h i j).1.2.1 e (List.mem_append_left _ hi) v (right _ hj)
    · intro e he f hf
      obtain ⟨i,hi⟩ := in_part.mp he
      obtain ⟨j,hj⟩ := in_part.mp hf
      exact (h i j).1.2.2 e (List.mem_append_left _ hi) f (List.mem_append_right _ hj)
    · intro e he
      obtain ⟨i,hi⟩ := in_part.mp he
      exact (h i i).2 e (List.mem_append_left _ hi)

lemma same (h : localPoints F P) (i j : Fin n)
    (x : ℕ) (hx : x ∈ vertices (F i (p i) ++ F j (p j))) :
    P p x = P (pairPick i j (p i) (p j)) x := by
  obtain ⟨e, he, g⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hx)
  rcases List.mem_append.mp he with hi|hj
  · exact h _ _ i (by simp [pairPick]) x
      (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨e,hi,g⟩))
  · exact h _ _ j (by by_cases d : j=i <;> simp [pairPick,d]) x
      (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨e,hj,g⟩))

end Choices

/-- `thm:boolean` Pairwise conflicts characterize valid drawings for binary choices of paths. -/
theorem Proof.boolean_drawing {n : ℕ} (F : Options n m) (P : Pick n → ℕ → Point)
    (u : Fin m → Point) (h : localPoints F P) (p : Pick n) :
    draws (assemble F p) (P p) u ↔ passes F P u p := by
  rw [Choices.pairwise]
  constructor
  · intro d i j b c bad
    by_contra! f
    obtain ⟨rfl, rfl⟩ := f
    exact bad ((d i j).congr (same h i j))
  · intro pass i j
    have ok : ¬conflict F P u i j (p i) (p j) :=
      fun bad => (pass i j _ _ bad).elim (· rfl) (· rfl)
    exact (not_not.mp ok).congr (fun x hx => (same h i j x hx).symm)

end

end CoopSplitRefinement
