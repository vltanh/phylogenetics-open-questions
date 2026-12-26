module
public import CompleteMDC.Score
@[expose] public noncomputable section
namespace CompleteMDC
open Finset Real Filter Topology
open scoped Classical

variable {A : Type} [DecidableEq A]

theorem pathLengths (g s : Tree A) (h : complete g s) :
    score g s + edgeSum (fun C => joins C g) s + 2*(size s-1) = levels s := by
  induction s with
  | leaf => simp [score,edgeSum,levels,size]
  | fork l r il ir =>
    obtain ⟨p,q,a,b⟩ := h
    have left := count g (support l)
    have right := count g (support r)
    have x := visible g (support l) (by rw [p]; exact leaves l)
    have y := visible g (support r) (by rw [q]; exact leaves r)
    rw [score,edgeSum,levels,size]
    have := il a
    have := ir b
    omega

theorem crossings (g : Tree A) (C : Finset A) (miss : ¬support g ⊆ C) (xs : List A) :
    joins C (graft g (singles xs)) = joins C g := by
  induction xs generalizing g with
  | nil => rfl
  | cons a xs ih =>
    have h : ¬support g ∪ {a} ⊆ C := fun t => miss (subset_union_left.trans t)
    have n : ¬support (g.fork (.leaf a)) ⊆ C := h
    change joins C (graft (g.fork (.leaf a)) (singles xs)) = _
    rw [ih _ n]
    rw [joins,joins,support,ite_eq_right h,add_zero,add_zero]

theorem edgeEq (s : Tree A) (f g : Finset A → ℕ) (same : ∀ C ∈ allEdges s, f C = g C) :
    edgeSum f s = edgeSum g s := by
  induction s with
  | leaf => rfl
  | fork l r il ir =>
    have u (C) (h : C ∈ allEdges l) := same C (by simp [allEdges,h])
    have v (C) (h : C ∈ allEdges r) := same C (by simp [allEdges,h])
    rw [edgeSum,edgeSum,il u,ir v,same (support l) (by simp [allEdges]),
      same (support r) (by simp [allEdges])]

theorem signal (s : Tree A) (u v z : A) (xs : List A)
    (mixedEdge : ∀ C ∈ allEdges s, ¬({u,v,z} : Finset A) ⊆ C)
    (g : Tree A)
    (form : g = graft (.fork (.fork (.leaf u) (.leaf v)) (.leaf z)) (singles xs))
    (all : complete g s) :
    score g s + depth s {u,v} + 2*(size s-1) = levels s := by
  have e : edgeSum (fun C => joins C g) s = depth s {u,v} := by
    apply edgeEq
    intro C h
    have h' := mixedEdge C h
    have m : ¬support (.fork (.fork (.leaf u) (.leaf v)) (.leaf z)) ⊆ C := by
      simpa [support] using h'
    rw [form,crossings _ _ m]
    simp [joins,support,contains]
    rw [ite_eq_right h',add_zero]
    split <;> simp_all only [ite_true,ite_false]
  rw [← e]
  exact pathLengths g s all

end CompleteMDC
