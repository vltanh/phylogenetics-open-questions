module

public import SequenceQuartets.MatrixDefs
public import Mathlib.Analysis.Matrix.PosDef

@[expose] public section

open Filter Finset
open scoped BigOperators Classical Topology
noncomputable section

namespace SequenceQuartets

open Phylogenetics Phylogenetics.RootedNetwork Phylogenetics.NMSC
open PhyloNetwork PhyloNetwork.Level1 Nanuq

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]
variable {N : RootedNetwork V E X}

variable {A : Type*} [Fintype A] [DecidableEq A] {M : X → X → Matrix A A ℝ}

omit [DecidableEq A] in
theorem trace_order {x y : Matrix A A ℝ} (h : (y-x).PosSemidef) :
    x.trace ≤ y.trace ∧ (x.trace < y.trace ↔ y ≠ x) := by
  have hs := h.trace_nonneg
  rw [Matrix.trace_sub] at hs
  refine ⟨sub_nonneg.mp hs, ⟨fun hl he => hl.ne (congrArg Matrix.trace he.symm), ?_⟩⟩
  intro hn
  refine lt_of_le_of_ne (sub_nonneg.mp hs) (fun he => hn (sub_eq_zero.mp ?_))
  exact h.trace_eq_zero_iff.mp (by rw [Matrix.trace_sub, he, sub_self])

omit [DecidableEq A] in
private theorem feature_diff {x y : Matrix A A ℝ} (hn : x ≠ y) :
    ∃ i, 4*0 < |feature x i - feature y i| := by
  by_contra! h
  refine hn (Matrix.ext fun i j => sub_eq_zero.mp ?_)
  exact abs_nonpos_iff.mp (by simpa [feature] using h (some (i,j)))

omit [Fintype V] [Fintype E] [DecidableEq A] [Fintype A] in
private theorem profile_map {C : Type*}
    {one two : Matrix A A ℝ → Matrix A A ℝ → Matrix A A ℝ → Prop}
    {f : Matrix A A ℝ → C} {one' two' : C → C → C → Prop}
    (h : Fits N M one two)
    (h1 : ∀ x y z, one x y z → one' (f x) (f y) (f z))
    (h2 : ∀ x y z, two x y z → two' (f x) (f y) (f z)) :
    Fits N (fun a b => f (M a b)) one' two' := by
  intro a b c hab hac hbc
  rcases h a b c hab hac hbc with ⟨u,v,w,ht⟩ | ⟨u,v,w,ht⟩ | ⟨u,v,w,ht⟩ |
    ⟨u,v,w,ht⟩ | ⟨u,v,w,ht⟩ | ⟨u,v,w,ht⟩
  · exact Or.inl ⟨u,v,w,h1 _ _ _ ht⟩
  · exact Or.inr (Or.inl ⟨u,v,w,h1 _ _ _ ht⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨u,v,w,h1 _ _ _ ht⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨u,v,w,h2 _ _ _ ht⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨u,v,w,h2 _ _ _ ht⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨u,v,w,h2 _ _ _ ht⟩))))

omit [Fintype V] [Fintype E] [DecidableEq A] in
theorem matrix_weak (h : MatrixLaw N M False) :
    Model N (channels M) none none := by
  refine profile_map (f := feature) h ?_ ?_
  · exact fun _ _ _ h => ⟨congrArg feature h.1, by simp⟩
  · exact fun _ _ _ h => ⟨(trace_order h.1).1, (trace_order h.2.1).1, by simp⟩

omit [Fintype V] [Fintype E] [DecidableEq A] in
theorem matrix_separated (h : MatrixLaw N M True) :
    Model N (channels M) none (some 0) := by
  refine profile_map (f := feature) h ?_ ?_
  · intro x y z h
    refine ⟨congrArg feature h.1, ?_⟩
    simpa using feature_diff (h.2 trivial)
  · intro x y z h
    obtain ⟨hy, hz, hn⟩ := h.2.2 trivial
    refine ⟨(trace_order h.1).1, (trace_order h.2.1).1, ?_⟩
    simpa [feature] using
      And.intro ((trace_order h.1).2.mpr hy)
        (And.intro ((trace_order h.2.1).2.mpr hz) (feature_diff hn))

end SequenceQuartets
