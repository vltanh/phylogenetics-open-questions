module
public import QuartetApprox.MinCutWordSolver
public import QuartetApprox.TreeWordLocalWireFrame
public import QuartetApprox.TreeWordOriginalCall
@[expose] public section
namespace QuartetApprox.TreeWordLocalBackend

def Spec (M : Machine) (C d : Nat) : Prop :=
  ∀ vs : List Nat,∀ qs : List (Request Nat),vs.Nodup → vs≠[] →
    (∀ q∈qs,[q.close₁,q.close₂,q.far].Nodup) → (∀ q∈qs,∀ x∈[q.close₁,q.close₂,q.far],x∈vs) →
    ∃ t : Tree Nat,(labels t).Perm vs ∧ MinCut.RecursiveMinCut qs t ∧
      executes M (MinCut.Word.LocalBounds.inputWord vs qs) (outputCode t)
        (C*((MinCut.Word.LocalBounds.inputWord vs qs).length+1)^d)

theorem exists_machine : ∃ M : Machine,∃ C d : Nat,Spec M C d := MinCut.Word.Solver.local_machine

theorem input_word (B : Tree Nat) (extra : Finset Nat) (loc : Nat → Finset Nat)
    (source : List (Request Nat)) (e : Finset Nat) :
    MinCut.Word.LocalBounds.inputWord (TreeWordLocalInput.vertices extra loc e)
      (TreeWordLocalInput.requests B extra loc source e)=TreeWordLocalInput.inputWord B extra loc source e := rfl

theorem output_size (n : Nat) (extra : Finset Nat) (sub : extra⊆Finset.range n)
    (loc : Nat → Finset Nat) (e : Finset Nat) (N : Tree Nat)
    (valid : (labels N).Perm (TreeWordLocalInput.vertices extra loc e)) :
    (outputCode N).length ≤ 3*(n+2)^2 := by
  have hc := TreeWordLocalInput.vertices_label_bound n extra sub loc e
  have hl : (labels N).length ≤ n+1 := by
    rw [valid.length_eq]
    have hcard : extra.card≤n := by simpa only [Finset.card_range] using Finset.card_le_card sub
    exact (TreeWordLocalInput.vertices_length extra loc e).trans (by omega)
  have hcode := outputCode_length_add_one (n+1) N (by
    intro x hx
    have hn := hc x (valid.mem_iff.mp hx)
    omega)
  have hmul := Nat.mul_le_mul_right (n+1+3) hl
  nlinarith

theorem source_output (M : Machine) (C d : Nat) (backend : Spec M C d)
    (B : Tree Nat) (extra : Finset Nat) (loc : Nat → Finset Nat)
    (source : List (Request Nat)) (e : Finset Nat) :
    ∃ N : Tree Nat,(labels N).Perm (TreeWordLocalInput.vertices extra loc e) ∧
      MinCut.RecursiveMinCut (TreeWordLocalInput.requests B extra loc source e) N ∧
      executes M (TreeWordLocalInput.inputWord B extra loc source e) (outputCode N)
        (C*((TreeWordLocalInput.inputWord B extra loc source e).length+1)^d) := by
  have hscope := TreeWordLocalInput.requests_proper B extra loc source e
  obtain ⟨N,hlabels,hrecursive,hexec⟩ := backend (TreeWordLocalInput.vertices extra loc e)
    (TreeWordLocalInput.requests B extra loc source e) (TreeWordLocalInput.vertices_nodup extra loc e)
    (TreeWordLocalInput.vertices_nonempty extra loc e) (fun q hq => (hscope q hq).1) (fun q hq => (hscope q hq).2)
  exact ⟨N,hlabels,hrecursive,by simpa only [input_word] using hexec⟩

end QuartetApprox.TreeWordLocalBackend
