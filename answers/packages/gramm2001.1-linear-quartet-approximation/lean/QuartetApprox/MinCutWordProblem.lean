module
public import QuartetApprox.MinCutWordLabelsMinimum
public import QuartetApprox.MinCutWordLocalStorage
@[expose] public section
namespace QuartetApprox.MinCut.Word

structure Problem where
  vertices : List Nat
  requests : List (Request Nat)

namespace Problem

def wire (p : Problem) : List Bool := LocalBounds.inputWord p.vertices p.requests
def nodes (p : Problem) : Nat := 2*p.vertices.length-1
def codeSize (p : Problem) : Nat := p.vertices.sum+3*p.vertices.length-1

structure Valid (p : Problem) : Prop where
  unique : p.vertices.Nodup
  nonempty : p.vertices≠[]
  proper : ∀ q∈p.requests,[q.close₁,q.close₂,q.far].Nodup
  covered : ∀ q∈p.requests,∀ x∈[q.close₁,q.close₂,q.far],x∈p.vertices

def Solution (p : Problem) (t : Tree Nat) : Prop := (labels t).Perm p.vertices ∧ RecursiveMinCut p.requests t

structure Split (parent left right : Problem) : Prop where
  leftValid : left.Valid
  rightValid : right.Valid
  partition : (left.vertices++right.vertices).Perm parent.vertices
  minimum : Labels.Minimum parent.vertices parent.requests left.vertices.toFinset
  leftRequests : left.requests=restrictRequests left.vertices.toFinset parent.requests
  rightRequests : right.requests=restrictRequests right.vertices.toFinset parent.requests

theorem Valid.positive (p : Problem) (h : p.Valid) : 0<p.vertices.length := List.length_pos_iff.mpr h.nonempty

theorem tip_solution (p : Problem) (x : Nat) (singleton : p.vertices=[x]) : p.Solution (.tip x) := by
  refine ⟨?_,True.intro⟩
  simpa only [labels,singleton] using List.Perm.refl [x]

theorem Split.join (parent left right : Problem) (split : Split parent left right)
    (l r : Tree Nat) (hl : left.Solution l) (hr : right.Solution r) : parent.Solution (.fork l r) := by
  have same : (labels (.fork l r)).Perm parent.vertices := (hl.1.append hr.1).trans split.partition
  have leftSet : (labels l).toFinset=left.vertices.toFinset := List.toFinset_eq_of_perm _ _ hl.1
  have rightSet : (labels r).toFinset=right.vertices.toFinset := List.toFinset_eq_of_perm _ _ hr.1
  have allSet : (labels (.fork l r)).toFinset=parent.vertices.toFinset := List.toFinset_eq_of_perm _ _ same
  refine ⟨same,?_,?_,?_⟩
  · intro B sub nonempty complement
    rw [leftSet]
    apply split.minimum.2.2.2 B
    · simpa only [allSet] using sub
    · exact nonempty
    · simpa only [allSet] using complement
  · rw [leftSet,← split.leftRequests]
    exact hl.2
  · rw [rightSet,← split.rightRequests]
    exact hr.2

theorem Split.nodes (parent left right : Problem) (split : Split parent left right) :
    parent.nodes=left.nodes+right.nodes+1 := by
  have length := split.partition.length_eq
  have positiveL := split.leftValid.positive left
  have positiveR := split.rightValid.positive right
  simp only [List.length_append] at length
  unfold Problem.nodes
  omega

theorem Split.codeSize (parent left right : Problem) (split : Split parent left right) :
    parent.codeSize=left.codeSize+right.codeSize+1 := by
  have length := split.partition.length_eq
  have sums := split.partition.sum_eq
  have positiveL := split.leftValid.positive left
  have positiveR := split.rightValid.positive right
  simp only [List.length_append] at length
  simp only [List.sum_append] at sums
  unfold Problem.codeSize
  omega

theorem Split.vertex_count (parent left right : Problem) (split : Split parent left right) :
    parent.vertices.length=left.vertices.length+right.vertices.length := by
  simpa only [List.length_append] using split.partition.length_eq.symm

theorem outputCode_length_exact (t : Tree Nat) :
    (outputCode t).length+1=(labels t).sum+3*(labels t).length := by
  induction t with
  | tip x => simp [outputCode,labels]
  | fork l r ihl ihr =>
    simp only [outputCode,labels,List.length_cons,List.length_append,List.sum_append]
    omega

theorem Solution.output_size (p : Problem) (t : Tree Nat) (solution : p.Solution t) :
    (outputCode t).length=p.codeSize := by
  have length := outputCode_length_exact t
  rw [solution.1.length_eq,solution.1.sum_eq] at length
  unfold Problem.codeSize
  omega

theorem sum_length_mul (xs : List Nat) (L : Nat) (bounded : ∀ x∈xs,x≤L) : xs.sum≤xs.length*L := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have head := bounded x (by simp)
    have tail := ih (fun y hy => bounded y (List.mem_cons_of_mem x hy))
    simp only [List.sum_cons,List.length_cons]
    nlinarith

theorem codeSize_bound (p : Problem) (L : Nat) (input : p.wire.length≤L) : p.codeSize≤LocalStorage.budget L := by
  have count : p.vertices.length≤L := (LocalStorage.count_bound p.vertices p.requests).trans input
  have each : ∀ x∈p.vertices,x≤L := by
    intro x hx
    exact (LocalStorage.vertex_word_bound p.vertices x hx).trans
      ((LocalBounds.input_words_length p.vertices p.requests).1.trans input)
  have sumBound := sum_length_mul p.vertices L each
  have product := Nat.mul_le_mul_right L count
  have subtract : p.codeSize≤p.vertices.sum+3*p.vertices.length := Nat.sub_le _ _
  unfold LocalStorage.budget
  nlinarith [Nat.zero_le (L^3)]

end Problem
end QuartetApprox.MinCut.Word
