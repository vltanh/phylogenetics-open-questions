module
public import QuartetApprox.MinCutWordLocalBounds
public import QuartetApprox.TreeCodec
@[expose] public section
namespace QuartetApprox.MinCut.Word.LocalStorage

def budget (L : Nat) : Nat := 100*(L+1)^3

theorem storage_mono (n m W U : Nat) (vertices : n ≤ m) (weights : W ≤ U) : storageBound n W ≤  storageBound m U := by
  unfold storageBound
  gcongr

theorem count_bound (vs : List Nat) (qs : List (Request Nat)) : vs.length ≤ (LocalBounds.inputWord vs qs).length := by
  have count := encodeWords_length_ge (vs.map (fun x => List.replicate x true))
  have vertexBound : vs.length ≤ (Capacity.verticesWord vs).length := by
    simpa only [Capacity.verticesWord,List.length_map] using count
  exact vertexBound.trans (LocalBounds.input_words_length vs qs).1

theorem storage_budget (n W L : Nat) (vertices : n ≤ L) (weights : W ≤ 2*L) : storageBound n W ≤ budget L := by
  calc
    _  ≤  storageBound L (2*L) := storage_mono n L W (2*L) vertices weights
    _ = 20*L^3+4*L^2+7*L+1 := by unfold storageBound; ring
    _  ≤  budget L := by unfold budget; nlinarith [Nat.zero_le (L^3),Nat.zero_le (L^2)]

theorem input_storage (vs : List Nat) (qs : List (Request Nat)) (L : Nat)
    (length : (LocalBounds.inputWord vs qs).length ≤ L) :
    storageBound vs.length (LocalBounds.weightBudget vs qs) ≤ budget L :=
  storage_budget vs.length (LocalBounds.weightBudget vs qs) L ((count_bound vs qs).trans length)
    (by unfold LocalBounds.weightBudget; omega)

theorem budget_linear (L : Nat) : 2*L+1 ≤ budget L := by
  unfold budget
  nlinarith [Nat.zero_le (L^2),Nat.zero_le (L^3)]

theorem budget_stack (L : Nat) : L*(2*L+1) ≤ budget L := by
  unfold budget
  nlinarith [Nat.zero_le (L^3)]

theorem vertex_word_bound (vs : List Nat) (x : Nat) (member : x∈vs) : x ≤ (Capacity.verticesWord vs).length := by
  induction vs with
  | nil => simp at member
  | cons y ys ih =>
    rcases List.mem_cons.mp member with rfl | mem
    · simp only [Capacity.verticesWord,List.map_cons,encodeWords_cons,List.length_append,encodeWord_length,List.length_replicate]
      omega
    · have bound := ih mem
      simp only [Capacity.verticesWord,List.map_cons,encodeWords_cons,List.length_append,encodeWord_length,List.length_replicate] at bound ⊢
      omega

theorem output_budget (vs : List Nat) (qs : List (Request Nat)) (t : Tree Nat) (same : (labels t).Perm vs)
    (L : Nat) (length : (LocalBounds.inputWord vs qs).length ≤ L) : (outputCode t).length ≤ budget L := by
  have nBound : vs.length ≤ L := (count_bound vs qs).trans length
  have cover : ∀ x∈labels t,x < L+1 := by
    intro x hx
    have bound := (vertex_word_bound vs x (same.mem_iff.mp hx)).trans ((LocalBounds.input_words_length vs qs).1.trans length)
    omega
  have code := outputCode_length_add_one (L+1) t cover
  rw [same.length_eq] at code
  have product := Nat.mul_le_mul_right (L+1+3) nBound
  unfold budget
  nlinarith [Nat.zero_le (L^3)]

end QuartetApprox.MinCut.Word.LocalStorage
