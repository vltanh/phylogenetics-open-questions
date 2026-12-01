module
public import QuartetApprox.MinCutWordGlobal
public import QuartetApprox.MinCutWordCapacityMatrix
public import Mathlib.Data.List.Nodup
@[expose] public section
namespace QuartetApprox.MinCut.Word.LocalBounds
open WordProgram

theorem sum_label_weight (vs : List Nat) (nodup : vs.Nodup) (label weight : Nat) :
    (∑ i : Fin vs.length,if vs[i]=label then weight else 0)≤weight := by
  by_cases found : ∃ i : Fin vs.length,vs[i]=label
  · obtain ⟨i,hi⟩ := found
    have total : (∑ j : Fin vs.length,if vs[j]=label then weight else 0)=weight := by
      rw [Finset.sum_eq_single i]
      · simp only [hi,ite_true]
      · intro j hj different
        have hn : vs[j]≠label := by
          intro he
          have equal : j=i := Fin.ext (nodup.getElem_inj_iff.mp (he.trans hi.symm))
          exact different equal
        exact ite_eq_right hn
      · intro impossible
        exact False.elim (impossible (Finset.mem_univ i))
    exact total.le
  · have each : ∀ i : Fin vs.length,vs[i]≠label := by intro i hi; exact found ⟨i,hi⟩
    simp only [each,ite_false,Finset.sum_const_zero]
    exact Nat.zero_le _

theorem single_row_bound (vs : List Nat) (nodup : vs.Nodup) (q : Request Nat) (a : Nat) :
    (∑ j : Fin vs.length,Flow.singleCapacity q a vs[j])≤2*q.weight := by
  have h1 := sum_label_weight vs nodup q.close₁ q.weight
  have h2 := sum_label_weight vs nodup q.close₂ q.weight
  have pointwise : ∀ j : Fin vs.length,Flow.singleCapacity q a vs[j]≤
      (if vs[j]=q.close₁ then q.weight else 0)+(if vs[j]=q.close₂ then q.weight else 0) := by
    intro j
    unfold Flow.singleCapacity
    split_ifs <;> omega
  calc
    _ ≤ ∑ j : Fin vs.length,((if vs[j]=q.close₁ then q.weight else 0)+
      (if vs[j]=q.close₂ then q.weight else 0)) := Finset.sum_le_sum (fun j _ => pointwise j)
    _ = (∑ j : Fin vs.length,if vs[j]=q.close₁ then q.weight else 0)+
      (∑ j : Fin vs.length,if vs[j]=q.close₂ then q.weight else 0) := Finset.sum_add_distrib
    _ ≤ _ := by omega

theorem source_capacity_bound (vs : List Nat) (nodup : vs.Nodup) (qs : List (Request Nat)) (s : Fin vs.length) :
    (∑ j,Capacity.capacity vs qs s j)≤2*(qs.map Request.weight).sum := by
  induction qs with
  | nil => simp [Capacity.capacity,Flow.requestCapacity]
  | cons q qs ih =>
    have bound := single_row_bound vs nodup q vs[s]
    simp only [Capacity.capacity,Capacity.request_capacity_cons,Finset.sum_add_distrib,List.map_cons,List.sum_cons] at ih ⊢
    omega

def inputWord (vs : List Nat) (qs : List (Request Nat)) :=
  encodeWords [Capacity.verticesWord vs,Capacity.requestsWord qs]
def weightBudget (vs : List Nat) (qs : List (Request Nat)) := 2*(inputWord vs qs).length

theorem input_words_length (vs : List Nat) (qs : List (Request Nat)) :
    (Capacity.verticesWord vs).length≤(inputWord vs qs).length ∧
      (Capacity.requestsWord qs).length≤(inputWord vs qs).length := by
  simp only [inputWord,encodeWords_cons,encodeWords_nil,List.length_append,encodeWord_length,List.length_nil]
  omega

theorem weight_bound (vs : List Nat) (qs : List (Request Nat)) :
    2*(qs.map Request.weight).sum≤weightBudget vs qs := by
  have bound := (Capacity.weight_sum_length qs).trans (input_words_length vs qs).2
  unfold weightBudget
  omega

theorem capacity_symmetric (vs : List Nat) (qs : List (Request Nat)) :
    ∀ i j,Capacity.capacity vs qs i j=Capacity.capacity vs qs j i := by
  intro i j
  unfold Capacity.capacity Flow.requestCapacity
  apply congrArg List.sum
  apply List.map_congr_left
  intro q hq
  unfold Flow.singleCapacity
  by_cases h1 : vs[i]=q.close₁ <;> by_cases h2 : vs[i]=q.close₂ <;>
    by_cases h3 : vs[j]=q.close₁ <;> by_cases h4 : vs[j]=q.close₂ <;>
      simp_all [Nat.add_comm]

theorem capacity_bounded (vs : List Nat) (qs : List (Request Nat)) :
    ∀ i j,Capacity.capacity vs qs i j≤weightBudget vs qs := Capacity.capacity_bounded vs qs _ (weight_bound vs qs)

theorem source_bounded (vs : List Nat) (nodup : vs.Nodup) (qs : List (Request Nat)) (s : Fin vs.length) :
    (∑ j,Capacity.capacity vs qs s j)≤weightBudget vs qs :=
  (source_capacity_bound vs nodup qs s).trans (weight_bound vs qs)

end QuartetApprox.MinCut.Word.LocalBounds
