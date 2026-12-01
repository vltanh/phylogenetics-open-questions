module
public import StarRefinement.LastColumn
@[expose] public noncomputable section
namespace StarRefinement
open scoped BigOperators

theorem alignment_length (A : Aln α k) (hc : clean A) : A.length ≤ ∑ i, (word A i).length := by
  induction A with
  | nil => simp [word]
  | cons q A ih =>
    have tailClean : clean A := fun r hr => hc r (by simp [hr])
    have tailBound := ih tailClean
    obtain ⟨i,hi⟩ := hc q (by simp)
    have inc : (∑ j, (word A j).length) < ∑ j, (word (q::A) j).length := by
      apply Finset.sum_lt_sum
      · intro j _
        cases eq : q j <;> simp [word,eq]
      · refine ⟨i,Finset.mem_univ _,?_⟩
        cases eq : q i with
        | none => simp [eq] at hi
        | some a => simp [word,eq]
    simp only [List.length_cons]
    omega

theorem alignment_column_member (A : Aln α k) (w : Fin k → List α) (legal : aligns A w)
    (q : Col α k) (hq : q ∈ A) (i : Fin k) : q i ∈ ({none} : Set (Option α)) ∪ some '' {a | a ∈ w i} := by
  cases eq : q i with
  | none => simp [eq]
  | some a =>
    have mem : a ∈ word A i := List.mem_filterMap.mpr ⟨q,hq,eq⟩
    rw [legal.2 i] at mem
    exact Or.inr ⟨a,mem,rfl⟩

theorem alignments_finite (w : Fin k → List α) : {A : Aln α k | aligns A w}.Finite := by
  classical
  let C : Set (Col α k) := Set.univ.pi (fun i => ({none} : Set (Option α)) ∪ some '' {a | a ∈ w i})
  have cf : C.Finite := Set.Finite.pi (fun i => (Set.finite_singleton none).union ((w i).finite_toSet.image some))
  letI : Fintype C := cf.fintype
  let n := ∑ i, (w i).length
  have fs := (List.finite_length_le C n).image (List.map Subtype.val)
  apply fs.subset
  intro A legal
  have mem : ∀ q ∈ A, q ∈ C := by
    intro q hq i _
    exact alignment_column_member A w legal q hq i
  refine ⟨A.attachWith (fun q => q ∈ C) mem,?_,List.attachWith_map_subtype_val mem⟩
  simp only [Set.mem_setOf_eq,List.length_attachWith]
  have bound := alignment_length A legal.1
  simpa only [legal.2] using bound

theorem lookup_prefix (w : List α) (n : ℕ) : (List.range n).filterMap (fun j => w[j]?) = w.take n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.filterMap_append,ih]
    have step := (List.take_add_one (l := w) (i := n)).symm
    cases eq : w[n]? <;> simpa [List.filterMap,eq] using step

theorem alignment_exists (w : Fin k → List α) : ∃ A, aligns A w := by
  classical
  let n := Finset.univ.sup (fun i => (w i).length)
  have bound : ∀ i, (w i).length ≤ n := by
    intro i
    exact Finset.le_sup (f := fun i => (w i).length) (Finset.mem_univ i)
  let A : Aln α k := (List.range n).map (fun j i => (w i)[j]?)
  refine ⟨A,?_,?_⟩
  · intro q hq
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    have hj := List.mem_range.mp hj
    have someRow : ∃ i, j < (w i).length := by
      by_contra neg
      have hn : n ≤ j := Finset.sup_le (fun i _ => by by_contra h; exact neg ⟨i,by omega⟩)
      omega
    obtain ⟨i,hi⟩ := someRow
    exact ⟨i,by simp [List.getElem?_eq_getElem hi]⟩
  · intro i
    change ((List.range n).map (fun j i => (w i)[j]?)).filterMap (fun q => q i) = w i
    rw [List.filterMap_map]
    change (List.range n).filterMap (fun j => (w i)[j]?) = w i
    rw [lookup_prefix,List.take_of_length_le (bound i)]

theorem finite_real_min (S : Set ℝ) (finite : S.Finite) (nonempty : S.Nonempty) : ∃ z, IsLeast S z := by
  classical
  have ne : finite.toFinset.Nonempty := by simpa using nonempty
  refine ⟨finite.toFinset.min' ne,?_,?_⟩
  · simpa using finite.toFinset.min'_mem ne
  · intro z hz
    exact finite.toFinset.min'_le z (by simpa using hz)

theorem optimum_attained (d : Price α) (b : Fin k → Nat) (w : Fin k → List α) :
    ∃ A, aligns A w ∧ cost d b A = optimum d b w ∧
      ∀ B, aligns B w → cost d b A ≤ cost d b B := by
  let S : Set ℝ := {z | ∃ A, aligns A w ∧ cost d b A = z}
  have finite : S.Finite := by
    convert (alignments_finite w).image (cost d b) using 1
    ext z
    simp only [Set.mem_image,Set.mem_setOf_eq]
    rfl
  have nonempty : S.Nonempty := by
    obtain ⟨A,ha⟩ := alignment_exists w
    exact ⟨cost d b A,A,ha,rfl⟩
  obtain ⟨z,least⟩ := finite_real_min S finite nonempty
  obtain ⟨A,ha,score⟩ := least.1
  refine ⟨A,ha,?_,?_⟩
  · exact score.trans least.csInf_eq.symm
  · intro B hb
    rw [score]
    exact least.2 ⟨B,hb,rfl⟩

end StarRefinement
