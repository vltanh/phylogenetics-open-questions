module
public import NeighbourWalk.Markov
public noncomputable section
namespace NeighbourWalk
open Set Filter
open scoped BigOperators Topology

theorem graph_parameters :
    (∀ i j : V,(∑ k : V,if rook i k ∧ rook k j then 1 else 0)=(if i=j then 6 else 2 : ℕ)) ∧
    (∀ i j : V,(∑ k : V,if shrikhande i k ∧ shrikhande k j then 1 else 0)=(if i=j then 6 else 2 : ℕ)) := by
  unfold rook shrikhande
  decide +kernel

/-- The three relations are equality, adjacency, and distinct nonadjacency. -/
private def graphClass (isRook : Bool) (i j : V) : Fin 3 :=
  if i = j then 0 else if (if isRook then decide (rook i j) else decide (shrikhande i j)) then 1 else 2

private def classRepresentative : Fin 3 → V := ![(0,0),(1,0),(1,2)]

private def graphRowCount : Fin 3 → ℕ := ![1,6,9]

private def graphStepCount (c : Fin 3) (p : Fin 3 × Fin 3) : ℕ :=
  (Finset.univ.filter fun j : V =>
    (graphClass true (0,0) j, graphClass true j (classRepresentative c)) = p).card

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem graphRowCounts :
    ∀ (b : Bool) (i : V) (c : Fin 3),
      (Finset.univ.filter fun j : V => graphClass b i j = c).card = graphRowCount c := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem graphStepCounts :
    ∀ (b : Bool) (i k : V) (p : Fin 3 × Fin 3),
      (Finset.univ.filter fun j : V => (graphClass b i j, graphClass b j k) = p).card =
      graphStepCount (graphClass b i k) p := by
  decide +kernel

private def shrikhandeTriangle (i j k : V) : Bool :=
  decide (shrikhande (0,0) i) && decide (shrikhande (0,0) j) &&
    decide (shrikhande (0,0) k) && decide (shrikhande i j) &&
    decide (shrikhande i k) && decide (shrikhande j k)

set_option maxRecDepth 4096 in
private theorem shrikhande_no_three_neighbors :
    ∀ i j k : V, shrikhande (0,0) i → shrikhande (0,0) j → shrikhande (0,0) k →
      shrikhande i j → shrikhande i k → ¬shrikhande j k := by
  have check : ∀ i j k : V, shrikhandeTriangle i j k = false := by
    decide +kernel
  intro i j k hi hj hk hij hik hjk
  have h := check i j k
  simp [shrikhandeTriangle, hi, hj, hk, hij, hik, hjk] at h

private theorem graph_noniso :
    ¬∃ e : V ≃ V, ∀ i j, rook i j ↔ shrikhande (e i) (e j) := by
  rintro ⟨e, he⟩
  let o : V := (0,0)
  let a : V := (0,1)
  let b : V := (0,2)
  let c : V := (0,3)
  have translate (i j : V) :
      shrikhande (i-e o) (j-e o) ↔ shrikhande i j := by
    change (j-e o) - (i-e o) ∈ _ ↔ j-i ∈ _
    rw [show (j-e o) - (i-e o) = j-i by abel]
  have h (i j : V) (hr : rook i j) := (translate _ _).mpr ((he i j).mp hr)
  have ho : e o - e o = (0,0) := sub_self (e o)
  apply shrikhande_no_three_neighbors (e a-e o) (e b-e o) (e c-e o)
  · rw [← ho]
    exact h o a (by decide)
  · rw [← ho]
    exact h o b (by decide)
  · rw [← ho]
    exact h o c (by decide)
  · exact h a b (by decide)
  · exact h a c (by decide)
  · exact h b c (by decide)

private theorem sum_class {I C : Type*} [Fintype I] [Fintype C] [DecidableEq C]
    (classify : I → C) (f : C → ℝ) :
    (∑ i, f (classify i)) = ∑ c, ((Finset.univ.filter (fun i => classify i = c)).card:ℝ) * f c := by
  rw [← Finset.sum_fiberwise_of_maps_to' (t := Finset.univ)
    (fun i _ => Finset.mem_univ (classify i)) f]
  exact Finset.sum_congr rfl (fun c _ => by simp)

private def selectedGraph (b : Bool) : M 16 :=
  if b then relabel rook else relabel shrikhande

private def matrixClass (b : Bool) (i j : Fin 16) : Fin 3 :=
  graphClass b (vertexIndex i) (vertexIndex j)

private def jumpProfile (c : Fin 3) : ℝ := if c = 1 then 1/6 else 0

private theorem selected_entry (b : Bool) (i j : Fin 16) :
    selectedGraph b i j = jumpProfile (matrixClass b i j) := by
  unfold selectedGraph jumpProfile matrixClass graphClass relabel graphMatrix
  by_cases hij : vertexIndex i = vertexIndex j
  · have shrSelf : ∀ v : V, ¬shrikhande v v := by decide +kernel
    cases b <;> simp [hij, rook, shrSelf]
  · cases b
    · by_cases h : shrikhande (vertexIndex i) (vertexIndex j) <;> simp [hij, h]
    · by_cases h : rook (vertexIndex i) (vertexIndex j) <;> simp [hij, h]

private theorem row_class_sum (b : Bool) (i : Fin 16) (f : Fin 3 → ℝ) :
    (∑ j, f (matrixClass b i j)) = ∑ c, (graphRowCount c:ℝ) * f c := by
  unfold matrixClass
  rw [Equiv.sum_comp vertexIndex (fun j => f (graphClass b (vertexIndex i) j)), sum_class]
  simp_rw [graphRowCounts]

private theorem step_class_sum (b : Bool) (i k : Fin 16) (f : Fin 3 × Fin 3 → ℝ) :
    (∑ j, f (matrixClass b i j, matrixClass b j k)) =
      ∑ p, (graphStepCount (matrixClass b i k) p:ℝ) * f p := by
  unfold matrixClass
  rw [Equiv.sum_comp vertexIndex (fun j => f (graphClass b (vertexIndex i) j, graphClass b j (vertexIndex k))),
    sum_class]
  simp_rw [graphStepCounts]

private theorem selected_stochastic (b : Bool) : stochastic (selectedGraph b) := by
  intro i
  constructor
  · intro j
    rw [selected_entry]
    unfold jumpProfile
    split <;> norm_num
  · simp_rw [selected_entry]
    rw [row_class_sum]
    norm_num [Fin.sum_univ_succ, graphRowCount, jumpProfile]

private def powerProfile (n : ℕ) (c : Fin 3) : ℝ :=
  match n with
  | 0 => if c = 0 then 1 else 0
  | n+1 => ∑ p : Fin 3 × Fin 3,
      (graphStepCount c p:ℝ) * (powerProfile n p.1 * jumpProfile p.2)

private theorem selected_power (b : Bool) (n : ℕ) (i j : Fin 16) :
    (selectedGraph b ^ n) i j = powerProfile n (matrixClass b i j) := by
  induction n generalizing i j with
  | zero =>
    have hclass : matrixClass b i j = 0 ↔ i = j := by
      by_cases h : i = j
      · simp [h, matrixClass, graphClass]
      · have he : vertexIndex i ≠ vertexIndex j := fun e => h (vertexIndex.injective e)
        unfold matrixClass graphClass
        simp only [ite_eq_right he, h, iff_false]
        split <;> split <;> norm_num
    simp only [pow_zero, Matrix.one_apply, powerProfile, hclass]
  | succ n ih =>
    simp_rw [pow_succ, Matrix.mul_apply, ih, selected_entry]
    exact step_class_sum b i j (fun p => powerProfile n p.1 * jumpProfile p.2)

private def heatProfile (t : ℝ) (c : Fin 3) : ℝ :=
  ∑' n, poissonTerm t n * powerProfile n c

private theorem selected_heat (b : Bool) (t : ℝ) (i j : Fin 16) :
    heat (selectedGraph b) 1 t i j = heatProfile t (matrixClass b i j) := by
  rw [← (heat_entry_hasSum (selectedGraph b) 1 t i j).tsum_eq]
  simp_rw [one_mul, selected_power]
  rfl

private def profileMatch (t : ℝ) : ℝ :=
  ∑ c, (graphRowCount c:ℝ) * (heatProfile t c)^2

private def profileTriple (T t : ℝ) : ℝ :=
  ∑ c, (graphRowCount c:ℝ) * (heatProfile T c *
    ∑ p : Fin 3 × Fin 3, (graphStepCount c p:ℝ) *
      (heatProfile (T-t) p.1 * (heatProfile t p.2)^2))

private theorem selected_cells (b : Bool) (pi : Root 16) (hp : rootLaw pi)
    (T t : ℝ) (ht : 0 < t) (hT : t < T) :
    walkCells (selectedGraph b) pi 1 T t =
      fromMoments (profileMatch t) (profileMatch T) (profileTriple T t) := by
  let R := selectedGraph b
  let U := heat R 1 (T-t)
  let K := heat R 1 t
  let L := heat R 1 T
  have sem : U*K = L := by dsimp [U,K,L]; rw [heat_add, sub_add_cancel]
  have hU : stochastic U := heat_stochastic R (selected_stochastic b) 1 (T-t)
    (mul_nonneg zero_le_one (sub_nonneg.mpr hT.le))
  have hK : stochastic K := heat_stochastic R (selected_stochastic b) 1 t (mul_nonneg zero_le_one ht.le)
  change cells pi U K L = _
  rw [← sem, all_cells pi U K hp hU hK, sem]
  have sums (v : ℝ) (i : Fin 16) :
      (∑ j, (heat R 1 v i j)^2) = profileMatch v := by
    unfold R profileMatch
    simp_rw [selected_heat]
    exact row_class_sum b i (fun c => (heatProfile v c)^2)
  have hS : sister pi U K = profileMatch t := by
    unfold sister K
    have row (a : Fin 16) : (∑ h, U a h * profileMatch t) = profileMatch t := by
      rw [← Finset.sum_mul, (hU a).2, one_mul]
    simp_rw [sums, row, ← Finset.sum_mul, hp.2, one_mul]
  have hD : cross pi L = profileMatch T := by
    unfold cross L
    simp_rw [sums, ← Finset.sum_mul, hp.2, one_mul]
  have hJ : joint pi U K L = profileTriple T t := by
    have root (a : Fin 16) :
        (∑ h, U a h * ∑ i, L a i * (K h i)^2) = profileTriple T t := by
      unfold profileTriple
      conv_lhs =>
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
      trans ∑ i, L a i * ∑ h, U a h * (K h i)^2
      · simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun h _ => by ring
      · unfold L U K R
        simp_rw [selected_heat]
        have steps (i : Fin 16) :
            (∑ h, heatProfile (T-t) (matrixClass b a h) *
                (heatProfile t (matrixClass b h i))^2) =
              ∑ p : Fin 3 × Fin 3, (graphStepCount (matrixClass b a i) p:ℝ) *
                (heatProfile (T-t) p.1 * (heatProfile t p.2)^2) :=
          step_class_sum b a i (fun p => heatProfile (T-t) p.1 * (heatProfile t p.2)^2)
        simp_rw [steps]
        exact row_class_sum b a (fun c => heatProfile T c *
          ∑ p : Fin 3 × Fin 3, (graphStepCount c p:ℝ) *
            (heatProfile (T-t) p.1 * (heatProfile t p.2)^2))
    unfold joint
    simp_rw [root, ← Finset.sum_mul, hp.2, one_mul]
  rw [hS, hD, hJ]

theorem graph_ambiguity :
    (¬∃ e : V ≃ V, ∀ i j, rook i j ↔ shrikhande (e i) (e j)) ∧
    ∀ pi mu : Root 16,rootLaw pi → rootLaw mu → ∀ T t : ℝ,0<t → t<T →
      walkCells (relabel rook) pi 1 T t=walkCells (relabel shrikhande) mu 1 T t := by
  refine ⟨graph_noniso, ?_⟩
  intro pi mu hp hm T t ht hT
  exact (selected_cells true pi hp T t ht hT).trans (selected_cells false mu hm T t ht hT).symm

end NeighbourWalk
