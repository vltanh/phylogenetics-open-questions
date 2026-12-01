module
public import StarBias.Dominance

@[expose] public section
noncomputable section
namespace StarBias
open scoped BigOperators
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

/-- The action of a leaf permutation on the first cherry.  The score and output
checks below verify this table against the UPGMA definitions. -/
private def relabelFirst : Fin 24 → Fin 6 → Fin 6 := ![
  ![0,1,2,3,4,5],
  ![0,2,1,4,3,5],
  ![1,0,2,3,5,4],
  ![1,2,0,5,3,4],
  ![2,0,1,4,5,3],
  ![2,1,0,5,4,3],
  ![0,3,4,1,2,5],
  ![0,4,3,2,1,5],
  ![3,0,4,1,5,2],
  ![3,4,0,5,1,2],
  ![4,0,3,2,5,1],
  ![4,3,0,5,2,1],
  ![1,3,5,0,2,4],
  ![1,5,3,2,0,4],
  ![3,1,5,0,4,2],
  ![3,5,1,4,0,2],
  ![5,1,3,2,4,0],
  ![5,3,1,4,2,0],
  ![2,4,5,0,1,3],
  ![2,5,4,1,0,3],
  ![4,2,5,0,3,1],
  ![4,5,2,3,0,1],
  ![5,2,4,1,3,0],
  ![5,4,2,3,1,0]]

private def relabelSecond (r : Fin 24) (p : Fin 6) (q : Fin 3) : Fin 3 :=
  if permutation r (Fin.ofNat 4 (split p).2.1) <
      permutation r (Fin.ofNat 4 (split p).2.2) then q
  else (![1,0,2] : Fin 3 → Fin 3) q

private theorem first_bijective : ∀ r : Fin 24, Function.Bijective (relabelFirst r) := by
  decide +kernel

private theorem second_bijective : ∀ r : Fin 24, ∀ p : Fin 6,
    Function.Bijective (relabelSecond r p) := by
  decide +kernel

private def firstSingle (g : Fin 15) (p : Fin 6) : Affine :=
  distanceForm g (split p).1.1 (split p).1.2

private def secondSingle (g : Fin 15) (p : Fin 6) : Fin 3 → Affine :=
  let i := (split p).1.1; let j := (split p).1.2
  let k := (split p).2.1; let l := (split p).2.2
  ![halfForm (addForm (distanceForm g i k) (distanceForm g j k)),
    halfForm (addForm (distanceForm g i l) (distanceForm g j l)), distanceForm g k l]

private theorem secondForm_add (g h : Fin 15) (p : Fin 6) (q : Fin 3) :
    secondForm g h p q = addForm (secondSingle g p q) (secondSingle h p q) := by
  fin_cases q <;> apply Prod.ext <;>
    simp [secondForm, secondSingle, empiricalForm, addForm, halfForm] <;> ring

private theorem relabel_first_single : ∀ r : Fin 24, ∀ g : Fin 15, ∀ p : Fin 6,
    firstSingle (relabelIndex r g) (relabelFirst r p) = firstSingle g p := by
  intro r
  fin_cases r <;> decide +kernel

private theorem relabel_second_single : ∀ r : Fin 24, ∀ g : Fin 15, ∀ p : Fin 6, ∀ q : Fin 3,
    secondSingle (relabelIndex r g) (relabelFirst r p) (relabelSecond r p q) =
      secondSingle g p q := by
  intro r
  fin_cases r <;> decide +kernel

private theorem relabel_output : ∀ r : Fin 24, ∀ p : Fin 6, ∀ q : Fin 3, ∀ s : Fin 2,
    «matches» (relabelFirst r p) (relabelSecond r p q) (relabelIndex r (shapeTarget s)) =
      «matches» p q (shapeTarget s) := by
  intro r
  fin_cases r <;> decide +kernel

private theorem minQ_map {n : ℕ} (e : Fin n ≃ Fin n) (f g : Fin n → ℚ)
    (h : ∀ i, f (e i) = g i) : (minQ g).map e.toEmbedding = minQ f := by
  ext i
  obtain ⟨j, rfl⟩ := e.surjective i
  rw [Finset.mem_map_equiv, e.symm_apply_apply]
  simp only [minQ, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hg k
    obtain ⟨l, rfl⟩ := e.surjective k
    simpa only [h] using hg l
  · intro hf k
    simpa only [h] using hf (e k)

private theorem tieQ_eq_of_relabel {n : ℕ} (e : Fin n ≃ Fin n) (f g : Fin n → ℚ)
    (h : ∀ i, f (e i) = g i) (i : Fin n) : tieQ (minQ f) (e i) = tieQ (minQ g) i := by
  rw [← minQ_map e f g h]
  simp [tieQ]

/-- Permuting the leaves permutes each set of tied minimizing cluster pairs. -/
private theorem relabel_kernel_proof (a : ℚ) (r : Fin 24) (g h : Fin 15) (s : Fin 2) :
    kernelQ a (relabelIndex r g) (relabelIndex r h) (relabelIndex r (shapeTarget s)) =
      kernelQ a g h (shapeTarget s) := by
  let first := Equiv.ofBijective (relabelFirst r) (first_bijective r)
  change (∑ p : Fin 6, _) = (∑ p : Fin 6, _)
  symm
  apply Fintype.sum_equiv first
  intro p
  have hfirst : ∀ i, evalQ (firstForm (relabelIndex r g) (relabelIndex r h) (first i)) a =
      evalQ (firstForm g h i) a := by
    intro i
    change evalQ (addForm (firstSingle (relabelIndex r g) (relabelFirst r i))
      (firstSingle (relabelIndex r h) (relabelFirst r i))) a =
      evalQ (addForm (firstSingle g i) (firstSingle h i)) a
    rw [relabel_first_single, relabel_first_single]
  rw [tieQ_eq_of_relabel first _ _ hfirst p]
  congr 1
  let second := Equiv.ofBijective (relabelSecond r p) (second_bijective r p)
  apply Fintype.sum_equiv second
  intro q
  have hsecond : ∀ i, evalQ (secondForm (relabelIndex r g) (relabelIndex r h) (first p) (second i)) a =
      evalQ (secondForm g h p i) a := by
    intro i
    change evalQ (secondForm (relabelIndex r g) (relabelIndex r h)
      (relabelFirst r p) (relabelSecond r p i)) a = evalQ (secondForm g h p i) a
    rw [secondForm_add, secondForm_add, relabel_second_single, relabel_second_single]
  rw [tieQ_eq_of_relabel second _ _ hsecond q]
  change _ * (if «matches» p q (shapeTarget s) then 1 else 0) =
    _ * (if «matches» (relabelFirst r p) (relabelSecond r p q)
      (relabelIndex r (shapeTarget s)) then 1 else 0)
  rw [relabel_output]

/-- Completeness of the finite leaf-permutation catalogue. -/
theorem permutations_complete : ∀ f : Fin 4 → Fin 4, Function.Bijective f →
    ∃ p : Fin 24, permutation p = f := by
  decide +kernel

theorem relabel_topologies : ∀ p : Fin 24, Function.Bijective (relabelIndex p) ∧
    ∀ g : Fin 15, properClades (relabelTree p (quartet g)) =
      properClades (quartet (relabelIndex p g)) := by
  intro p
  fin_cases p <;> decide +kernel

/-- Leaf relabeling preserves the UPGMA output probability. -/
theorem relabel_kernel : ∀ p : Fin 24, ∀ c : Fin 7, ∀ g h : Fin 15, ∀ s : Fin 2,
    kernelQ (representative c) (relabelIndex p g) (relabelIndex p h)
      (relabelIndex p (shapeTarget s)) = kernelQ (representative c) g h (shapeTarget s) := by
  intro p c g h s
  exact relabel_kernel_proof (representative c) p g h s

/-- All risk and dominance results transport to every labeling of either shape. -/
theorem relabeled_inference (p : Fin 24) (c : Fin 7) (law : Fin 15 → ℝ) (s : Fin 2) :
    renamedSuccess p c law s = success c law (shapeTarget s) := by
  simp only [renamedSuccess,success,relabel_kernel]

end StarBias
