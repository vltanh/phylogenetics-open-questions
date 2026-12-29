module

public import InheritanceMoments.EngineDefs
public import InheritanceMoments.Joint
public import InheritanceMoments.Epoch

@[expose] public section
namespace InheritanceMoments

noncomputable section

open MeasureTheory ProbabilityTheory

theorem atom_product {I : Type*} [Fintype I] (p : I → unitInterval) (a b : Atom I) :
    atomValue p (joinAtom a b) = atomValue p a * atomValue p b := by
  simp only [atomValue, joinAtom, neg_add, Real.exp_add, ← monomial_add]
  ring

theorem route_action {I S : Type*} [Fintype I] (p : I → unitInterval)
    (choices : S → List ((I → ℕ) × (I → ℕ) × S)) (v : S → ℝ) (s : S) :
    act p (routingLayer choices) v s =
      ((choices s).map fun e => monomial e.1 e.2.1 p * v e.2.2).sum := by
  simp [act, routingLayer, atomValue, Function.comp_def]

theorem read_merge {S : Type*} (L r : ℝ) (v : S → ℝ) (a : Wave S) :
    (liftWave L r a).map (readWave v) = liftMode L r (readWave v a) := by
  simp [liftWave, liftMode, readWave]
  ring

theorem read_waves {S : Type*} (E : Epoch S) (v : S → ℝ) (n : ℕ) (s : S) :
    (waves E n s).map (readWave v) = spectrum {E with boundary := v} n s := by
  induction n generalizing s with
  | zero => simp [waves, spectrum, readWave]
  | succ n ih =>
    rw [waves, List.map_cons, spectrum]
    congr 1
    · simp [readWave]
    · simp only [List.map_flatMap, read_merge]
      simp_rw [← ih]
      simp only [List.flatMap_map]

theorem time_action {I S : Type*} [Fintype I] (p : I → unitInterval) (E : Epoch S)
    (h : descending E) (n : ℕ) (t : ℝ) (v : S → ℝ) (s : S) :
    act p (timeLayer I E n t) v s = firstMerger {E with boundary := v} n s t := by
  rw [← spectrum_exact _ (show descending {E with boundary := v} from h), ← read_waves]
  simp only [act, timeLayer, atomValue, evaluate, List.map_map, Function.comp_def,
    readWave, monomial, Pi.zero_apply, pow_zero, Finset.prod_const_one,
    mul_one, neg_mul]
  congr 1
  apply List.map_congr_left
  intro a _
  ring

theorem extend_value {I S : Type*} [Fintype I] (p : I → unitInterval)
    (out : S → List (Atom I)) (l : List (Atom I × S)) :
    ((l.flatMap fun a => (out a.2).map (joinAtom a.1)).map (atomValue p)).sum =
      (l.map fun a => atomValue p a.1 * ((out a.2).map (atomValue p)).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih]
    simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def, atom_product,
      List.sum_map_mul_left]

theorem run_exact {I S : Type*} [Fintype I] (p : I → unitInterval)
    (ls : List (Layer I S)) (root : S → ℝ) (s : S) :
    ((compileLayers ls root s).map (atomValue p)).sum = runLayers p ls root s := by
  induction ls generalizing s with
  | nil => simp [compileLayers, runLayers, atomValue, monomial]
  | cons layer ls ih =>
    change (((extendLayer layer (compileLayers ls root) s).map (atomValue p))).sum =
      act p layer (runLayers p ls root) s
    rw [extendLayer, extend_value]
    simp only [act, ih]

theorem layer_expansion {I S : Type*} [Fintype I] (p : I → unitInterval)
    (ls : List (Layer I S)) (root : S → ℝ) (s : S) :
    let terms := compileLayers ls root s
    runLayers p ls root s = expansion (fun i => (terms.get i).left)
      (fun i => (terms.get i).right) (fun i => (terms.get i).coeff)
      (fun i => (terms.get i).exposure) p := by
  dsimp only
  rw [← run_exact]
  conv_lhs => rw [← List.ofFn_get (compileLayers ls root s), List.map_ofFn, List.sum_ofFn]
  rfl

theorem msci_average {I S : Type*} [Fintype I] (μ : JointLaw I)
    (ls : List (Layer I S)) (root : S → ℝ) (s : S) (j : I → ℕ) :
    let terms := compileLayers ls root s
    (∫ p, runLayers p ls root s * monomial j 0 p ∂(μ : Measure (I → unitInterval))) =
      ∑ i, (terms.get i).coeff * Real.exp (-(terms.get i).exposure) *
        jointMoment μ ((terms.get i).left + j) (terms.get i).right := by
  dsimp only
  simp_rw [layer_expansion]
  exact average_expansion μ _ _ _ _ j

end

end InheritanceMoments
