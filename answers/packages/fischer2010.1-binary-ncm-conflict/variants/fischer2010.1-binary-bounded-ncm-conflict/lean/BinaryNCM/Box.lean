module

public import BinaryNCM.Defs

/-! Coordinate affinity reduces continuous-box optimization to vertices. -/

@[expose] public section
namespace BinaryNCM

open scoped BigOperators

/-- Affinity in each coordinate, normalized at zero and one. -/
def CoordinateAffine {ι : Type*} [DecidableEq ι] (f : (ι → ℝ) → ℝ) : Prop :=
  ∀ p i x, f (Function.update p i x) =
    x * f (Function.update p i 1) + (1 - x) * f (Function.update p i 0)

theorem affine_box_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → ℝ) (u M : ℝ) (hu : 0 ≤ u)
    (hf : CoordinateAffine f)
    (hv : ∀ p, (∀ i, p i = 0 ∨ p i = u) → f p ≤ M)
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ u) : f p ≤ M := by
  classical
  have aux : ∀ (S : Finset ι) (q : ι → ℝ),
      (∀ i, 0 ≤ q i ∧ q i ≤ u) →
      (∀ i, i ∉ S → q i = 0 ∨ q i = u) → f q ≤ M := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
        intro q _ hq
        exact hv q (fun i => hq i (by simp))
    | @insert i S hi ih =>
        intro q hq hcorner
        let q0 := Function.update q i 0
        let qu := Function.update q i u
        have hq0 : ∀ j, 0 ≤ q0 j ∧ q0 j ≤ u := by
          intro j
          by_cases hj : j = i
          · subst j
            simp [q0, hu]
          · simpa [q0, hj] using hq j
        have hqu : ∀ j, 0 ≤ qu j ∧ qu j ≤ u := by
          intro j
          by_cases hj : j = i
          · subst j
            simp [qu, hu]
          · simpa [qu, hj] using hq j
        have hc0 : ∀ j, j ∉ S → q0 j = 0 ∨ q0 j = u := by
          intro j hj
          by_cases hji : j = i
          · subst j
            simp [q0]
          · simpa [q0, hji] using hcorner j (by simp [hji, hj])
        have hcu : ∀ j, j ∉ S → qu j = 0 ∨ qu j = u := by
          intro j hj
          by_cases hji : j = i
          · subst j
            simp [qu]
          · simpa [qu, hji] using hcorner j (by simp [hji, hj])
        have hz : f q0 ≤ M := ih q0 hq0 hc0
        have he : f qu ≤ M := ih qu hqu hcu
        have hx := hf q i (q i)
        have hend := hf q i u
        have self : Function.update q i (q i) = q := by
          funext j
          by_cases hj : j = i <;> simp [hj]
        rw [self] at hx
        change f qu = u * f (Function.update q i 1) +
          (1 - u) * f q0 at hend
        change f q = q i * f (Function.update q i 1) +
          (1 - q i) * f q0 at hx
        by_cases hsl : f (Function.update q i 1) ≤ f q0
        · have hn := mul_nonneg (hq i).1 (sub_nonneg.mpr hsl)
          nlinarith
        · have hn := mul_nonneg (sub_nonneg.mpr (hq i).2)
              (sub_nonneg.mpr (le_of_not_ge hsl))
          nlinarith
  exact aux Finset.univ p hp (by simp)

theorem transition_affine (x : ℝ) (a b : Bool) :
    transition x a b = x * transition 1 a b + (1 - x) * transition 0 a b := by
  by_cases h : a = b <;> simp [transition, h]

theorem term_affine (t : Topology) (f : Character) (p : Params)
    (s : Hidden) (i : Fin 7) (x : ℝ) :
    term t f (Function.update p i x) s =
      x * term t f (Function.update p i 1) s +
      (1 - x) * term t f (Function.update p i 0) s := by
  fin_cases i
  · simp only [term, leftRate, rightRate]
    simp [Function.update]
    rw [transition_affine x (bit s 0) (f (tips t 0))]
    ring
  · simp only [term, leftRate, rightRate]
    simp [Function.update]
    rw [transition_affine x (bit s 0) (f (tips t 1))]
    ring
  · simp only [term, leftRate, rightRate]
    simp [Function.update]
    rw [transition_affine x (bit s 1) (f (tips t 2))]
    ring
  · simp only [term, leftRate, rightRate]
    simp [Function.update]
    rw [transition_affine x (bit s 1) (f (tips t 3))]
    ring
  · simp only [term, leftRate, rightRate]
    simp [Function.update]
    rw [transition_affine x (bit s 2) (f (tips t 4))]
    ring
  · cases h : leftActive t
    · simp [term, leftRate, rightRate, h, Function.update] <;> ring
    · simp [term, leftRate, rightRate, h, Function.update]
      rw [transition_affine x (bit s 0) (bit s 2)]
      ring
  · cases h : rightActive t
    · simp [term, leftRate, rightRate, h, Function.update] <;> ring
    · simp [term, leftRate, rightRate, h, Function.update]
      rw [transition_affine x (bit s 1) (bit s 2)]
      ring

theorem probability_affine (t : Topology) (f : Character) :
    CoordinateAffine (probability t f) := by
  intro p i x
  calc
    probability t f (Function.update p i x) = (1 / 2) *
        ∑ s : Hidden, (x * term t f (Function.update p i 1) s +
          (1 - x) * term t f (Function.update p i 0) s) := by
      apply congrArg (fun z : ℝ => (1 / 2) * z)
      apply Finset.sum_congr rfl
      intro s _
      exact term_affine t f p s i x
    _ = x * probability t f (Function.update p i 1) +
        (1 - x) * probability t f (Function.update p i 0) := by
      rw [Finset.sum_add_distrib]
      simp only [probability, ← Finset.mul_sum]
      ring

theorem corners_exhaustive (u : ℝ) (p : Params)
    (h : ∀ i, p i = 0 ∨ p i = u) : ∃ v : Vertex, p = corner u v := by
  classical
  let mask : Fin 7 → Bool := fun i => decide (p i = u)
  let bits : BitVec 7 := (BitVec.ofBoolListLE (List.ofFn mask)).cast (by simp)
  refine ⟨bits.toFin, ?_⟩
  funext i
  have hbit : bits.toFin.val.testBit i.val = mask i := by
    change bits.getLsbD i.val = mask i
    simp only [bits, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
      List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left i.isLt, Option.getD_some]
  rw [corner, hbit]
  by_cases hi : p i = u
  · simp [mask, hi]
  · have hz := (h i).resolve_right hi
    simp [mask, hi, hz]

theorem corner_inBox {u : ℝ} (hu : 0 ≤ u) (v : Vertex) : InBox u (corner u v) := by
  intro i
  simp only [corner]
  split_ifs <;> simp [hu]

theorem corner_probability_le_siteML (u : ℝ) (t : Topology) (f : Character) (v : Vertex) :
    probability t f (corner u v) ≤ siteML u t f := by
  unfold siteML
  exact Finset.le_sup' (fun w : Vertex => probability t f (corner u w)) (Finset.mem_univ v)

/-- Lemma 4: the finite vertex maximum is exactly the continuous-box maximum. -/
theorem continuous_maximum {u : ℝ} (hu : 0 ≤ u) (t : Topology) (f : Character) :
    (∀ p, InBox u p → probability t f p ≤ siteML u t f) ∧
      ∃ p, InBox u p ∧ probability t f p = siteML u t f := by
  constructor
  · intro p hp
    apply affine_box_bound (probability t f) u (siteML u t f) hu (probability_affine t f)
    · intro q hq
      obtain ⟨v, rfl⟩ := corners_exhaustive u q hq
      exact corner_probability_le_siteML u t f v
    · exact hp
  · obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_sup'
      (s := (Finset.univ : Finset Vertex)) Finset.univ_nonempty
      (fun v => probability t f (corner u v))
    exact ⟨corner u v, corner_inBox hu v, hv.symm⟩

theorem transition_nonnegative {p : ℝ} (hp : 0 ≤ p) (h1 : p ≤ 1)
    (x y : Bool) : 0 ≤ transition p x y := by
  unfold transition
  split_ifs <;> linarith

theorem probability_nonnegative {u : ℝ} (hu : 0 ≤ u) (h1 : u ≤ 1)
    (t : Topology) (f : Character) (p : Params) (hp : InBox u p) :
    0 ≤ probability t f p := by
  have hl : 0 ≤ leftRate t p ∧ leftRate t p ≤ u := by
    cases h : leftActive t <;> simp [leftRate, h, hu, hp 5]
  have hr : 0 ≤ rightRate t p ∧ rightRate t p ≤ u := by
    cases h : rightActive t <;> simp [rightRate, h, hu, hp 6]
  apply mul_nonneg (by norm_num)
  apply Finset.sum_nonneg
  intro s _
  have h0 := transition_nonnegative (hp 0).1 ((hp 0).2.trans h1)
    (bit s 0) (f (tips t 0))
  have h1' := transition_nonnegative (hp 1).1 ((hp 1).2.trans h1)
    (bit s 0) (f (tips t 1))
  have h2 := transition_nonnegative (hp 2).1 ((hp 2).2.trans h1)
    (bit s 1) (f (tips t 2))
  have h3 := transition_nonnegative (hp 3).1 ((hp 3).2.trans h1)
    (bit s 1) (f (tips t 3))
  have h4 := transition_nonnegative (hp 4).1 ((hp 4).2.trans h1)
    (bit s 2) (f (tips t 4))
  have h5 := transition_nonnegative hl.1 (hl.2.trans h1) (bit s 0) (bit s 2)
  have h6 := transition_nonnegative hr.1 (hr.2.trans h1) (bit s 1) (bit s 2)
  dsimp only [term]
  positivity

theorem siteML_nonnegative {u : ℝ} (hu : 0 ≤ u) (h1 : u ≤ 1)
    (t : Topology) (f : Character) : 0 ≤ siteML u t f := by
  exact (probability_nonnegative hu h1 t f (corner u 0) (corner_inBox hu 0)).trans
    (corner_probability_le_siteML u t f 0)

/-- Independent edge vectors at every site attain the product of the individual maxima. -/
theorem independent_sites_maximum {ι : Type*} [Fintype ι]
    {u : ℝ} (hu : 0 ≤ u) (h1 : u ≤ 1) (t : Topology) (f : ι → Character) :
    (∀ p : ι → Params, (∀ i, InBox u (p i)) →
      (∏ i, probability t (f i) (p i)) ≤ ∏ i, siteML u t (f i)) ∧
    ∃ p : ι → Params, (∀ i, InBox u (p i)) ∧
      (∏ i, probability t (f i) (p i)) = ∏ i, siteML u t (f i) := by
  classical
  constructor
  · intro p hp
    exact Finset.prod_le_prod₀
      (fun i _ => probability_nonnegative hu h1 t (f i) (p i) (hp i))
      (fun i _ => (continuous_maximum hu t (f i)).1 (p i) (hp i))
  · choose p hp heq using fun i => (continuous_maximum hu t (f i)).2
    exact ⟨p, hp, Finset.prod_congr rfl (fun i _ => heq i)⟩

end BinaryNCM
