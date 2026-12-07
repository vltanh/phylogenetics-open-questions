module
public import WeightedFit.Defs
@[expose] public section
namespace WeightedFit
open scoped BigOperators

/-- Equation (1) of Avni, Cohen and Snir on an additive quartet. The two
larger four-point sums are equal, and the smaller sum is the pendant sum. -/
theorem avni_weight_of_additive (internal pendant : ℝ) :
    ((pendant + 2 * internal) - pendant) /
      (Real.exp ((pendant + 2 * internal) - (pendant + 2 * internal)) *
        (pendant + 2 * internal)) =
    2 * internal / (pendant + 2 * internal) := by
  rw [sub_self, Real.exp_zero, one_mul]
  congr 1
  ring

lemma ratio_eq_iff (i p j q : ℝ) (hi : 0 < i) (hp : 0 < p)
    (hj : 0 < j) (hq : 0 < q) :
    2*i/(p+2*i) = 2*j/(q+2*j) ↔ i*q = j*p := by
  rw [div_eq_div_iff (by positivity : p+2*i ≠ 0) (by positivity : q+2*j ≠ 0)]
  constructor <;> intro h <;> nlinarith

lemma catI_pos {l : Six} (h : Positive l) (q : Fin 15) : 0 < catI l q := by
  have h6 := h 6; have h7 := h 7; have h8 := h 8
  fin_cases q <;> simp [catI] <;> positivity

lemma catP_pos {l : Six} (h : Positive l) (q : Fin 15) : 0 < catP l q := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  have h4 := h 4; have h5 := h 5; have h6 := h 6; have h7 := h 7; have h8 := h 8
  fin_cases q <;> simp [catP] <;> positivity

lemma balI_pos {l : Six} (h : Positive l) (q : Fin 15) : 0 < balI l q := by
  have h6 := h 6; have h7 := h 7; have h8 := h 8
  fin_cases q <;> simp [balI] <;> positivity

lemma balP_pos {l : Six} (h : Positive l) (q : Fin 15) : 0 < balP l q := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  have h4 := h 4; have h5 := h 5; have h6 := h 6; have h7 := h 7; have h8 := h 8
  fin_cases q <;> simp [balP] <;> positivity

lemma catSame_iff {l m : Six} (hl : Positive l) (hm : Positive m) :
    catSame l m ↔ ∀ q, catWeight l q = catWeight m q := by
  constructor
  · intro h q
    exact (ratio_eq_iff _ _ _ _ (catI_pos hl q) (catP_pos hl q)
      (catI_pos hm q) (catP_pos hm q)).2 (h q)
  · intro h q
    exact (ratio_eq_iff _ _ _ _ (catI_pos hl q) (catP_pos hl q)
      (catI_pos hm q) (catP_pos hm q)).1 (h q)

lemma catI_submul (l m : Six) (r : ℝ) (q : Fin 15) :
    catI (fun i => m i-r*l i) q = catI m q-r*catI l q := by
  fin_cases q <;> simp [catI] <;> ring
lemma catP_submul (l m : Six) (r : ℝ) (q : Fin 15) :
    catP (fun i => m i-r*l i) q = catP m q-r*catP l q := by
  fin_cases q <;> simp [catP] <;> ring
lemma balI_submul (l m : Six) (r : ℝ) (q : Fin 15) :
    balI (fun i => m i-r*l i) q = balI m q-r*balI l q := by
  fin_cases q <;> simp [balI] <;> ring
lemma balP_submul (l m : Six) (r : ℝ) (q : Fin 15) :
    balP (fun i => m i-r*l i) q = balP m q-r*balP l q := by
  fin_cases q <;> simp [balP] <;> ring

lemma catSame_submul {l m : Six} (h : catSame l m) (r : ℝ) :
    catSame l (fun i => m i-r*l i) := by
  intro q
  rw [catI_submul, catP_submul]
  nlinarith [h q]
lemma balSame_submul {l m : Six} (h : balSame l m) (r : ℝ) :
    balSame l (fun i => m i-r*l i) := by
  intro q
  rw [balI_submul, balP_submul]
  nlinarith [h q]

lemma scalar_mul_zero {a b : ℝ} (h : a*b=0) (ha : a ≠ 0) : b=0 :=
  (mul_eq_zero.mp h).resolve_left ha

lemma weightedFit_self {Q : Type*} [Fintype Q] (a : Q → Fin 3) (u : Q → ℝ)
    (h : (∑ q, 2*(u q)^2) ≠ 0) : weightedFit a a u u = 1 := by
  unfold weightedFit
  have hn : (∑ q, (if a q = a q then (2:ℝ) else -1)*u q*u q) =
      ∑ q, 2*(u q)^2 := by
    apply Finset.sum_congr rfl
    intro q hq
    simp
    ring
  have hd : (∑ q, ((u q)^2+(u q)^2)) = ∑ q, 2*(u q)^2 := by
    apply Finset.sum_congr rfl
    intro q hq
    ring
  rw [hn, hd, div_self h]

end WeightedFit
