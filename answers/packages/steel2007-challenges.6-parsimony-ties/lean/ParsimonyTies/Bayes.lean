module
public import ParsimonyTies.Prior
@[expose] public noncomputable section
namespace ParsimonyTies
open scoped Classical
open Finset

variable {n r k : ℕ}

variable {C : Finset (Graph n)} {D F : Rule n r k}

theorem stochastic.live (h : stochastic C D) (x : DataSet n r k) : C.Nonempty := by
  by_contra e
  have := h.2.2 x
  simp [not_nonempty_iff_eq_empty.mp e] at this

theorem stochastic.other (h : stochastic C D) (x : DataSet n r k)
    (T : Graph n) (ht : T ∈ C) (d : D x T = 1)
    (U : Graph n) (hu : U ∈ C) (ne : U ≠ T) : D x U = 0 := by
  have z : ∑ V ∈ C.erase T, D x V = 0 := by
    have e := add_sum_erase C (D x) ht
    rw [h.2.2,d] at e
    linarith
  exact (sum_eq_zero_iff_of_nonneg (fun V _ => h.1 x V)).mp z U (mem_erase.mpr ⟨ne,hu⟩)

theorem best (h : stochastic C D) (x : DataSet n r k) (v : Graph n → ℝ)
    (T : Graph n) (ht : T ∈ C) (d : D x T = 1) : value C D x v = v T := by
  unfold value
  rw [sum_eq_single T,d,mul_one]
  · exact fun U hu ne => by rw [h.other x T ht d U hu ne,mul_zero]
  exact fun e => (e ht).elim

theorem unique_best (h : stochastic C D) (g : stochastic C F) (x : DataSet n r k)
    (v : Graph n → ℝ) (T : Graph n) (ht : T ∈ C) (d : D x T = 1)
    (top : ∀ U ∈ C, U ≠ T → v U < v T) :
    value C F x v ≤ value C D x v ∧ (value C F x v = value C D x v → F x = D x) := by
  have bound (U) (hu : U ∈ C) : v U * F x U ≤ v T * F x U := by
    by_cases e : U = T
    · rw [e]
    exact mul_le_mul_of_nonneg_right (top U hu e).le (g.1 x U)
  have eq : value C D x v = ∑ U ∈ C, v T * F x U := by
    rw [← mul_sum,g.2.2,mul_one,best h x v T ht d]
  rw [eq]
  refine ⟨sum_le_sum bound,fun same => ?_⟩
  have z (U) (hu : U ∈ C) (ne : U ≠ T) : F x U = 0 := by
    by_contra e
    exact (mul_lt_mul_of_pos_right (top U hu ne) (lt_of_le_of_ne (g.1 x U) (Ne.symm e))).ne
      ((sum_eq_sum_iff_of_le bound).mp same U hu)
  funext U
  by_cases hu : U ∈ C
  · by_cases e : U = T
    · subst U
      have v1 := g.2.2 x
      rwa [sum_eq_single T z (fun a => (a ht).elim),← d] at v1
    rw [z U hu e,h.other x T ht d U hu e]
  rw [h.2.1 x U hu,g.2.1 x U hu]

theorem unique_Bayes (h : stochastic C D) (w : Graph n → ℝ) (hw : ∀ T ∈ C, 0 ≤ w T)
    (p : Parameters n) (hp : ∀ T ∈ C, legal r T p)
    (opt : ∀ x, ∃ T ∈ C, D x T = 1 ∧ ∀ U ∈ C, U ≠ T →
      w U * likelihood U p x < w T * likelihood T p x)
    (g : stochastic C F)
    (dom : ∀ T ∈ C, ∀ q, legal r T q → correct D T q ≤ correct F T q) :
    F = D := by
  let v (x : DataSet n r k) (T : Graph n) := w T * likelihood T p x
  have key (x) : value C F x (v x) ≤ value C D x (v x) ∧
      (value C F x (v x) = value C D x (v x) → F x = D x) := by
    obtain ⟨T,ht,eq,win⟩ := opt x
    exact unique_best h g x (v x) _ ht eq win
  have rev : (∑ x, value C D x (v x)) ≤ ∑ x, value C F x (v x) := by
    unfold value
    rw [sum_comm,sum_comm (s := univ)]
    refine sum_le_sum fun T ht => ?_
    simp only [v,mul_assoc,← mul_sum]
    exact mul_le_mul_of_nonneg_left (dom T ht p (hp T ht)) (hw T ht)
  have le := fun x (_ : x ∈ univ) => (key x).1
  funext x
  exact (key x).2 ((sum_eq_sum_iff_of_le le).mp (le_antisymm (sum_le_sum le) rev) x (mem_univ _))

end ParsimonyTies
