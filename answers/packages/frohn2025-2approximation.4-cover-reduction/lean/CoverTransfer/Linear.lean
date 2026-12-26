module
public import CoverTransfer.Errors
public import CoverTransfer.Layers
@[expose] public noncomputable section
namespace CoverTransfer
open Finset
open scoped Classical

theorem portTest {V E : Type} (H : E → Finset V) (T : Trace V E)
    (h : legal H T) (e : E) :
    conflict H (fun v => firstState (T.word v)) e ≤ toll T e + ∑ v ∈ H e, changes T v := by
  unfold conflict
  split
  · exact Nat.zero_le _
  rename_i fail
  by_contra! b
  have z : toll T e = 0 := by omega
  have q : (∑ v ∈ H e, changes T v) = 0 := by omega
  apply fail
  intro i
  obtain ⟨he,m⟩ := h e i
  have t := single_le_sum (f := changes T) (fun _ _ => Nat.zero_le _) he
  have x : changes T (T.pick e i) = 0 := by omega
  refine ⟨_,he,(along _ _ _ x m).trans ?_⟩
  unfold toll at z
  have size : path (T.start e i) (T.route e i) i = 0 := by cases i <;> omega
  by_contra d
  have p := paid _ _ (T.route e i) d
  omega

theorem degreeBound {V E : Type} [Fintype V] [Fintype E] (H : E → Finset V)
    (w : V → ℕ) (B : ℕ) (cap : ∀ v, incidence H v ≤ B) :
    (∑ e, ∑ v ∈ H e, w v) ≤ B * ∑ v, w v := by
  have row (e : E) : (∑ v ∈ H e, w v) =
      ∑ v, (if v ∈ H e then 1 else 0) * w v := by
    simp [ite_mul]
  simp_rw [row]
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro v _
  rw [← sum_mul]
  exact Nat.mul_le_mul_right _ (cap v)

theorem chargeErrors {V E : Type} [Fintype V] [Fintype E] (H : E → Finset V)
    (T : Trace V E) (h : legal H T) (B : ℕ) (pos : 1 ≤ B)
    (cap : ∀ v, incidence H v ≤ B) :
    losses H (fun v => firstState (T.word v)) ≤ B * layer T := by
  have a := sum_le_sum (s := univ) fun e _ => portTest H T h e
  rw [sum_add_distrib] at a
  have b := degreeBound H (changes T) B cap
  unfold layer
  rw [mul_add,add_comm]
  exact a.trans (Nat.add_le_add (Nat.le_mul_of_pos_left _ pos) b)

theorem linearGap {V E : Type} [Fintype V] [Fintype E] (H : E → Finset V)
    (T : Trace V E) (h : legal H T) (B : ℕ) (pos : 1 ≤ B)
    (cap : ∀ v, incidence H v ≤ B) (γ : ℝ) (positive : 0 ≤ γ)
    (far : ∀ f, γ * Fintype.card E ≤ (losses H f : ℝ))
    (N s : ℕ) (size : N ≤ 24 * Fintype.card E) (cost : 1 + layer T ≤ s) :
    γ * N ≤ 24 * (B:ℝ) * (s-1) := by
  have a := chargeErrors H T h B pos cap
  have d : (losses H (fun v => firstState (T.word v)):ℝ) ≤ (B:ℝ)*layer T :=
    by exact_mod_cast a
  have b : (N:ℝ) ≤ 24 * Fintype.card E := by exact_mod_cast size
  have c : (layer T : ℝ) + 1 ≤ s := by exact_mod_cast (show layer T + 1 ≤ s by omega)
  have x := (far _).trans d
  linarith only [x,mul_le_mul_of_nonneg_left b positive,
    mul_le_mul_of_nonneg_left c (Nat.cast_nonneg (α := ℝ) B)]

end CoverTransfer
