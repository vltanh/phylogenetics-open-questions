module

public import SplitTest.SplitDefs

@[expose] public section

noncomputable section
namespace SplitTest
open Finset
open scoped Classical BigOperators

variable {T I : Type} {S : I → T → Bool} {q : I → ℝ} {a b c d : T} {i : I}

theorem Groups.reverse_last (h : Groups (S i) a b c d) : Groups (S i) a b d c :=
  ⟨h.1,h.2.1.symm,fun eq => h.2.2 (eq.trans h.2.1.symm)⟩

theorem channel_order (s : T → Bool) {z : ℝ} (h : z ∈ Set.Icc 0 1)
    (absent : z < 1 → ¬Groups s a b c d) :
    channel s z a b c d ≤ channel s z a c b d := by
  have l := h.1
  have r := h.2
  unfold Groups at absent
  unfold channel cutFactor
  cases h₀ : s a <;> cases h₁ : s b <;> cases h₂ : s c <;> cases h₃ : s d <;>
    simp [h₀,h₁,h₂,h₃] at absent ⊢ <;> nlinarith

theorem channel_gain (s : T → Bool) (z : ℝ) (h : Groups s a c b d) :
    channel s z a b c d = z^2 * channel s z a c b d := by
  unfold channel cutFactor
  rw [← h.1,← h.2.1]
  simp [h.2.2,sq]

theorem cut_range (s : T → Bool) {z : ℝ} (h : z ∈ Set.Icc 0 1) (a b : T) :
    cutFactor s z a b ∈ Set.Icc 0 1 := by
  unfold cutFactor
  split
  · exact ⟨zero_le_one,le_rfl⟩
  · exact h

theorem channel_nonneg (s : T → Bool) {z : ℝ} (h : z ∈ Set.Icc 0 1) (a b c d : T) :
    0 ≤ channel s z a b c d :=
  mul_nonneg (cut_range s h a b).1 (cut_range s h c d).1

variable [Fintype I]

theorem unit_signal (h : Regular q) (S : I → T → Bool) : UnitTable (signal S q) := by
  intro i j
  exact ⟨prod_nonneg (fun x _ => (cut_range (S x) (h x) i j).1),
    prod_le_one₀ (fun x _ => (cut_range (S x) (h x) i j).1)
      (fun x _ => (cut_range (S x) (h x) i j).2)⟩

theorem signal_order (h : Regular q)
    (absent : ∀ i, q i < 1 → ¬Groups (S i) a b c d) :
    signal S q a b * signal S q c d ≤ signal S q a c * signal S q b d := by
  unfold signal
  rw [← prod_mul_distrib,← prod_mul_distrib]
  exact prod_le_prod₀ (fun i _ => channel_nonneg _ (h i) _ _ _ _)
    (fun i _ => channel_order _ (h i) (absent i))

theorem signal_gain (h : Regular q) (hit : Groups (S i) a c b d)
    (absent : ∀ k, q k < 1 → ¬Groups (S k) a b c d) :
    signal S q a b * signal S q c d ≤ q i ^ 2 * (signal S q a c * signal S q b d) := by
  unfold signal
  rw [← prod_mul_distrib,← prod_mul_distrib]
  change (∏ k, channel (S k) (q k) a b c d) ≤ q i ^ 2 * ∏ k, channel (S k) (q k) a c b d
  rw [← mul_prod_erase _ _ (mem_univ i),channel_gain _ _ hit,
    ← mul_prod_erase _ (fun k => channel (S k) (q k) a c b d) (mem_univ i),mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left
      (prod_le_prod₀ (fun k _ => channel_nonneg _ (h k) _ _ _ _)
        (fun k _ => channel_order _ (h k) (absent k)))
      (channel_nonneg _ (h i) _ _ _ _)) (sq_nonneg _)

theorem signal_symm (S : I → T → Bool) (q : I → ℝ) (a b : T) :
    signal S q a b = signal S q b a := by simp [signal,cutFactor,eq_comm]

end SplitTest
