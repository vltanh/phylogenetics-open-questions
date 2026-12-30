module

public import StickyStar.Missing
public import StickyStar.Exact
public import StickyStar.Sample

@[expose] public section
namespace StickyStar
open Finset
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]

theorem spike_obstruction (t : Frame X) {I C : Type*} [Fintype I]
    (a b : C → X) (distinct : ∀ c, a c ≠ b c)
    (separate : ∀ c d, (a c = a d ∧ b c = b d) ∨ (a c = b d ∧ b c = a d) → c = d)
    (σ : I → C) (missed : ¬ Function.Surjective σ) :
    ¬ isolatedStar (fun i => spike (a (σ i)) (b (σ i)) (-1)) := by
  classical
  unfold Function.Surjective at missed
  push Not at missed
  obtain ⟨e,he⟩ := missed
  intro h
  have trial := h _ (spike_symm (a e) (b e) 1)
    (by rw [(spike_size t _ _ (distinct e) 1 (by norm_num)).1]; norm_num)
  apply (not_le_of_gt trial)
  apply sum_le_sum
  intro i _
  have ne := (mt (separate (σ i) e) (he i))
  rw [spike_loss t _ _ _ _ (distinct e) (distinct (σ i)) _ (by norm_num) le_rfl,
    distance_from_star,(spike_size t _ _ (distinct (σ i)) 1 (by norm_num)).2,
    ite_eq_right (not_or.mp ne).1,ite_eq_right (not_or.mp ne).2]
  norm_num

theorem spike_failure (t : Frame X) {C : Type*} [Fintype C] [Nonempty C] [DecidableEq C]
    (a b : C → X) (distinct : ∀ c, a c ≠ b c)
    (separate : ∀ c d, (a c = a d ∧ b c = b d) ∨ (a c = b d ∧ b c = a d) → c = d)
    (m : ℕ) :
    let L := (Fintype.card C : ℝ)*(1-1/(Fintype.card C : ℝ))^m
    L/(1+L) ≤ risk (fun σ : Fin m → C =>
      ¬ isolatedStar (fun i => spike (a (σ i)) (b (σ i)) (-1))) := by
  have v := vacancy (I := Fin m)
    (fun σ => ¬ isolatedStar (fun i => spike (a (σ i)) (b (σ i)) (-1)))
    (spike_obstruction t a b distinct separate)
  rwa [Fintype.card_fin] at v

end
end StickyStar
