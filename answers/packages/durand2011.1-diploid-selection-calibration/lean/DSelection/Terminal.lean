module

public import DSelection.Process

@[expose] public section
namespace DSelection
open Finset

theorem any_joint_laws {S : Type*} [Fintype S] (p q : S → ℝ)
    (hp : Law p) (hq : Law q) :
    ∃ b w t : S → ℝ, Law b ∧ (∀ x, 0 ≤ w x) ∧ (∀ x, 0 ≤ t x) ∧ avg b w = 1 ∧
      avg b t = 1 ∧ reweight b w = p ∧ reweight b t = q := by
  let b (x) := (p x + q x) * (1/2:ℝ)
  have hb : Law b := by
    refine ⟨fun x => mul_nonneg (add_nonneg (hp.1 x) (hq.1 x)) (by norm_num),?_⟩
    simp only [b, ← sum_mul,sum_add_distrib,hp.2,hq.2]
    norm_num
  have support (x) : b x = 0 → p x = 0 ∧ q x = 0 := by
    unfold b
    intro h
    constructor <;> linarith [hp.1 x,hq.1 x]
  obtain ⟨a,b',c⟩ := general_reweight b p hb hp (fun x h => (support x h).1)
  obtain ⟨d,e,f⟩ := general_reweight b q hb hq (fun x h => (support x h).2)
  exact ⟨b,_,_,hb,a,d,b',e,c,f⟩

theorem centered_comparison {S : Type*} [Fintype S] (p q u v : S → ℝ)
    (a : 0 < avg p v) (b : 0 < avg q v) :
    avg q u / avg q v - avg p u / avg p v =
      (∑ x, ∑ y, p x * q y * (u y * v x - u x * v y)) / (avg p v * avg q v) := by
  have h : (∑ x, ∑ y, p x * q y * (u y * v x - u x * v y)) =
      avg p v * avg q u - avg p u * avg q v := by
    simp only [avg, sum_mul, mul_sum, ← sum_sub_distrib]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    ring
  rw [h]
  field_simp

theorem terminal_response {S : Type*} [Fintype S] (p q : S → ℝ)
    (C : S → PatternCounts) (f : ℝ → ℝ)
    (a : 0 < avg p (observed ∘ C)) (b : 0 < avg q (observed ∘ C)) :
    conditional q C f - conditional p C f =
      (∑ x, ∑ y, p x * q y * observed (C x) * observed (C y) *
        (f (ratioPayoff (C y)) - f (ratioPayoff (C x)))) /
        (avg p (observed ∘ C) * avg q (observed ∘ C)) := by
  rw [conditional,conditional,centered_comparison _ _ _ _ a b]
  congr 1
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  simp only [Function.comp_apply,report]
  ring

theorem conditioning_response {S : Type*} [Fintype S] (ss : List (Stage S))
    (ok : ∀ s ∈ ss, s.valid) (C : S → PatternCounts) (f : ℝ → ℝ)
    (x : S) (a : 0 < value false ss (observed ∘ C) x)
    (b : 0 < value true ss (observed ∘ C) x) :
    let r := ratio false ss (report f ∘ C) (observed ∘ C) x
    ratio true ss (report f ∘ C) (observed ∘ C) x - r =
      response ss (fun y => observed (C y) * (f (ratioPayoff (C y)) - r)) x /
        value true ss (observed ∘ C) x := by
  intro r
  have h : (fun y => observed (C y) * (f (ratioPayoff (C y)) - r)) =
      (fun y => (report f ∘ C) y - r * (observed ∘ C) y) := by
    funext y
    simp only [Function.comp_apply,report]
    ring
  rw [h]
  exact ratio_response ss ok _ _ _ a b

end DSelection
