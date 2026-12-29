module

public import JointGall.NetworkDefs

set_option autoImplicit false

@[expose] public section

namespace JointGallProof

open JointGallDraft
open Finset

lemma convex_unit {p x y : ℝ}
    (hp : p ∈ Set.Icc (0:ℝ) 1) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1) :
    p*x + (1-p)*y ∈ Set.Icc (0:ℝ) 1 := by
  have q := sub_nonneg.mpr hp.2
  exact ⟨add_nonneg (mul_nonneg hp.1 hx.1) (mul_nonneg q hy.1),
    by linarith only [mul_le_mul_of_nonneg_left hx.2 hp.1,
      mul_le_mul_of_nonneg_left hy.2 q]⟩

lemma routed_unit {E : Type*} (q : E → ℝ) (hq : ∀ e, q e ∈ Set.Icc (0:ℝ) 1)
    (u : Fin 3) (es : List (Encounter E)) :
    routed q u es ∈ Set.Icc (0:ℝ) 1 := by
  induction es with
  | nil => norm_num [routed]
  | cons a es ih =>
    cases a with
    | pair e v =>
      rw [routed, nextProb, add_comm]
      exact convex_unit (hq e) ih (by split <;> norm_num)
    | triple e =>
      have hp : q e ^ 3 ∈ Set.Icc (0:ℝ) 1 :=
        ⟨pow_nonneg (hq e).1 _, pow_le_one₀ (hq e).1 (hq e).2⟩
      rw [routed, nextProb, add_comm, div_eq_mul_one_div]
      exact convex_unit hp ih (by norm_num)

lemma routed_sum {E : Type*} (q : E → ℝ) (es : List (Encounter E)) :
    ∑ u, routed q u es = 1 := by
  induction es with
  | nil => norm_num [routed]
  | cons a es ih =>
    cases a with
    | pair e v =>
      simp only [routed, nextProb, sum_add_distrib, ← mul_sum, ih]
      simp
    | triple e =>
      simp only [routed,nextProb,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
        nsmul_eq_mul, ← mul_sum,ih]
      norm_num
      ring

lemma average_unit {I : Type*} (p : I → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1)
    (coins : List I) (f : List Bool → ℝ) (hf : ∀ b, f b ∈ Set.Icc (0:ℝ) 1) :
    average p coins f ∈ Set.Icc (0:ℝ) 1 := by
  induction coins generalizing f with
  | nil => exact hf []
  | cons i l ih =>
    exact convex_unit (hp i) (ih _ (fun b => hf (true :: b))) (ih _ (fun b => hf (false :: b)))

lemma average_sum {I : Type*} (p : I → ℝ) (coins : List I)
    (f : Fin 3 → List Bool → ℝ) (hf : ∀ b, ∑ u, f u b = 1) :
    ∑ u, average p coins (f u) = 1 := by
  induction coins generalizing f with
  | nil => exact hf []
  | cons i l ih =>
    simp only [average,sum_add_distrib,← mul_sum]
    rw [ih (fun u b => f u (true :: b)) (fun b => hf (true :: b)),
        ih (fun u b => f u (false :: b)) (fun b => hf (false :: b))]
    ring

theorem triplet_distribution {I E : Type*} (p : I → ℝ) (q : E → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1) (hq : ∀ e, q e ∈ Set.Icc (0:ℝ) 1)
    (coins : List I) (paths : List Bool → List (Encounter E)) :
    (∀ u, triplet p q coins paths u ∈ Set.Icc (0:ℝ) 1) ∧
      ∑ u, triplet p q coins paths u = 1 := by
  exact ⟨fun u => average_unit p hp coins _ (fun b => routed_unit q hq u (paths b)),
    average_sum p coins _ (fun b => routed_sum q (paths b))⟩

theorem hybrid_cherry :
    triplet (fun _ => 1/2) (fun _ => 1/2) [(),()] cherryPaths 0 = 17/24 ∧
    routed (fun _ => 1/2) 0 (cherryPaths [true,true]) = 5/6 ∧
    routed (fun _ => 1/2) 0 (cherryPaths [false,false]) = 5/6 := by
  norm_num [triplet,average,cherryPaths,routed,nextProb]

end JointGallProof
