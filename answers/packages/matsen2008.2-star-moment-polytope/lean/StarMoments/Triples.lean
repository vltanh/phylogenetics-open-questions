module

public import StarMoments.Clash
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace StarMoments

variable {n k m : ℕ}

theorem triangle_identity (x y z : Fin n) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (A : Subsets n) : endpointProfile {x,y} A + endpointProfile {x,z} A +
      endpointProfile {y,z} A = 2 * endpointProfile ∅ A + endpointProfile {x,y,z} A := by
  by_cases h : A ⊆ {x,y,z}
  · have ha := Finset.mem_powerset.mpr h
    have hs : ({x,y,z} : Subsets n).powerset =
        {∅,{x},{y},{z},{x,y},{x,z},{y,z},{x,y,z}} := by
      ext B
      rw [show ({x,y,z} : Subsets n) = insert x (insert y (insert z ∅)) by rfl]
      simp only [Finset.powerset_insert,Finset.powerset_empty,Finset.image_union,
        Finset.image_singleton,Finset.mem_insert,Finset.mem_singleton,Finset.mem_union]
      tauto
    rw [hs] at ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [endpointProfile,hxy,hxz,hyz,Ne.symm hxy,Ne.symm hxz,Ne.symm hyz,
        Finset.insert_subset_iff]
    decide
  · have he1 : ¬ A ⊆ {x,y} := fun h' => h (Finset.Subset.trans h'
      (by simp [Finset.insert_subset_iff]))
    have he2 : ¬ A ⊆ {x,z} := fun h' => h (Finset.Subset.trans h'
      (by simp [Finset.insert_subset_iff]))
    have he3 : ¬ A ⊆ {y,z} := fun h' => h (Finset.Subset.trans h'
      (by simp))
    have he0 : A ≠ ∅ := by rintro rfl; exact h (Finset.empty_subset _)
    simp [endpointProfile,h,he1,he2,he3,he0]

theorem triangle_budget {p : Profile n} (hp : p ∈ fullRows n)
    (x y z : Fin n) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    2 * p ∅ ≤ p {x,y} + p {x,z} + p {y,z} := by
  have he : 2 * score p (endpointProfile ∅) + score p (endpointProfile {x,y,z}) =
      score p (endpointProfile {x,y}) + score p (endpointProfile {x,z}) +
        score p (endpointProfile {y,z}) := by
    simp only [score,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro A _
    linear_combination -(pair p (column A)) * triangle_identity x y z hxy hxz hyz A
  simp only [score_endpoint hp] at he
  linarith [((full_rows_iff _).mp hp).1.1 {x,y,z}]

theorem score_outside {p : Profile n} (hp : p ∈ fullRows n) (f : Locations k m ↪ Fin n)
    (a : Choices k m) :
    score p (outsidePoint f a) = ((∑ e, p (edges f a e)) - p ∅) / (total k m - 1) := by
  rw [show (∑ e, p (edges f a e)) = ∑ e, score p (endpointProfile (edges f a e))
    by simp only [score_endpoint hp],← score_endpoint hp ∅]
  simp only [score,outsidePoint]
  rw [Finset.sum_comm,← Finset.sum_sub_distrib,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro A _
  rw [← Finset.sum_mul]
  ring

theorem pair_mean {ι : Type} [Fintype ι] (p f g : ι → ℝ) :
    pair p (fun i => (f i + g i) / 2) = (pair p f + pair p g) / 2 := by
  simp only [pair,← Finset.sum_add_distrib,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem score_mean (p q r : Profile n) :
    score p (meanProfile q r) = (score p q + score p r) / 2 := by
  simp only [score,meanProfile,← Finset.sum_add_distrib,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  ring

end StarMoments
