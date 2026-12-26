module
public import TreeChoice.Scripts
import Mathlib.Tactic
@[expose] public noncomputable section
namespace TreeChoice
open Finset
open scoped Classical

variable {X B K A : Type} [Fintype K]

theorem finite_frontier (P : Set (K → ℕ)) : (minimalCounts P).Finite := by
  have ant : IsAntichain (· ≤ ·) (minimalCounts P) := by
    intro p hp q hq ne h
    exact ne (le_antisymm h (hq.2 hp.1 h))
  exact ant.finite_of_partiallyWellOrderedOn (Set.isPWO_of_wellQuasiOrderedLE _)

theorem finite_pool [Finite X] [Finite B] (P : X → B → Set (K → ℕ)) :
    (pool P).Finite := by
  exact Set.finite_iUnion fun _ => Set.finite_iUnion fun _ => finite_frontier _

theorem prune (P : Set (K → ℕ)) (w : K → ℝ) (hw : ∀ k, 0 ≤ w k)
    (v : K → ℕ) (hv : v ∈ P) : ∃ p ∈ minimalCounts P, price w p ≤ price w v := by
  obtain ⟨p,le,hp⟩ := (Set.isPWO_of_wellQuasiOrderedLE P).exists_le_minimal hv
  refine ⟨p,hp,sum_le_sum fun k _ => ?_⟩
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le k)) (hw k)

theorem argmin (P : Set (K → ℕ)) (w : K → ℝ) (hw : ∀ k, 0 ≤ w k)
    (ne : P.Nonempty) :
    ∃ p ∈ minimalCounts P, IsLeast (price w '' P) (price w p) := by
  obtain ⟨x,hx⟩ := ne
  obtain ⟨q,hq,_⟩ := prune P w hw x hx
  have f := finite_frontier P
  obtain ⟨p,hp,least⟩ := exists_min_image f.toFinset (price w) ⟨q,f.mem_toFinset.mpr hq⟩
  have inP := f.mem_toFinset.mp hp
  refine ⟨p,inP,⟨p,inP.1,rfl⟩,?_⟩
  rintro _ ⟨v,hv,rfl⟩
  obtain ⟨r,hr,h⟩ := prune P w hw v hv
  exact (least r (f.mem_toFinset.mpr hr)).trans h

theorem same_minimum (V P : Set (K → ℕ)) (sub : minimalCounts P ⊆ V)
    (w u : K → ℝ) (hw : ∀ k, 0 ≤ w k) (hu : ∀ k, 0 ≤ u k)
    (ne : P.Nonempty) (same : orderOn V w u) :
    ∃ p ∈ V, sInf (price w '' P) = price w p ∧ sInf (price u '' P) = price u p := by
  obtain ⟨p,hp,low⟩ := argmin P w hw ne
  refine ⟨p,sub hp,low.csInf_eq,IsLeast.csInf_eq ⟨⟨p,hp.1,rfl⟩,?_⟩⟩
  rintro _ ⟨v,hv,rfl⟩
  obtain ⟨q,hq,h⟩ := prune P u hu v hv
  exact ((same p (sub hp) q (sub hq)).mp (low.2 ⟨q,hq.1,rfl⟩)).trans h

end TreeChoice
