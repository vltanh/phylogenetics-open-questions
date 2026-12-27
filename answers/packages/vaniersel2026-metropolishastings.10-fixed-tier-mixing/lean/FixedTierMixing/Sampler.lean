module

public import FixedTierMixing.ActionDefs
public import FixedTierMixing.LayerMixing
public import FixedTierMixing.Placing

set_option autoImplicit false

@[expose] public section

namespace FixedTierMixing.Proof

open Finset
open scoped Classical

/-- `lem:proposal` -/
theorem proposal_law {V I : Type*} [Fintype V] [DecidableEq V]
    (a : Actions V I) (d : ℕ) (δ h : ℝ) (hd : 0 < δ) (sample : Samples a d δ h) :
    Markov (proposal a) ∧ MoveGraph (neighbors a) d ∧
    Supported (neighbors a) (proposal a) δ ∧ ∀ x, h ≤ proposal a x x := by
  obtain ⟨size,rows,amount,stay,rev⟩ := sample
  have nonneg (x) (i) (hi : i ∈ a.menu x) : 0 ≤ a.weight x i :=
    hd.le.trans (amount x i hi)
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · intro x y
    exact sum_nonneg fun i hi => ite_nonneg (nonneg x i hi) le_rfl
  · intro x
    unfold proposal
    rw [sum_comm]
    simpa using rows x
  · intro x y hy
    obtain ⟨ne,h⟩ := mem_erase.mp hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact mem_erase.mpr ⟨Ne.symm ne,mem_image.mpr (rev x i hi)⟩
  · intro x
    exact card_erase_le.trans (card_image_le.trans (size x))
  · exact fun x => notMem_erase x _
  · intro x y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (mem_erase.mp hy).2
    rw [proposal,← sum_filter]
    exact (amount x i hi).trans (single_le_sum (fun j hj =>
      nonneg x j (mem_filter.mp hj).1) (mem_filter.mpr ⟨hi,rfl⟩))
  · intro x
    rw [proposal,← sum_filter]
    exact stay x

/-- `thm:sampler` -/
theorem sampler_mixing {V I : Type*} [Fintype V] [DecidableEq V]
    {m : ℕ} {A : Fin m → Type*} [∀ i, Fintype (A i)]
    (n r L d : ℕ) (a : Actions V I) (μ : V → ℝ)
    (δ h lo hi : ℝ) (hd : 0 < δ) (hh : 0 < h) (hl : 0 < lo) (hu : 0 < hi)
    (sample : Samples a d δ h) (law : boundedLaw μ lo hi)
    (J : Codes A → V) (M : ℕ) (display : Display3 (neighbors a) M J)
    (plan : Staging (neighbors a) n r L univ (univ.image J)) :
    let P := metropolis (proposal a) μ
    let R := 1 + layerFactor d (incidenceCap r) L m M hi (lo * δ)
    Reversible P μ ∧ Comparison P μ R ∧
    ∀ ε : ℝ, 0 < ε → ∀ t : ℕ, R / h * Real.log (1 / (4 * lo * ε^2)) ≤ t →
      ∀ x, tv P μ t x ≤ ε := by
  obtain ⟨q,g,supp,stay⟩ := proposal_law a d δ h hd sample
  exact layer_mixing _ d _ L g _ q μ δ h lo hi hd hh hl hu supp stay law J M display
    (staged_layers _ n r L _ _ plan)

end FixedTierMixing.Proof
