module

public import OrientedBlocks.Informative
public import OrientedBlocks.Deconvolve

set_option autoImplicit false

@[expose] public section

noncomputable section
namespace OrientedBlocks
open Finset
open scoped Classical
open Filter Topology

variable {σ : Type} {e f : Emissions σ} {b c : Parameters} {count : Mass}

theorem informative_parameters [Fintype σ] (hc : probabilityMass count)
    (hcount : ∃ n > 0, 0 < count n)
    (hb : valid b) (hc' : valid c) (he : validEmissions e) (hf : validEmissions f)
    (hi : informative e) (h : sameObservations count b c e f) : b = c := by
  have hk := identify_cycle hc hcount hb hc' he hf h
  have hπ := identify_letters hb hc' he hf hk
  have hk' := recover_kernel count hc hcount b c hb hc' (observed_lengths hc hb hc' he hf h)
  obtain ⟨m,hm⟩ := minimum_exists hb.2.1
  obtain ⟨n,hn⟩ := minimum_exists hc'.2.1
  rcases le_total m n with hmn|hmn
  · obtain ⟨hu,hi'⟩ := identify_inserts hb hc' he hf hi hπ hk hm
      (fun i h => hn.2.2 i (h.trans_le hmn))
    exact identify_length_laws hb hc' hk' hu hi'
  · have hf' := informative_transfer hb hc' he hi hπ hk
    obtain ⟨hu,hi'⟩ := identify_inserts hc' hb hf he hf' hπ.symm hk.symm hn
      (fun i h => hm.2.2 i (h.trans_le hmn))
    exact identify_length_laws hb hc' hk' hu.symm hi'.symm

theorem identify_emissions [Fintype σ] (hc : probabilityMass count)
    (hcount : ∃ n > 0, 0 < count n)
    (hb : valid b) (he : validEmissions e) (hf : validEmissions f)
    (h : sameObservations count b b e f) : e = f := by
  have hπ := identify_letters hb hb he hf (identify_cycle hc hcount hb hb he hf h)
  obtain ⟨m,hm⟩ := minimum_exists hb.2.1
  have hs : e.shared = f.shared := by
    funext x y
    obtain ⟨hs,eq⟩ := minimal_pair_mixture count hc hcount b hb e he m hm x y
    have eq' := (minimal_pair_mixture count hc hcount b hb f hf m hm x y).2
    unfold sameObservations at h
    simp only [firstLetters,lengthAtom,h,hπ] at eq eq'
    exact mul_left_cancel₀ hs.ne' (add_right_cancel (eq.symm.trans eq'))
  cases e; cases f; simp_all

/-- `thm:full` Informative letters determine all cycle parameters and emissions. -/
theorem full_identification {σ : Type} [Fintype σ] (count : Mass)
    (hc : probabilityMass count) (hcount : ∃ n > 0, 0 < count n)
    (b c : Parameters) (hb : valid b) (hc' : valid c) (e f : Emissions σ)
    (he : validEmissions e) (hf : validEmissions f)
    (hi : informative e) (h : sameObservations count b c e f) :
    b = c ∧ e = f := by
  have hbc := informative_parameters hc hcount hb hc' he hf hi h
  subst c
  exact ⟨rfl,identify_emissions hc hcount hb he hf h⟩
end OrientedBlocks
