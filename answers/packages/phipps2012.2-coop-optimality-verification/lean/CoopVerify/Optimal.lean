module

public import CoopVerify.Selection
public import CoopVerify.Fan
public import CoopVerify.Reference

set_option autoImplicit false

@[expose] public section

namespace CoopVerify

open Finset
open scoped NNReal BigOperators

noncomputable section

open scoped Classical

def certificate : FanWitness metric 4 :=
  ⟨0,6,sources,sinks,spokePairs,connectorPairs⟩

lemma all_labels : ∀ i, referenceTaxon i ∈ vertices reference := by decide +kernel

lemma fits_reference : Fits reference referenceTaxon metric := ⟨all_labels,realizes_data⟩

lemma reference_reach (x : Vertex) (h : x ∈ vertices reference) :
    Connected reference (referenceTaxon 0) x := by
  have cover : ∀ v ∈ vertices reference, v = 2 ∨ ∃ i, referenceTaxon i = v := by
    decide +kernel
  rcases cover _ h with rfl|⟨i,rfl⟩
  · have t : Connected reference (referenceTaxon 0) (referenceTaxon 1) :=
      ⟨_,(realizes_data 0 1).1⟩
    have u : edgeAvailable model (referenceTaxon 1) 2 6 := by decide +kernel
    have e := (available_sound u).walk
    rw [model_correct] at e
    exact t.trans ⟨_,e⟩
  exact ⟨_,(realizes_data 0 i).1⟩

lemma connected_reference : OneComponent reference :=
  fun _ x _ y => (reference_reach _ x).symm.trans (reference_reach _ y)

lemma data_lower (G : Graph) (f : Fin 9 → Vertex) (g : OneComponent G)
    (h : ∀ i j, IsDistance G (f i) (f j) (data i j)) :
    (vertices G).card + 3 ≤ G.length + 1 := by
  have labels (i : Fin 9) : f i ∈ vertices G := by
    have pos : ∀ i, ∃ j, 0 < data i j := by decide +kernel
    obtain ⟨j,m⟩ := pos i
    have walk : ∀ {x y w}, PathWeight G x y w → 0 < w → x ∈ vertices G := by
      intro x y w t p
      cases t with
      | nil => exact (lt_irrefl _ p).elim
      | cons e => exact e.left_mem
    exact walk (h i j).1 (by exact_mod_cast m)
  have := fan_count (f:=f) ⟨labels,h⟩ g certificate (by decide)
  omega

end
end CoopVerify
