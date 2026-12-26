module

public import LocalCertificate

/-! The six-taxon separation is checked in the Lean kernel. -/
@[expose] public section
namespace LocalCertificate
open Finset

def sixTaxa : Finset (Fin 6) := univ

/-- Complements of the edges of the pentagon on 0,...,4. -/
def pentagonDeficit : Finset (Finset (Fin 6)) :=
  {{0,1,2,5},{0,1,4,5},{0,3,4,5},{1,2,3,5},{2,3,4,5}}

private theorem pentagon_uniform : pentagonDeficit ⊆ sixTaxa.powersetCard 4 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem pentagon_substitutions :
    ∀ F ∈ pentagonDeficit, ∀ v ∈ sixTaxa, v ∉ F →
      ∃ x ∈ F, insert v (F.erase x) ∈ pentagonDeficit := by decide +kernel

theorem pentagon_five_fails : ¬ Certifies 5 sixTaxa pentagonDeficit := by
  have fixed : pass 5 sixTaxa pentagonDeficit = pentagonDeficit := by
    apply Subset.antisymm (pass_subset ..)
    intro F hF
    obtain ⟨sub,size⟩ := mem_powersetCard.mp (pentagon_uniform hF)
    exact mem_pass.mpr ⟨hF,(width_five_survival size sub hF).mpr (pentagon_substitutions F hF)⟩
  unfold Certifies terminal
  rw [rounds_fixed fixed]
  decide +kernel

private def palette (a b c d e f : Fin 4) : Fin 6 → Fin 4 := ![a,b,c,d,e,f]

private theorem no_cut_palette :
    ∀ a b c d e f : Fin 4, (∀ i, ∃ x ∈ sixTaxa, palette a b c d e f x = i) →
      ¬ ∀ G ∈ sixTaxa.powersetCard 4,
          (∀ i, ∃ x ∈ G, palette a b c d e f x = i) → G ∈ pentagonDeficit := by
  set_option maxRecDepth 100000 in
  set_option maxHeartbeats 0 in
  decide +kernel

theorem pentagon_fourWay : FourWay sixTaxa pentagonDeficit := by
  rintro ⟨c,allColors,allowed⟩
  have eq : palette (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) = c := by
    funext x
    fin_cases x <;> rfl
  apply no_cut_palette (c 0) (c 1) (c 2) (c 3) (c 4) (c 5)
  · rw [eq]; exact allColors
  · rw [eq]; exact allowed

theorem pentagon_six_succeeds : Certifies 6 sixTaxa pentagonDeficit :=
  (full_width_iff (by decide +kernel) pentagon_uniform).mpr pentagon_fourWay

end LocalCertificate
