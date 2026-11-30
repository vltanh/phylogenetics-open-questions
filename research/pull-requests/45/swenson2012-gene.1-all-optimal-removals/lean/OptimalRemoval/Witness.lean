import OptimalRemoval.Defs

namespace OptimalRemoval
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {M : Model α β} {R Q U E D : Finset α}

theorem witness_distinct (w : NADWitness M R) :
    w.a ≠ w.b ∧ w.a ≠ w.c ∧ w.b ≠ w.c := by
  constructor
  · intro h
    have hd := M.species_disjoint w.species w.species_mem
    have hleft : M.label w.b ∈ w.species.left := by
      simpa only [h] using w.a_species
    exact Finset.disjoint_left.mp hd hleft w.b_species
  constructor
  · intro h
    exact w.apparent_free w.a w.a_mem w.c w.c_mem
      w.a_left w.c_right (congrArg M.label h)
  · intro h
    exact w.apparent_free w.b w.b_mem w.c w.c_mem
      w.b_left w.c_right (congrArg M.label h)

/-- The obstruction is persistent under further deletions that keep its witnesses. -/
def restrictWitness (w : NADWitness M R) (hQR : Q ⊆ R)
    (ha : w.a ∈ Q) (hb : w.b ∈ Q) (hc : w.c ∈ Q) : NADWitness M Q :=
  { gene := w.gene
    species := w.species
    gene_mem := w.gene_mem
    species_mem := w.species_mem
    a := w.a
    b := w.b
    c := w.c
    a_mem := ha
    b_mem := hb
    c_mem := hc
    a_left := w.a_left
    b_left := w.b_left
    c_right := w.c_right
    a_species := w.a_species
    b_species := w.b_species
    below := fun x hx hg => w.below x (hQR hx) hg
    apparent_free := fun x hx y hy hxl hyr =>
      w.apparent_free x (hQR hx) y (hQR hy) hxl hyr }

theorem witness_must_be_hit (w : NADWitness M (U \ E))
    (hED : E ⊆ D) (hD : Feasible M U D) :
    w.a ∈ D ∨ w.b ∈ D ∨ w.c ∈ D := by
  classical
  by_contra hn
  have hn' : w.a ∉ D ∧ w.b ∉ D ∧ w.c ∉ D := by tauto
  have hsub : U \ D ⊆ U \ E := by
    intro x hx
    rcases Finset.mem_sdiff.mp hx with ⟨hxU, hxD⟩
    exact Finset.mem_sdiff.mpr ⟨hxU, fun hxE => hxD (hED hxE)⟩
  have ha : w.a ∈ U \ D :=
    Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp w.a_mem).1, hn'.1⟩
  have hb : w.b ∈ U \ D :=
    Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp w.b_mem).1, hn'.2.1⟩
  have hc : w.c ∈ U \ D :=
    Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp w.c_mem).1, hn'.2.2⟩
  exact hD ⟨restrictWitness w hsub ha hb hc⟩

end OptimalRemoval
