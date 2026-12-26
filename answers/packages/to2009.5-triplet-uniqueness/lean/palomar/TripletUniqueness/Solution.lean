module

public import TripletUniqueness.Results
@[expose] public section

namespace TripletUniquenessChallenge
open TripletUniqueness
open scoped BigOperators

theorem sum_indegrees (N : Network)
    (h : ∀ e ∈ N.arcs, e.2 ∈ N.vertices) :
    ∑ v ∈ N.vertices, (parents N.arcs v).card = N.arcs.card := by
  exact TripletUniqueness.sum_indegrees N h

theorem sum_outdegrees (N : Network)
    (h : ∀ e ∈ N.arcs, e.1 ∈ N.vertices) :
    ∑ v ∈ N.vertices, (children N.arcs v).card = N.arcs.card := by
  exact TripletUniqueness.sum_outdegrees N h

theorem binary_degree_identity (X : Taxa) (N : Network) (hl : N.legal X) :
    N.vertices.card + 1 = 2*X.card + 2*(reticulations N).card := by
  exact TripletUniqueness.binary_degree_identity X N hl

theorem reduced_size_of_exit_budget (X : Taxa) (k : Nat) (N : Network) (hl : N.legal X)
    {ι : Type*} (B : Finset ι) (exits rank : ι → Nat)
    (hexit : ∀ b ∈ B, 3 ≤ exits b) (hlevel : ∀ b ∈ B, rank b ≤ k)
    (hbudget : (∑ b ∈ B, (exits b-1)) ≤ X.card-1)
    (hcovers : (reticulations N).card ≤ ∑ b ∈ B, rank b) :
    N.vertices.card ≤ 2*X.card - 1 + k*(X.card-1) := by
  exact TripletUniqueness.reduced_size_of_exit_budget X k N hl B exits rank hexit hlevel hbudget hcovers

theorem generator_sides_bound (r c b a s : Nat) (hcr : c ≤ r)
    (hin : a = b+2*r) (hout : a = 2+2*b+(r-c)) (hs : s=a+c) :
    s + 2 = 3*r + 2*c ∧ s ≤ 5*r-2 := by
  exact TripletUniqueness.generator_sides_bound r c b a s hcr hin hout hs

theorem triangle_choices (s : Taxa) : Fintype.card (↥s → Fin 3) = 3^s.card := by
  exact TripletUniqueness.triangle_choices s

theorem iso_vertex_count {X : Taxa} {N M : Network} (h : Iso X N M) :
    N.vertices.card = M.vertices.card := by
  exact TripletUniqueness.iso_vertex_count h

theorem canon_eq_iff_iso {X : Taxa} {N M : Network} (hN : N.legal X) (hM : M.legal X) :
    canon X N = canon X M ↔ Iso X N M := by
  exact TripletUniqueness.canon_eq_iff_iso hN hM

theorem bounded_code_representatives (X : Taxa) (P : Network → Prop) (b : Nat)
    (h : ∀ N, P N → N.legal X ∧ N.vertices.card ≤ b) :
    {z | ∃ N, P N ∧ z = canon X N}.Finite ∧
      Representatives X P {z | ∃ N, P N ∧ z = canon X N}.ncard := by
  exact TripletUniqueness.bounded_code_representatives X P b h

theorem sample_count :
    netCount false sampleProfile 5 sampleTaxa = 1 ∧
    netCount true sampleProfile 5 sampleTaxa = 3 := by
  exact TripletUniqueness.sample_count

theorem orientation_selects_min {U L : Taxa}
    (hU : U.Nonempty) (hL : L ⊆ U) :
    orientation U L ↔ U.min' hU ∈ L := by
  exact TripletUniqueness.orientation_selects_min hU hL

theorem reduced_count_of_exit_budget (X : Taxa) (k : Nat) (P Q : Profile)
    (h : ∀ N, Reduced N → Witness k X P Q N →
      ∃ (B : Taxa) (exits rank : Nat → Nat),
        (∀ x ∈ B, 3 ≤ exits x) ∧ (∀ x ∈ B, rank x ≤ k) ∧
        (∑ x ∈ B, (exits x - 1)) ≤ X.card - 1 ∧
        (reticulations N).card ≤ ∑ x ∈ B, rank x) :
    (reducedCodes k X P Q).Finite ∧
    Representatives X (fun N => Reduced N ∧ Witness k X P Q N) (reducedCodes k X P Q).ncard := by
  exact TripletUniqueness.reduced_count_of_exit_budget X k P Q h

end TripletUniquenessChallenge
