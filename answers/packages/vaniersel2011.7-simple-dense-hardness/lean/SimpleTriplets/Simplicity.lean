module

public import SimpleTriplets.Paths
public import SimpleTriplets.Verified
import all SimpleTriplets.Defs

public section

namespace SimpleTriplets
open Finset Network

theorem data_well_formed (a b : Tree) : WellFormed a.labels (Data a b) := by
  classical
  intro t ht
  obtain ⟨hm,card,hout,_⟩ := mem_filter.mp ht
  exact ⟨mem_powerset.mp (mem_product.mp hm).1,card,hout⟩

theorem simple_from_sn {N : Network} {X : Taxa} {T : Profile}
    (req : WellFormed X T) (fit : Fits N X T) (hn : 3 ≤ X.card)
    (no : ∀ C ⊆ X, C.Nonempty → SN T C → C.card ≤ 1 ∨ C = X) : Simple N X := by
  intro e _
  by_cases hl : e.2 ∈ X.image N.leaf
  · exact Or.inl hl
  right
  by_contra bad
  obtain ⟨A,B,ra,nb,dis,eq,only⟩ := bridge_sides fit.1 bad
  obtain ⟨two,proper⟩ := nontrivial_cut fit.1 hn fit.2.1 eq only dis ra nb hl
  have sn := bridge_sn req fit eq only dis ra
  have small := (no (N.below X B) (filter_subset _ X) (card_pos.mp (by omega)) sn).resolve_right proper
  omega

theorem every_witness_simple (a b : Tree) (ha : a.valid) (hb : b.valid)
    (hx : a.labels = b.labels) (hn : 3 ≤ a.labels.card) (hp : NoSharedCluster a b)
    (N : Network) (hN : Fits N a.labels (Data a b)) : Simple N a.labels := by
  exact simple_from_sn (data_well_formed a b) hN hn (fun _ sub hc h =>
    prime_sn_trivial a b ha hb hx hp hc sub h)

end SimpleTriplets
