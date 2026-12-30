module

public import GhostTransfer.Shape

set_option autoImplicit false

@[expose] public section

namespace GhostTransfer
noncomputable section
open scoped Classical
open Finset
variable {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
variable (I : Input V S)

namespace Sketch

variable {I} (A : Sketch I)

theorem positive_in {v : Site A.height V S} (m : v ∈ A.host.nodes) (ne : v ≠ .plant) :
    0 < (A.host.prev v).card := by
  rw [A.live_mem] at m
  cases v with
  | plant => contradiction
  | crown i => rw [A.crown_in m, card_singleton]; exact Nat.zero_lt_one
  | branch u => rw [A.branch_in m, card_singleton]; exact Nat.zero_lt_one
  | hybrid s => rw [A.hybrid_in m]; exact A.sources_pos s
  | species s => rw [A.species_in]; exact Nat.zero_lt_one

theorem reached (v : Site A.height V S) (hv : v ∈ A.host.nodes) : A.host.path .plant v := by
  let bad := A.host.nodes.filter fun x => ¬ A.host.path .plant x
  by_contra h
  obtain ⟨x,hx,small⟩ := bad.exists_min_image A.host.day ⟨v,mem_filter.mpr ⟨hv,h⟩⟩
  obtain ⟨mx,nx⟩ := mem_filter.mp hx
  have xn : x ≠ .plant := by
    rintro rfl
    exact nx .refl
  obtain ⟨y,hy⟩ := card_pos.mp (A.positive_in mx xn)
  have e := A.prev_mem.mp hy
  have b : y ∈ bad := mem_filter.mpr ⟨(A.ends _ _ e).1,fun r => nx (r.tail e)⟩
  exact not_lt_of_ge (small y b) (A.rising _ _ e)

theorem acyclic (v : Site A.height V S) : ¬ Relation.TransGen A.host.edge v v := by
  have aux : ∀ {u w}, Relation.TransGen A.host.edge u w → A.host.day u < A.host.day w := by
    intro u w h
    induction h with
    | single e => exact A.rising _ _ e
    | tail _ e ih => exact ih.trans (A.rising _ _ e)
  exact fun e => lt_irrefl _ (aux e)

/-- `lem:simple` The sketch gives a simple dated network with terminal hybrids. -/
theorem regular (hs : 2 ≤ Fintype.card S) : A.host.Regular where
  species_count := hs
  ends := A.ends
  acyclic := A.acyclic
  reachable := A.reached
  dates := A.rising
  root := ⟨A.live_mem.mpr (show A.live .plant from trivial), A.plant_in⟩
  stem := A.stem hs
  labels := by intro s t h; exact Site.species.inj h
  tips := fun s => ⟨A.live_mem.mpr (show A.live (.species s) from trivial),
    A.species_in s,A.species_out s⟩
  internal := by
    intro x hx hp ht
    rw [A.live_mem] at hx
    cases x with
    | plant => exact (hp rfl).elim
    | species s => exact (ht s rfl).elim
    | crown i =>
      exact .inl ⟨by rw [A.crown_in hx,card_singleton],A.crown_out hx i⟩
    | branch u =>
      exact .inl ⟨by rw [A.branch_in hx,card_singleton],A.branch_out hx⟩
    | hybrid s =>
      exact .inr ⟨by rw [A.hybrid_in hx];exact hx, s,A.hybrid_out hx⟩

theorem hybrids_eq : A.host.hybrids =
    (univ.filter fun s => 2 ≤ (A.sources s).card).image (Site.hybrid (n := A.height) (V := V)) := by
  ext x
  rw [Host.hybrids,mem_filter,A.live_mem]
  constructor
  · rintro ⟨h,b⟩
    cases x with
    | plant => simp [A.plant_in] at b
    | species s => simp [A.species_in] at b
    | crown i => simp [A.crown_in h i] at b
    | branch u => simp [A.branch_in h] at b
    | hybrid s => exact mem_image.mpr ⟨s,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
  · intro h
    obtain ⟨s,hs,rfl⟩ := mem_image.mp h
    have b := (mem_filter.mp hs).2
    exact ⟨b,by rw [A.hybrid_in b];exact b⟩

theorem excess_eq : A.host.excess = ∑ s, ((A.sources s).card - 1) := by
  have sub : A.host.hybrids ⊆ A.host.nodes := filter_subset _ _
  unfold Host.excess
  rw [← sum_subset sub]
  · rw [A.hybrids_eq,sum_image]
    · have e : (∑ s ∈ univ.filter fun s => 2 ≤ (A.sources s).card,
            ((A.host.prev (.hybrid s)).card - 1)) =
          ∑ s ∈ univ.filter (fun s => 2 ≤ (A.sources s).card), ((A.sources s).card - 1) := by
        refine sum_congr rfl ?_
        intro s h
        rw [A.hybrid_in (mem_filter.mp h).2]
      rw [e]
      refine sum_subset (filter_subset _ _) ?_
      intro s h n
      have : ¬ 2 ≤ (A.sources s).card := fun e => n (mem_filter.mpr ⟨h,e⟩)
      omega
    · intro x _ y _ h
      exact Site.hybrid.inj h
  · intro x h n
    have : ¬ 2 ≤ (A.host.prev x).card := fun e => n (mem_filter.mpr ⟨h,e⟩)
    omega

theorem source_sum : (∑ s, (A.sources s).card) ≤ Fintype.card (Leaf I) := by
  let labels (l : Leaf I) := I.species l.val
  calc
    _ ≤ ∑ s, (univ.filter fun l => labels l = s).card := by
      refine sum_le_sum ?_
      intro s _
      exact Finset.card_image_le
    _ = _ := by
      simpa using (Finset.sum_fiberwise (univ : Finset (Leaf I)) labels (fun _ => (1 : ℕ)))

/-- `lem:rank` The sum of the source counts minus the species count gives the indegree excess. -/
theorem rank_bound :
    A.host.hybrids.card ≤ (shared I).card ∧
    A.host.excess = (∑ s, (A.sources s).card) - Fintype.card S ∧
    A.host.excess ≤ Fintype.card (Leaf I) - Fintype.card S := by
  have eq : A.host.excess + Fintype.card S = ∑ s, (A.sources s).card := by
    rw [A.excess_eq]
    calc
      _ = ∑ s, ((A.sources s).card - 1 + 1) := by simp [sum_add_distrib]
      _ = _ := sum_congr rfl fun s _ => Nat.sub_add_cancel (A.sources_pos s)
  refine ⟨?_,by omega,?_⟩
  · rw [A.hybrids_eq]
    refine card_image_le.trans (card_le_card ?_)
    intro s hs
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hs).2.trans Finset.card_image_le⟩
  · have := A.source_sum
    omega

end Sketch

end
end GhostTransfer
