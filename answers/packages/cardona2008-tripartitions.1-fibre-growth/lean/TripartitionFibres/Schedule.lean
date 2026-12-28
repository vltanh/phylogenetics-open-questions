module

public import TripartitionFibres.Skeleton
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TripartitionFibresChallenge

attribute [local instance] Network.verticesFinite
variable {n : ℕ} {G H : Network n}
open Network

structure Schedule (G : Network n) where
  valid : G.treeChildBinary
  target : G.Vertex → G.Vertex
  main : G.Vertex → G.Vertex
  pass : ∀ x ∈ G.senders, G.bypass x (target x)
  primary : ∀ x ∈ G.senders, G.cover (main x) (target x)
  rank : G.Vertex → ℕ
  zero : ∀ x, rank x = 0 ↔ x ∉ G.senders
  bounded : ∀ x, rank x ≤ G.senders.card
  injective : Set.InjOn rank ↑G.senders
  order : ∀ x ∈ G.senders, ∀ y ∈ G.senders,
    (G.cluster (main x)).card > (G.cluster (main y)).card → rank x < rank y

theorem schedule_exists (h : G.treeChildBinary) : Nonempty (Schedule G) := by
  obtain ⟨f,hf,_⟩ := target_bij h
  have aux (v) : ∃ x, v ∈ G.senders → G.cover x (f v) := by
    by_cases hv : v ∈ G.senders
    · obtain ⟨x,_,_,hc⟩ := (hf v hv).later h.valid
      exact ⟨x,fun _ => hc⟩
    exact ⟨v,fun he => (hv he).elim⟩
  choose g hg using aux
  let c := fun x => (G.cluster (g x)).card
  let id := Fintype.equivFin G.Vertex
  let num := fun x => (id x).val
  let earlier := fun x y => c y < c x ∨ c x = c y ∧ num x < num y
  let pre := fun x => G.senders.filter (fun y => earlier y x)
  let r := fun x => if x ∈ G.senders then (pre x).card + 1 else 0
  have less (x) (hx : x ∈ G.senders) (y) (hy : y ∈ G.senders) (he : earlier x y) :
      r x < r y := by
    have hh : pre x ⊂ pre y := by
      refine ⟨?_,fun hi => ?_⟩
      · intro z hz
        obtain ⟨hz,ha⟩ := mem_filter.mp hz
        exact mem_filter.mpr ⟨hz,by unfold earlier at *; omega⟩
      · have := (mem_filter.mp (hi (mem_filter.mpr ⟨hx,he⟩))).2
        unfold earlier at this
        omega
    simpa only [r,hx,hy,ite_true,Nat.add_lt_add_iff_right] using card_lt_card hh
  refine ⟨⟨h,f,g,hf,hg,r,fun v => by simp [r],?_,?_,fun x hx y hy hh => less x hx y hy (Or.inl hh)⟩⟩
  · intro v
    by_cases hv : v ∈ G.senders
    · have hh : pre v ⊂ G.senders := by
        refine ⟨filter_subset _ _,fun hi => ?_⟩
        have := (mem_filter.mp (hi hv)).2
        unfold earlier at this
        omega
      simpa only [r,hv,ite_true] using Nat.succ_le_of_lt (card_lt_card hh)
    · simp only [r,hv,ite_false,Nat.zero_le]
  · intro x hx y hy he
    have a : ¬ earlier x y := fun z => (less x hx y hy z).ne he
    have b : ¬ earlier y x := fun z => (less y hy x hx z).ne he.symm
    apply id.injective
    apply Fin.ext
    change num x = num y
    unfold earlier at a b
    omega

namespace Schedule
variable (s : Schedule G) {x y : G.Vertex}

theorem main_fork (hx : x ∈ G.senders) : s.main x ∈ G.forks :=
  (s.primary x hx).to_hybrid s.valid ((s.pass x hx).inD s.valid)

theorem main_unique : Set.InjOn s.main ↑G.senders := by
  intro x hx y hy e
  have ht := primary_unique s.valid (s.primary x hx) (e.symm ▸ s.primary y hy)
    (mem_retics.mpr ((s.pass x hx).inD s.valid)) (mem_retics.mpr ((s.pass y hy).inD s.valid))
  exact (s.pass x hx).unique_tail (ht.symm ▸ s.pass y hy) s.valid

theorem sender_before (hx : x ∈ G.senders) :
    G.reaches x (s.main x) ∧ x ≠ s.main x := by
  obtain ⟨u,hu,hn,hc⟩ := (s.pass x hx).later s.valid.valid
  rw [← (s.pass x hx).single s.valid hc (s.primary x hx)]
  exact ⟨hu,hn⟩

def eligible (x : G.Vertex) : Finset G.Vertex :=
  (G.forks.filter fun y => G.cluster (s.main x) ⊆ G.cluster y) ∪
    (G.senders.filter fun y => s.rank y < s.rank x)

theorem subset_fork_charge (hx : x ∈ G.senders) (hy : y ∈ G.senders)
    (hc : G.cluster (s.main x) ⊆ G.cluster (s.main y)) : s.rank y ≤ s.rank x := by
  by_cases e : G.cluster (s.main x) = G.cluster (s.main y)
  · have eq := ends.unique s.valid (mem_forks.mp (s.main_fork hx)).1
      (mem_forks.mp (s.main_fork hy)).1 e
    exact le_of_eq (congrArg s.rank (s.main_unique hx hy eq).symm)
  · exact (s.order y hy x hx (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hc,e⟩))).le

theorem eligible_card (hx : x ∈ G.senders) :
    (s.eligible x).card ≤ 2 * (n - 1 - G.senders.card + s.rank x) - 1 := by
  let b := G.senders.filter (fun y => s.rank y < s.rank x)
  let c := G.senders.filter (fun y => s.rank y ≤ s.rank x)
  let a := G.forks.filter fun y => G.cluster (s.main x) ⊆ G.cluster y
  have hc : c.card ≤ s.rank x := by
    have hi : c.image s.rank ⊆ Icc 1 (s.rank x) := by
      intro i hh
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hh
      obtain ⟨hv,hle⟩ := mem_filter.mp hv
      exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero (fun he => (s.zero _).mp he hv),hle⟩
    have hb := card_le_card hi
    rw [card_image_of_injOn (s.injective.mono (filter_subset _ _)),Nat.card_Icc] at hb
    unfold c
    omega
  have hb : b.card < c.card := by
    apply card_lt_card
    refine ⟨fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.le⟩,?_⟩
    exact fun sub => lt_irrefl _ (mem_filter.mp (sub (mem_filter.mpr ⟨hx,le_rfl⟩))).2
  have hi : G.senders.image s.main ⊆ G.forks :=
    image_subset_iff.mpr (fun _ hv => s.main_fork hv)
  have hd : a ⊆ (G.forks \ G.senders.image s.main) ∪ c.image s.main := by
    intro w hw
    obtain ⟨hw,hc'⟩ := mem_filter.mp hw
    by_cases hu : w ∈ G.senders.image s.main
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp hu
      exact mem_union_right _ (mem_image.mpr
        ⟨_,mem_filter.mpr ⟨hy,s.subset_fork_charge hx hy hc'⟩,rfl⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨hw,hu⟩)
  have ha := (card_le_card hd).trans (card_union_le _ _)
  rw [card_sdiff_of_subset hi,card_image_of_injOn s.main_unique] at ha
  have hcl := card_image_le (s := c) (f := s.main)
  have hsf := card_le_card hi
  rw [card_image_of_injOn s.main_unique] at hsf
  have := size_identity s.valid
  have := forks_card s.valid
  have := retic_bound s.valid
  have := sender_bound s.valid
  exact (card_union_le a b).trans (by omega)

end Schedule

end TripartitionFibresChallenge
