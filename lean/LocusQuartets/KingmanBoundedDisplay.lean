module

public import LocusQuartets.KingmanBoundedMixture
public import LocusQuartets.KingmanScore
public import LocusQuartets.RootAddress

set_option autoImplicit false

@[expose] public section

namespace LocusQuartets.Kingman.Bounded

open Root
open scoped Classical

variable {q : Pick} {t x y : Tree} {a b m n : ℕ} {s u : Split}

private theorem nested (ht : t.On n) (hx : x ∈ t.nodes) (hy : y ∈ t.nodes) :
    lineages x.mask ⊆ lineages y.mask ∨ lineages y.mask ⊆ lineages x.mask ∨
      Disjoint (lineages x.mask) (lineages y.mask) := by
  induction ht with
  | leaf =>
    rw [Tree.nodes, Finset.mem_singleton] at hx hy
    rw [hx,hy]
    exact Or.inl (Finset.Subset.refl _)
  | join ho hd hu hl hr il ir =>
    have ht := Tree.On.join ho hd hu hl hr
    have hs := (ht.node hx).2
    have hw := (ht.node hy).2
    rw [← ht.mask_eq] at hs hw
    rw [Tree.nodes,Finset.mem_insert,Finset.mem_union] at hx hy
    rcases hx with rfl|hx|hx <;> rcases hy with rfl|hy|hy
    · exact Or.inl hs
    · exact Or.inr (Or.inl hw)
    · exact Or.inr (Or.inl hw)
    · exact Or.inl hs
    · exact il hx hy
    · exact Or.inr (Or.inr (hd.mono (hl.node hx).2 (hr.node hy).2))
    · exact Or.inl hs
    · exact Or.inr (Or.inr (hd.symm.mono (hr.node hx).2 (hl.node hy).2))
    · exact ir hx hy

private theorem displays_nested (hs : Displays q a s) (hu : Displays q b u)
    (h : lineages a ⊆ lineages b) : s = u := by
  have he : below q a = below q b :=
    Finset.eq_of_subset_of_card_le
      (Finset.monotone_filter_right _ (fun _ _ hx => h hx)) (by rw [hs.1,hu.1])
  have hu' : Displays q a u := by unfold Displays; rw [he]; exact hu
  have hv : hits q a = 2 := (below_card _ _).symm.trans hs.1
  exact ((displays_iff hv _).mp hs).symm.trans ((displays_iff hv _).mp hu')

private theorem displays_disjoint (hs : Displays q a s) (hu : Displays q b u)
    (h : Disjoint (lineages a) (lineages b)) : s = u := by
  have ha : hits q a = 2 := (below_card _ _).symm.trans hs.1
  have hb : hits q b = 2 := (below_card _ _).symm.trans hu.1
  have hc : hits q (a ||| b) = 4 := by
    rw [← below_card, below_union, Finset.card_union_of_disjoint (below_disjoint q h), hs.1,hu.1]
  have he : spec (marked q) a b = true := by
    unfold hits at ha hb hc
    rw [spec,hc,ha,hb]
    rfl
  exact ((displays_iff ha _).mp hs).symm.trans
    ((spec_pairing he ha hb).trans ((displays_iff hb _).mp hu))

/-- There is a descendant clade containing exactly the chosen pair, or
its complement, among the four marks. -/
def Shows (q : Pick) (t : Tree) (s : Split) := ∃ x ∈ t.nodes, Displays q x.mask s

theorem Shows.unique (ht : t.On n) (hs : Shows q t s) (hu : Shows q t u) : s = u := by
  obtain ⟨x,hx,hx'⟩ := hs
  obtain ⟨y,hy,hy'⟩ := hu
  rcases nested ht hx hy with h|h|h
  · exact displays_nested hx' hy' h
  · exact (displays_nested hy' hx' h).symm
  · exact displays_disjoint hx' hy' h

private theorem pair_shape : ∀ i j : Fin 4, i ≠ j →
    (0 ∈ ({i,j} : Finset (Fin 4)) ↔ partner (resolves (i,j)) ∈ ({i,j} : Finset (Fin 4))) := by
  decide

/-- The first visible pair creates a clade with exactly two focal species.
No subsequent merger, including one involving the fourth species or
additional neutral lineages, can change its induced split. -/
theorem first_pair_forces (ht : t.On n) (hp : (orderedJoin x y) ∈ t.nodes)
    (hm : m ≤ 4) (p : Pair m) (hv : p ∈ pairs m)
    (hx : below q x.mask = {p.1.castLE hm}) (hy : below q y.mask = {p.2.castLE hm}) :
    Shows q t s ↔ s = resolves p := by
  have hne : p.1.castLE hm ≠ p.2.castLE hm :=
    fun he => (Finset.mem_offDiag.mp hv).2.2 (Fin.ext (congrArg (@Fin.val 4) he))
  have he : Shows q t (resolves p) := by
    refine ⟨_,hp,?_⟩
    rw [Displays,ordered_mask, below_union,hx,hy,Finset.singleton_union,Finset.card_pair hne]
    exact ⟨rfl,pair_shape _ _ hne⟩
  exact ⟨fun hs => hs.unique ht he,fun hs => hs.symm ▸ he⟩

theorem reward_eq (ht : t.On n) (hp : (orderedJoin x y) ∈ t.nodes)
    (hm : m ≤ 4) (p : Pair m) (hv : p ∈ pairs m)
    (hx : below q x.mask = {p.1.castLE hm}) (hy : below q y.mask = {p.2.castLE hm}) :
    reward u p = (if Shows q t .xy then 1 else 0) - (if Shows q t u then 1 else 0) := by
  simp only [reward, first_pair_forces ht hp hm p hv hx hy, eq_comm (a := resolves p)]

end LocusQuartets.Kingman.Bounded
