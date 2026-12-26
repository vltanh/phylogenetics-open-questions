module

public import OrdinalLCA.Guards

open scoped Classical Topology

@[expose] public noncomputable section

namespace OrdinalLCA

open Finset

variable {n h g : ℕ} {E : Edges n} {width : Fin h → ℕ}
  {label : Leaf width g ↪ Fin n} {u : (i : Fin h) → Fin (width i) → Fin n}

private def sources (u : (i : Fin h) → Fin (width i) → Fin n)
    (i : Fin h) : Finset (Fin n) := univ.image (u i)

private lemma distinct (hs : specified E label u) (i : Fin h)
    (j l : Fin (width i)) (he : Below E (u i j) (u i l)) : j = l := by
  by_contra hn
  exact hs.2.2.2 i j l hn ((hs.2.1 i j).2.1.trans he)

private lemma source_card (hs : specified E label u) (i : Fin h) :
    (sources u i).card = width i := by
  have hi : Function.Injective (u i) := by
    intro j l hj
    exact distinct hs i j l (by rw [hj]; exact Below.refl _)
  simp [sources, card_image_of_injective _ hi]

private lemma anti (hs : specified E label u) (i : Fin h) :
    separate E (sources u i) := by
  intro a ha b hb hle
  obtain ⟨j, _, rfl⟩ := mem_image.mp ha
  obtain ⟨l, _, rfl⟩ := mem_image.mp hb
  exact congrArg _ (distinct hs i j l hle)

private lemma down (hs : specified E label u) {i k : Fin h} (hik : i < k) :
    ∀ a ∈ sources u i, ∀ b ∈ sources u k, Below E b a ∧ b ≠ a := by
  intro a ha b hb
  obtain ⟨j, _, rfl⟩ := mem_image.mp ha
  obtain ⟨l, _, rfl⟩ := mem_image.mp hb
  exact hs.2.2.1 i k j l hik

private lemma focus (hs : specified E label u) (i : Fin h) :
    ∀ a ∈ sources u i, Below E (label .focus) a := by
  intro a ha
  obtain ⟨j, _, rfl⟩ := mem_image.mp ha
  exact (hs.2.1 i j).1

theorem ordinal_lower {n h g : ℕ} (width : Fin h → ℕ) (positive : ∀ i, 0 < width i)
    (E : Edges n) (top : Topological E) (label : Leaf width g ↪ Fin n)
    (u : (i : Fin h) → Fin (width i) → Fin n) (hs : specified E label u) :
    reticulationBound width ≤ branchMass E ∧
    ∀ cap : ℕ, 2 ≤ cap → (∀ v, indegree E v ≤ cap) →
      (∑ i, mergerQuota cap (width i)) ≤ (hybrids E).card := by
  have ex (i : Fin h) : ∃ z, (∀ a ∈ sources u i, Below E z a) ∧
      ∀ j, i < j → ∀ b ∈ sources u j, Below E z b → z = b := by
    by_cases hi : i.val + 1 < h
    · let k : Fin h := ⟨i.val + 1, hi⟩
      let z := u k ⟨0, positive k⟩
      have hz : z ∈ sources u k := mem_image_of_mem _ (mem_univ _)
      refine ⟨z, (fun a ha => (down hs (show i < k from Nat.lt_succ_self _) a ha z hz).1), ?_⟩
      intro j hij b hb hzb
      have hkj : k ≤ j := hij
      rcases eq_or_lt_of_le hkj with he | hlt
      · subst j
        exact anti hs k _ hz _ hb hzb
      · obtain ⟨hbz, hne⟩ := down hs hlt z hz b hb
        exact False.elim (hne (hbz.eq hzb top))
    · exact ⟨_, focus hs i, fun j hj => by omega⟩
  choose z hz ha using ex
  simpa only [reticulationBound, source_card hs] using
    packing_costs E top (sources u) z (anti hs) hz ha

private lemma no_marker (top : Topological E) (hs : specified E label u) (i : Fin h)
    {m : Fin n} (hm : m ∈ guardPool E (sources u i) (label .focus))
    (k : Fin h) (j : Fin (width k)) :
    ¬ privateTip E m (label (.marker k j)) := by
  intro ht
  have hmk := (hs.2.1 k j).2.2 m (pool_iff.mp hm).2.1 ht.2.1
  have hj : u k j ∈ sources u k := mem_image_of_mem _ (mem_univ _)
  rcases lt_trichotomy k i with hlt | he | hgt
  · obtain ⟨b, hb, hmb, _⟩ := (pool_iff.mp hm).2.2.1
    obtain ⟨hbj, hne⟩ := down hs hlt _ hj b hb
    exact hne (hbj.eq (hmk.trans hmb) top)
  · subst k
    exact pool_not_above top (anti hs i) hm _ hj hmk
  · apply pool_tip top (anti hs i) hm ht
    exact fun a ha => (hs.2.1 k j).2.1.trans (down hs hgt a ha _ hj).1

theorem capped_guards {n h g : ℕ} (width : Fin h → ℕ)
    (E : Edges n) (top : Topological E) (tree : TreeChild E)
    (label : Leaf width g ↪ Fin n) (u : (i : Fin h) → Fin (width i) → Fin n)
    (hs : specified E label u) (cap : ℕ) (hc : 2 ≤ cap) (degree : ∀ v, indegree E v ≤ cap) :
    (∑ i, guardQuota cap (width i)) ≤ g := by
  let r := fun i => guardPool E (sources u i) (label .focus)
  have hd : (↑(univ : Finset (Fin h)) : Set (Fin h)).PairwiseDisjoint r := by
    intro i _ j _ hn
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · exact disjoint_pool fun _ ha _ hb => (down hs hlt _ ha _ hb).1
    · exact (disjoint_pool fun _ ha _ hb => (down hs hgt _ ha _ hb).1).symm
  choose t ht using tree_tip top tree
  let extras := univ.image (fun j => label (.extra j))
  have hf : Set.MapsTo t (↑(univ.biUnion r)) (↑extras) := by
    intro m hm
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hm
    obtain ⟨a, ha⟩ := (hs.1 (t m)).mp (ht m).1
    have ht' : privateTip E m (label a) := ha.symm ▸ ht m
    cases a with
    | focus => exact False.elim (pool_tip top (anti hs i) hi ht' (focus hs i))
    | marker k j => exact False.elim (no_marker top hs i hi k j ht')
    | extra j => exact mem_image.mpr ⟨j, mem_univ _, ha⟩
  have hm (m) (he : m ∈ univ.biUnion r) : 2 ≤ indegree E m := by
    obtain ⟨_, _, hi⟩ := mem_biUnion.mp he
    exact (pool_iff.mp hi).1
  have hi : Set.InjOn t (↑(univ.biUnion r)) := by
    intro a ha b hb he
    exact private_unique top (hm _ ha) (hm _ hb) (ht a) (he.symm ▸ ht b)
  calc
    _ ≤ ∑ i, (r i).card := by
      apply sum_le_sum
      intro i _
      rw [← source_card hs i]
      exact pool_mass top (anti hs i) (focus hs i) cap hc degree
    _ = _ := (card_biUnion hd).symm
    _ ≤ extras.card := card_le_card_of_injOn t hf hi
    _ ≤ g := card_image_le.trans (by simp)

lemma necessary {h g : ℕ} {width : Fin h → ℕ} (hreal : NativeNormal width g) :
    guardBound width ≤ g := by
  obtain ⟨_, root, E, label, u, hb, hs⟩ := hreal
  have hdeg : ∀ v, indegree E v ≤ 2 := by
    intro v
    by_cases he : v = root
    · rw [he, hb.2.1]
      decide
    · have hv := hb.2.2.2.1 v he
      omega
  simpa [guardQuota, guardBound] using
    capped_guards width E hb.1 hb.2.2.2.2.1 label u hs 2 (by decide) hdeg

end OrdinalLCA
