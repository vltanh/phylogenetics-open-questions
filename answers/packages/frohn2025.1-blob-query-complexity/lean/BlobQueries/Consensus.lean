module

public import BlobQueries.ConsensusDefs

@[expose] public section

noncomputable section

namespace BlobQueries.Consensus

open Finset

variable {α H : Type} [DecidableEq α]

variable {F : H → Tree α} {Y A B i j k : Finset α} {P : Finset (Finset α)} {r x : α}

@[simp] theorem mem_consensus : A ∈ consensus F Y ↔ Cut F Y A := by
  classical
  simp only [consensus, mem_filter, mem_powerset]
  exact ⟨And.right, fun h => ⟨h.sub,h⟩⟩

theorem Cut.opposite (ha : Cut F Y A) : Cut F Y (Y \ A) where
  sub := sdiff_subset
  pos := ha.neg
  neg := by rw [Finset.sdiff_sdiff_eq_self ha.sub]; exact ha.pos
  evidence h := by
    obtain ⟨S, hs, hw⟩ := ha.evidence h
    obtain ⟨T, ht, ho⟩ := (F h).opposite S hs
    exact ⟨T, ht, fun z hz => by simp [ho, hz, hw z hz]⟩

theorem cut_leaf (F : H → Tree α) (hr : r ∈ Y) (hk : 2 ≤ Y.card) : Cut F Y {r} where
  sub := singleton_subset_iff.mpr hr
  pos := singleton_nonempty r
  neg := by
    obtain ⟨z, hz, hn⟩ := exists_mem_ne hk r
    exact ⟨z, mem_sdiff.mpr ⟨hz, by simpa using hn⟩⟩
  evidence h := ⟨{r}, (F h).leaf r, fun _ _ => Iff.rfl⟩

theorem Cut.nested [Nonempty H] (ha : Cut F Y A) (hb : Cut F Y B)
    (hxa : x ∈ A) (hxb : x ∈ B) (hr : r ∈ Y) (hra : r ∉ A) (hrb : r ∉ B) :
    A ⊆ B ∨ B ⊆ A := by
  obtain ⟨h⟩ := ‹Nonempty H›
  obtain ⟨S, hs, hw⟩ := ha.evidence h
  obtain ⟨T, ht, hu⟩ := hb.evidence h
  rcases (F h).nested hs ht ((hw x (ha.sub hxa)).mpr hxa) ((hu x (hb.sub hxb)).mpr hxb)
      ((hw r hr).not.mpr hra) ((hu r hr).not.mpr hrb) with hst | hts
  · exact .inl fun z hz => (hu z (ha.sub hz)).mp (hst ((hw z (ha.sub hz)).mpr hz))
  · exact .inr fun z hz => (hw z (hb.sub hz)).mp (hts ((hu z (hb.sub hz)).mpr hz))

theorem Cut.quartet {a b c d : α} (ha : Cut F Y A)
    (ha₁ : a ∈ A) (ha₂ : b ∈ A) (hb₁ : c ∈ Y \ A) (hb₂ : d ∈ Y \ A) :
    Quartet F a b c d := by
  intro h
  obtain ⟨S, hs, hw⟩ := ha.evidence h
  obtain ⟨hc, hc'⟩ := mem_sdiff.mp hb₁
  obtain ⟨hd, hd'⟩ := mem_sdiff.mp hb₂
  exact ⟨S, hs, (hw _ (ha.sub ha₁)).mpr ha₁, (hw _ (ha.sub ha₂)).mpr ha₂,
    (hw _ hc).not.mpr hc', (hw _ hd).not.mpr hd'⟩

/-- Among tree sides containing both a and c but omitting b, the smallest
one omits every taxon omitted by any of them. -/
theorem Tree.tight (t : Tree α) {a b c : α} {R : α → Prop}
    (hb : R b) (hq : ∀ z, R z → ∃ S ∈ t.sides, a ∈ S ∧ c ∈ S ∧ b ∉ S ∧ z ∉ S) :
    ∃ S ∈ t.sides, a ∈ S ∧ c ∈ S ∧ ∀ z, R z → z ∉ S := by
  let U := t.sides.filter fun S => a ∈ S ∧ c ∈ S ∧ b ∉ S
  obtain ⟨T, ht, ta, tc, tb, _⟩ := hq b hb
  obtain ⟨S, hs, hmin⟩ := exists_min_image U card
    ⟨T, mem_filter.mpr ⟨ht, ta, tc, tb⟩⟩
  obtain ⟨hs', sa, sc, sb⟩ := mem_filter.mp hs
  refine ⟨S, hs', sa, sc, ?_⟩
  intro z hz
  obtain ⟨V, hv, va, vc, vb, vz⟩ := hq z hz
  have hsv : S ⊆ V := by
    rcases t.nested hs' hv sa va sb vb with sub | sub
    · exact sub
    · exact (eq_of_subset_of_card_le sub (hmin V
        (mem_filter.mpr ⟨hv, va, vc, vb⟩))).symm.subset
  exact fun h => vz (hsv h)

/-- `lem:anchors` One anchor on each side suffices to recognize a common split. -/
theorem cut_iff_anchors {a b : α} (F : H → Tree α) (hA : A ⊆ Y)
    (ha : a ∈ A) (hb : b ∈ Y \ A) :
    Cut F Y A ↔ ∀ c ∈ A, c ≠ a → ∀ d ∈ Y \ A, d ≠ b → Quartet F a c b d := by
  refine ⟨fun h _ hc _ _ hd _ => h.quartet ha hc hb hd,
    fun h => ⟨hA, ⟨_, ha⟩, ⟨_, hb⟩, ?_⟩⟩
  intro f
  have left (c) (hc : c ∈ A) :
      ∃ S ∈ (F f).sides, a ∈ S ∧ c ∈ S ∧ ∀ z, z ∈ Y \ A → z ∉ S := by
    apply (F f).tight (R := (· ∈ Y \ A)) hb
    intro d hd
    by_cases hca : c = a
    · subst c
      refine ⟨{a}, (F f).leaf a, mem_singleton_self _, mem_singleton_self _, ?_, ?_⟩
      · exact fun e => (mem_sdiff.mp hb).2 ((mem_singleton.mp e).symm ▸ ha)
      · exact fun e => (mem_sdiff.mp hd).2 ((mem_singleton.mp e).symm ▸ ha)
    by_cases hdb : d = b
    · subst d
      obtain ⟨T, ht, ho⟩ := (F f).opposite _ ((F f).leaf b)
      have hn {z} (hz : z ∈ A) : z ∈ T :=
        (ho z).mpr fun e => (mem_sdiff.mp hb).2 ((mem_singleton.mp e) ▸ hz)
      have hnb : b ∉ T := (ho b).not.mpr (not_not.mpr (mem_singleton_self _))
      exact ⟨T, ht, hn ha, hn hc, hnb, hnb⟩
    exact h c hc hca d hd hdb f
  let U := (F f).sides.filter fun S : Finset α => a ∈ S ∧ ∀ z, z ∈ Y \ A → z ∉ S
  obtain ⟨T, ht, ta, _, tn⟩ := left a ha
  obtain ⟨S, hs, hmax⟩ := exists_max_image U card ⟨T, mem_filter.mpr ⟨ht, ta, tn⟩⟩
  obtain ⟨hs', sa, sn⟩ := mem_filter.mp hs
  refine ⟨S, hs', ?_⟩
  intro z hz
  constructor
  · intro hzs
    by_contra hn
    exact sn z (mem_sdiff.mpr ⟨hz, hn⟩) hzs
  · intro hza
    obtain ⟨V, hv, va, vz, vn⟩ := left z hza
    rcases (F f).nested hv hs' va sa (vn b hb) (sn b hb) with sub | sub
    · exact sub vz
    · exact eq_of_subset_of_card_le sub (hmax V (mem_filter.mpr ⟨hv, va, vn⟩)) |>.symm ▸ vz

end BlobQueries.Consensus
