module
public import LinearGNJ.Defs
public section
namespace LinearGNJ

private theorem cheaper_mono {s t : Finset ℕ} {x y : ℕ} (hs : s ⊆ t) (hxy : x ≤ y) :
    cheaper s x ⊆ cheaper t y := by
  intro k hk
  obtain ⟨hks, hlt⟩ := Finset.mem_filter.mp hk
  exact Finset.mem_filter.mpr ⟨hs hks, lt_of_lt_of_le hlt hxy⟩

theorem cutoff_prunes (b : ℕ) (s kept : Finset ℕ) (sub : kept ⊆ s)
    (cert : ∀ x ∈ s, x ∉ kept → b ≤ kept.card ∧ ∀ y ∈ kept, y < x) :
    Pruning b s kept := by
  refine ⟨sub, ?_⟩
  intro x hx hnot
  obtain ⟨size, before⟩ := cert x hx hnot
  have eq : cheaper kept x = kept := by
    ext y
    constructor
    · intro hy
      exact (Finset.mem_filter.mp hy).1
    · intro hy
      exact Finset.mem_filter.mpr ⟨hy, before y hy⟩
  simpa [eq] using size

theorem merge_pruned (b : ℕ) (s kept future : Finset ℕ) (prune : Pruning b s kept) :
    best b (s ∪ future) = best b (kept ∪ future) := by
  obtain ⟨sub, discarded⟩ := prune
  have nested : kept ∪ future ⊆ s ∪ future := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact Finset.mem_union_left _ (sub h)
    · exact Finset.mem_union_right _ h
  have old : kept ⊆ kept ∪ future := fun _ h => Finset.mem_union_left _ h
  ext x
  simp only [best, Finset.mem_filter]
  constructor
  · rintro ⟨hx, low⟩
    have mem : x ∈ kept ∪ future := by
      rcases Finset.mem_union.mp hx with h | h
      · by_contra hmiss
        have hn : x ∉ kept := fun he => hmiss (old he)
        have hb := discarded x h hn
        have smaller := Finset.card_le_card (cheaper_mono (old.trans nested) (le_refl x))
        omega
      · exact Finset.mem_union_right _ h
    exact ⟨mem, lt_of_le_of_lt (Finset.card_le_card (cheaper_mono nested (le_refl x))) low⟩
  · rintro ⟨hx, low⟩
    have same : cheaper (s ∪ future) x = cheaper (kept ∪ future) x := by
      apply Finset.Subset.antisymm ?_ (cheaper_mono nested (le_refl x))
      intro z hz
      obtain ⟨hzs, hzx⟩ := Finset.mem_filter.mp hz
      apply Finset.mem_filter.mpr
      refine ⟨?_, hzx⟩
      rcases Finset.mem_union.mp hzs with hin | hf
      · by_contra hmiss
        have hn : z ∉ kept := fun he => hmiss (old he)
        have hb := discarded z hin hn
        have smaller := Finset.card_le_card (cheaper_mono old hzx.le)
        omega
      · exact Finset.mem_union_right _ hf
    exact ⟨nested hx, by rwa [same]⟩

theorem stratified_pruning (tiers : Finset ℕ) (quota : ℕ → ℕ) (s kept future : ℕ → Finset ℕ)
    (h : ∀ g ∈ tiers, Pruning (quota g) (s g) (kept g)) :
    diversities tiers quota (fun g => s g ∪ future g) =
      diversities tiers quota (fun g => kept g ∪ future g) := by
  ext x
  simp only [diversities, Finset.mem_biUnion]
  constructor
  · rintro ⟨g, hg, hx⟩
    exact ⟨g, hg, (merge_pruned _ _ _ _ (h g hg)) ▸ hx⟩
  · rintro ⟨g, hg, hx⟩
    exact ⟨g, hg, (merge_pruned _ _ _ _ (h g hg)).symm ▸ hx⟩

theorem share_sum (d groups : ℕ) : groups * (d / groups) + d % groups = d := by
  simpa [Nat.add_comm] using Nat.mod_add_div d groups

theorem one_split (ref parent : Finset ℕ) (e : ℕ) (fresh : e ∉ parent) :
    missing ref (insert e parent) = missing ref parent - (if e ∈ ref then 1 else 0) := by
  unfold missing
  rw [Finset.sdiff_insert]
  by_cases h : e ∈ ref
  · have he : e ∈ ref \ parent := Finset.mem_sdiff.mpr ⟨h, fresh⟩
    simp [h, Finset.card_erase_of_mem he]
  · have he : e ∉ ref \ parent := fun hm => h (Finset.mem_sdiff.mp hm).1
    simp [h, Finset.erase_eq_of_notMem he]

theorem interval_lookup (s : Finset ℕ) (lo hi : ℕ) (bounds : s ⊆ Finset.Icc lo hi) :
    s = Finset.Icc lo hi ↔ s.card = (Finset.Icc lo hi).card := by
  constructor
  · rintro rfl
    rfl
  · intro h
    exact Finset.eq_of_subset_of_card_le bounds h.ge

end LinearGNJ
