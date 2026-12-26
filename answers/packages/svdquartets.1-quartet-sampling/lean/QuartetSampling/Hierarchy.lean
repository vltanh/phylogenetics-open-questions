import QuartetSampling.QuartetBridge

namespace QuartetSampling
open Finset

/-- The standard cluster representation of a rooted binary phylogenetic tree. -/
def BinaryHierarchy {α : Type*} [Fintype α] [DecidableEq α]
    (H : Finset (Finset α)) : Prop :=
  univ ∈ H ∧ (∀ x, {x} ∈ H) ∧ (∀ S ∈ H, S.Nonempty) ∧
  (∀ A ∈ H, ∀ B ∈ H, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B) ∧
  (∀ S ∈ H, 2 ≤ S.card → ∃ A ∈ H, ∃ B ∈ H,
    A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = S)

def prefixClade {k : ℕ} (i : Fin k) : Finset (Taxon k) :=
  univ.filter (fun x => x.1 ≤ i)

/-- All clusters of the explicit caterpillar with ternary pendant resolutions. -/
def hierarchy {k : ℕ} (cfg : Configuration k) : Finset (Finset (Taxon k)) :=
  clades cfg ∪ univ.image (fun x : Taxon k => ({x} : Finset (Taxon k)))

def LocalClade {k : ℕ} (cfg : Configuration k) (i : Fin k)
    (S : Finset (Taxon k)) : Prop :=
  S = triple i ∨ S = cherry cfg i ∨ ∃ j : Fin 3, S = {(i,j)}

private def Nested {α : Type*} [DecidableEq α] (A B : Finset α) : Prop :=
  A ⊆ B ∨ B ⊆ A ∨ Disjoint A B

private theorem nested_symm {α : Type*} [DecidableEq α] {A B : Finset α}
    (h : Nested A B) : Nested B A := by
  rcases h with h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr h.symm)

private theorem singleton_nested {α : Type*} [DecidableEq α]
    (x : α) (S : Finset α) : Nested {x} S := by
  by_cases h : x ∈ S
  · exact Or.inl (Finset.singleton_subset_iff.mpr h)
  · exact Or.inr (Or.inr (Finset.disjoint_singleton_left.mpr h))

theorem local_subset {k : ℕ} {cfg : Configuration k} {i : Fin k}
    {S : Finset (Taxon k)} (h : LocalClade cfg i S) : S ⊆ triple i := by
  rcases h with rfl | rfl | ⟨j,rfl⟩
  · exact Finset.Subset.refl _
  · exact cherry_subset cfg i
  · simp

private theorem local_nested {k : ℕ} {cfg : Configuration k} {i j : Fin k}
    {A B : Finset (Taxon k)} (ha : LocalClade cfg i A) (hb : LocalClade cfg j B) :
    Nested A B := by
  by_cases hij : i=j
  · subst j
    rcases ha with rfl | rfl | ⟨a,rfl⟩
    · exact Or.inr (Or.inl (local_subset hb))
    · rcases hb with rfl | rfl | ⟨b,rfl⟩
      · exact Or.inl (cherry_subset cfg i)
      · exact Or.inl (Finset.Subset.refl _)
      · exact nested_symm (singleton_nested _ _)
    · exact singleton_nested _ _
  · exact Or.inr (Or.inr ((triple_disjoint hij).mono (local_subset ha) (local_subset hb)))

private theorem prefix_local_nested {k : ℕ} {cfg : Configuration k} (i j : Fin k)
    {A : Finset (Taxon k)} (ha : LocalClade cfg i A) : Nested A (prefixClade j) := by
  by_cases h : i ≤ j
  · apply Or.inl
    intro x hx
    have hx' : x.1 = i := (mem_triple i x).mp (local_subset ha hx)
    simp [prefixClade,hx',h]
  · apply Or.inr; apply Or.inr
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    have hx'' : x.1 = i := (mem_triple i x).mp (local_subset ha hx)
    exact h (by simpa [prefixClade,hx''] using hx')

theorem hierarchy_cases {k : ℕ} {cfg : Configuration k} {S : Finset (Taxon k)}
    (hS : S ∈ hierarchy cfg) : (∃ i, S = prefixClade i) ∨ ∃ i, LocalClade cfg i S := by
  rcases Finset.mem_union.mp hS with hc | hs
  · rcases Finset.mem_union.mp hc with hb | hc
    · rcases Finset.mem_union.mp hb with ht | hp
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
        exact Or.inr ⟨i,Or.inl rfl⟩
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
        exact Or.inl ⟨i,rfl⟩
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hc
      exact Or.inr ⟨i,Or.inr (Or.inl rfl)⟩
  · obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_image.mp hs
    exact Or.inr ⟨i,Or.inr (Or.inr ⟨j,rfl⟩)⟩

theorem hierarchy_singleton {k : ℕ} (cfg : Configuration k) (x : Taxon k) :
    {x} ∈ hierarchy cfg :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩)

theorem hierarchy_triple {k : ℕ} (cfg : Configuration k) (i : Fin k) :
    triple i ∈ hierarchy cfg :=
  Finset.mem_union_left _ (Finset.mem_union_left _ (triple_mem_backbone i))

theorem hierarchy_cherry {k : ℕ} (cfg : Configuration k) (i : Fin k) :
    cherry cfg i ∈ hierarchy cfg :=
  Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))

theorem hierarchy_prefix {k : ℕ} (cfg : Configuration k) (i : Fin k) :
    prefixClade i ∈ hierarchy cfg :=
  Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)))

theorem triple_subset_prefix {k : ℕ} (i : Fin k) : triple i ⊆ prefixClade i := by
  intro x hx
  simp [prefixClade,(mem_triple i x).mp hx]

theorem prefix_nonempty {k : ℕ} (i : Fin k) : (prefixClade i).Nonempty := by
  exact ⟨(i,0),by simp [prefixClade]⟩

theorem hierarchy_laminar {k : ℕ} (cfg : Configuration k) :
    ∀ A ∈ hierarchy cfg, ∀ B ∈ hierarchy cfg, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B := by
  intro A hA B hB
  rcases hierarchy_cases hA with ⟨i,rfl⟩ | ⟨i,ha⟩ <;>
    rcases hierarchy_cases hB with ⟨j,rfl⟩ | ⟨j,hb⟩
  · rcases le_total i j with hij | hji
    · apply Or.inl; intro x hx; simp only [prefixClade,mem_filter,mem_univ,true_and] at *
      exact hx.trans hij
    · apply Or.inr; apply Or.inl
      intro x hx; simp only [prefixClade,mem_filter,mem_univ,true_and] at *
      exact hx.trans hji
  · exact nested_symm (prefix_local_nested j i hb)
  · exact prefix_local_nested i j ha
  · exact local_nested ha hb

private theorem triple_children {k : ℕ} (cfg : Configuration k) (i : Fin k) :
    ∃ A ∈ hierarchy cfg, ∃ B ∈ hierarchy cfg,
      A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = triple i := by
  refine ⟨cherry cfg i,hierarchy_cherry cfg i,{(i,cfg i)},hierarchy_singleton cfg _,
    ?_,Finset.singleton_nonempty _,?_,?_⟩
  · apply Finset.card_pos.mp; rw [card_cherry]; norm_num
  · simp [cherry]
  · ext x; simp [cherry]

/-- Every configuration is a valid binary phylogenetic hierarchy, not just an abstract
ternary response experiment. Prefix clusters give a fixed caterpillar backbone. -/
theorem gadget_binary_hierarchy {k : ℕ} (hk : 1 ≤ k) (cfg : Configuration k) :
    BinaryHierarchy (hierarchy cfg) := by
  refine ⟨?_,hierarchy_singleton cfg,?_,hierarchy_laminar cfg,?_⟩
  · let i : Fin k := ⟨k-1,by omega⟩
    have hi : prefixClade i = univ := by
      ext x
      simp only [prefixClade,mem_filter,mem_univ,true_and,iff_true]
      have hx := x.1.isLt
      change x.1.val ≤ k-1
      omega
    rw [←hi]
    exact hierarchy_prefix cfg i
  · intro S hS
    rcases hierarchy_cases hS with ⟨i,rfl⟩ | ⟨i,h⟩
    · exact prefix_nonempty i
    · rcases h with rfl | rfl | ⟨j,rfl⟩
      · apply Finset.card_pos.mp; rw [card_triple]; norm_num
      · apply Finset.card_pos.mp; rw [card_cherry]; norm_num
      · exact Finset.singleton_nonempty _
  · intro S hS hcard
    rcases hierarchy_cases hS with ⟨i,rfl⟩ | ⟨i,h⟩
    · by_cases hi : i.val=0
      · have heq : prefixClade i = triple i := by
          ext x
          simp only [prefixClade,mem_filter,mem_univ,true_and,mem_triple]
          constructor
          · intro hx; apply Fin.ext; have hx0 : x.1.val ≤ i.val := hx; omega
          · intro hx; simp [hx]
        rw [heq]
        exact triple_children cfg i
      · let j : Fin k := ⟨i.val-1,by have := i.isLt; omega⟩
        refine ⟨prefixClade j,hierarchy_prefix cfg j,triple i,hierarchy_triple cfg i,
          prefix_nonempty j,?_,?_,?_⟩
        · apply Finset.card_pos.mp; rw [card_triple]; norm_num
        · apply Finset.disjoint_left.mpr
          intro x hx hx'
          have hx1 : x.1 ≤ j := by simpa [prefixClade] using hx
          have hx2 : x.1=i := (mem_triple i x).mp hx'
          rw [hx2] at hx1
          have hh : i.val ≤ i.val-1 := hx1
          omega
        · ext x
          simp only [mem_union,prefixClade,mem_filter,mem_univ,true_and,mem_triple]
          constructor
          · rintro (hx | hx)
            · have hh : x.1.val ≤ i.val-1 := hx
              change x.1.val ≤ i.val
              omega
            · simp [hx]
          · intro hx
            by_cases hxi : x.1=i
            · exact Or.inr hxi
            · apply Or.inl
              have hh : x.1.val ≤ i.val := hx
              have hn : x.1.val ≠ i.val := by intro he; exact hxi (Fin.ext he)
              change x.1.val ≤ i.val-1
              omega
    · rcases h with rfl | rfl | ⟨j,rfl⟩
      · exact triple_children cfg i
      · obtain ⟨a,b,hab,heq⟩ := Finset.card_eq_two.mp (card_cherry cfg i)
        refine ⟨{a},hierarchy_singleton cfg a,{b},hierarchy_singleton cfg b,
          Finset.singleton_nonempty _,Finset.singleton_nonempty _,?_,?_⟩
        · simp [hab]
        · simp [heq]
      · simp at hcard

/-- Adding the leaf clusters, as required in the tree hierarchy, does not change any
quartet split on four distinct taxa. -/
theorem hierarchy_displays_iff {k : ℕ} (cfg : Configuration k)
    (a b c d : Taxon k) (hab : a ≠ b) (hcd : c ≠ d) :
    (∃ S ∈ hierarchy cfg, Separates S a b c d) ↔ Displays cfg a b c d := by
  constructor
  · rintro ⟨S,hS,hs⟩
    rcases Finset.mem_union.mp hS with hS | hS
    · exact ⟨S,hS,hs⟩
    · obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hS
      rcases hs with ⟨ha,hb,_,_⟩ | ⟨hc,hd,_,_⟩
      · exact (hab ((Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm)).elim
      · exact (hcd ((Finset.mem_singleton.mp hc).trans (Finset.mem_singleton.mp hd).symm)).elim
  · rintro ⟨S,hS,hs⟩
    exact ⟨S,Finset.mem_union_left _ hS,hs⟩

private theorem backbone_same_group {k : ℕ} {S : Finset (Taxon k)}
    (hS : S ∈ backbone k) {a b : Taxon k} (hab : a.1=b.1) :
    a ∈ S ↔ b ∈ S := by
  rcases Finset.mem_union.mp hS with ht | hp
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
    simp [hab]
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    simp [hab]

/-- One witnessing quartet identifies the pendant resolution exactly. -/
theorem witnessing_split_iff {k : ℕ} (cfg : Configuration k) (i : Fin k)
    {a b c d : Taxon k} (ha : a ∈ triple i) (hb : b ∈ triple i) (hc : c ∈ triple i)
    (hd : d ∉ triple i) (hac : a ≠ c) (hbc : b ≠ c) :
    Displays cfg a b c d ↔ cfg i=c.2 := by
  have hai : a.1=i := (mem_triple i a).mp ha
  have hbi : b.1=i := (mem_triple i b).mp hb
  have hci : c.1=i := (mem_triple i c).mp hc
  constructor
  · rintro ⟨S,hS,hs⟩
    rcases Finset.mem_union.mp hS with hS | hS
    · have hh : a ∈ S ↔ c ∈ S := backbone_same_group hS (hai.trans hci.symm)
      rcases hs with ⟨ha',_,hc',_⟩ | ⟨hc',_,ha',_⟩
      · exact (hc' (hh.mp ha')).elim
      · exact (ha' (hh.mpr hc')).elim
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hS
      rcases hs with ⟨ha',_,hc',_⟩ | ⟨hc',hd',_,_⟩
      · have hj : j=i := ((mem_triple j a).mp (cherry_subset cfg j ha')).symm.trans hai
        subst j
        have hce : c=(i,cfg i) := by
          by_contra hn
          exact hc' (Finset.mem_erase.mpr ⟨hn,hc⟩)
        exact (congrArg Prod.snd hce).symm
      · have hj : j=i := ((mem_triple j c).mp (cherry_subset cfg j hc')).symm.trans hci
        subst j
        exact (hd (cherry_subset cfg i hd')).elim
  · intro hr
    have hce : c=(i,cfg i) := Prod.ext hci hr.symm
    refine ⟨cherry cfg i,Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),Or.inl ⟨?_,?_,?_,?_⟩⟩
    · apply Finset.mem_erase.mpr
      exact ⟨by simpa [←hce] using hac,ha⟩
    · apply Finset.mem_erase.mpr
      exact ⟨by simpa [←hce] using hbc,hb⟩
    · simp [cherry,hce]
    · exact fun h => hd (cherry_subset cfg i h)

end QuartetSampling
