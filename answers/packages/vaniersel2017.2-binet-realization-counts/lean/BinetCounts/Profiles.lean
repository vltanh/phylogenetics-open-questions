module

public import BinetCounts.FibreDefs
public import BinetCounts.ParallelBridge

@[expose] public section
namespace BinetCounts

open Finset

variable {E : Edges} {X A B : Taxa}

theorem mem_cuts [DecidableRel E] {m : Mode} :
    (A,B) ∈ cuts E X m ↔ Split E X m.serial A B ∧ m.extra A B := by
  simp only [cuts, mem_filter, mem_product, mem_powerset]
  refine ⟨fun h => h.2, fun h => ⟨?_,h⟩⟩
  rw [← h.1.2.1]
  exact ⟨subset_union_left, subset_union_right⟩

theorem combine_iff (xs ys : List ℕ) (P Q : Edges) (ser : Bool)
    (hp : ∀ a b, P a b → a ∈ xs ∧ b ∈ xs)
    (hq : ∀ a b, Q a b → a ∈ ys ∧ b ∈ ys) :
    Fits E X (xs ++ ys) (combineRel ser xs.toFinset ys.toFinset P Q) ↔
    Split E X ser xs.toFinset ys.toFinset ∧
    Fits E xs.toFinset xs P ∧ Fits E ys.toFinset ys Q := by
  simp only [Fits, List.nodup_append', List.toFinset_append, Split,
    List.disjoint_iff_ne, combineRel, Cross, Finset.disjoint_left, List.mem_toFinset]
  constructor
  · rintro ⟨⟨hx,hy,hd⟩,rfl,hr⟩
    simp only [mem_union, List.mem_toFinset] at hr
    have h : ∀ a, a ∈ xs → a ∉ ys := fun a h₁ h₂ => hd a h₁ a h₂ rfl
    refine ⟨⟨fun {_} => h _, rfl, ?_⟩, ⟨hx,trivial,?_⟩, ⟨hy,trivial,?_⟩⟩
    · intro a ha b hb
      have hr₁ := hr a b
      have hr₂ := hr b a
      grind
    · intro a b
      specialize hr a b
      grind
    · intro a b
      specialize hr a b
      grind
  · rintro ⟨⟨hd,rfl,hc⟩,⟨hx,_,hp'⟩,⟨hy,_,hq'⟩⟩
    refine ⟨⟨hx,hy,?_⟩,rfl,?_⟩
    · intro a ha b hb he
      exact hd ha (he.symm ▸ hb)
    · intro a b
      simp only [mem_union, List.mem_toFinset, hp', hq']
      grind

theorem taxa_ne (n : Net) : n.taxa.Nonempty := by
  obtain ⟨a,ha⟩ := labels_nonempty n
  exact ⟨a,List.mem_toFinset.mpr ha⟩

theorem side_ne (s : Side) : s.taxa.Nonempty := by
  obtain ⟨a,ha⟩ := labels_nonempty s.head
  exact ⟨a,by simp [Side.taxa, ha]⟩

theorem network_taxa {n : Net} (h : networkAt E X n) : n.taxa = X := h.1.2.1

theorem forest_taxa {l : List Net} (h : forestAt E X l) :
    (labelsList l).toFinset = X := h.1.2.1

theorem side_taxa {s : Side} (h : sideAt E X s) : s.taxa = X := by
  simpa only [Side.taxa, labelsList] using h.1.2.1

theorem fit_leaf [DecidableRel E] (a : ℕ) :
    networkAt E X (.leaf a) ↔ a ∈ leafLabels E X := by
  simp only [networkAt, Fits, Net.Canonical, Net.labels, Net.rel, leafLabels,
    mem_filter, List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
  constructor
  · rintro ⟨⟨_,rfl,h⟩,_⟩
    exact ⟨mem_singleton_self _,rfl,fun ha => (h a a).mpr ⟨by simp,by simp,ha⟩⟩
  · rintro ⟨_,rfl,ha⟩
    simp [ha]

theorem fit_fork [DecidableRel E] (l r : Net) :
    networkAt E X (.fork l r) ↔ (l.taxa,r.taxa) ∈ cuts E X .fork ∧
      networkAt E l.taxa l ∧ networkAt E r.taxa r := by
  have h := combine_iff (E := E) (X := X) l.labels r.labels l.rel r.rel false
    (fun _ _ => rel_mem_labels l) (fun _ _ => rel_mem_labels r)
  have hs : combineRel false l.taxa r.taxa l.rel r.rel = fun a b => l.rel a b ∨ r.rel a b := by
    funext a b
    simp [combineRel]
  change Fits E X (l.labels ++ r.labels) (combineRel false l.taxa r.taxa l.rel r.rel) ↔ _ at h
  rw [hs] at h
  simp only [networkAt, Net.Canonical, Net.labels, show (Net.fork l r).rel =
      (fun a b => l.rel a b ∨ r.rel a b) by funext a b; rw [Net.rel],
    h, mem_cuts, Mode.serial, Mode.extra]
  unfold Net.taxa
  have hn := taxa_ne r
  unfold Net.taxa at hn
  tauto

theorem fit_cons [DecidableRel E] (n : Net) (l : List Net) :
    forestAt E X (n :: l) ↔ (n.taxa,(labelsList l).toFinset) ∈ cuts E X .cons ∧
      networkAt E n.taxa n ∧ forestAt E (labelsList l).toFinset l := by
  have h := combine_iff (E := E) (X := X) n.labels (labelsList l) n.rel (relList l) false
    (fun _ _ => rel_mem_labels n) (fun _ _ => relList_mem_labels l)
  have hs : combineRel false n.labels.toFinset (labelsList l).toFinset n.rel (relList l) =
      relList (n :: l) := by
    funext a b
    simp [combineRel, relList]
  rw [hs] at h
  simp only [forestAt, networkAt, labelsList, canonicalList, h, mem_cuts, Mode.serial, Mode.extra]
  have hn := taxa_ne n
  unfold Net.taxa at *
  tauto

theorem fit_side [DecidableRel E] (h : Net) (l r : List Net) :
    sideAt E X ⟨h,l,r⟩ ↔
    ((labelsList (h :: l)).toFinset,(labelsList r).toFinset) ∈ cuts E X .sides ∧
    forestAt E (labelsList (h :: l)).toFinset (h :: l) ∧
    forestAt E (labelsList r).toFinset r := by
  have ht := combine_iff (E := E) (X := X) (labelsList (h :: l)) (labelsList r)
    (relList (h :: l)) (relList r) false (fun _ _ => relList_mem_labels _)
    (fun _ _ => relList_mem_labels _)
  have hs : combineRel false (labelsList (h :: l)).toFinset (labelsList r).toFinset
      (relList (h :: l)) (relList r) = fun a b => relList (h :: l) a b ∨ relList r a b := by
    funext a b
    simp [combineRel]
  rw [hs] at ht
  simp only [sideAt, forestAt, ht, mem_cuts, Mode.serial, Mode.extra]
  tauto

theorem fit_gall [DecidableRel E] (s : Side) (n : Net) :
    networkAt E X (s.attach n) ↔ (s.taxa,n.taxa) ∈ cuts E X .gall ∧
      sideAt E s.taxa s ∧ networkAt E n.taxa n := by
  let R := fun a b => relList (s.head :: s.leftTail) a b ∨ relList s.right a b
  have hR : ∀ a b, R a b → a ∈ labelsList (s.head :: s.leftTail) ++ labelsList s.right ∧
      b ∈ labelsList (s.head :: s.leftTail) ++ labelsList s.right := by
    intro a b h
    simp only [List.mem_append]
    rcases h with h | h
    · obtain ⟨ha,hb⟩ := relList_mem_labels _ h
      exact ⟨.inl ha,.inl hb⟩
    · obtain ⟨ha,hb⟩ := relList_mem_labels _ h
      exact ⟨.inr ha,.inr hb⟩
  have ht := combine_iff (E := E) (X := X)
    (labelsList (s.head :: s.leftTail) ++ labelsList s.right) n.labels R n.rel true
    hR (fun _ _ => rel_mem_labels _)
  have hs : combineRel true (labelsList (s.head :: s.leftTail) ++ labelsList s.right).toFinset
      n.labels.toFinset R n.rel = (s.attach n).rel := by
    funext a b
    simp only [combineRel, Side.attach, Net.rel, Side.taxa, Net.taxa, R, relList, labelsList]
    exact propext (by tauto)
  rw [hs] at ht
  have hn := taxa_ne n
  have hsi := side_ne s
  simp only [networkAt, sideAt, mem_cuts, Mode.serial, Mode.extra, Side.attach, Net.Canonical,
    Net.labels, labelsList, canonicalList, Side.taxa, Net.taxa, R] at *
  rw [ht]
  tauto

end BinetCounts
