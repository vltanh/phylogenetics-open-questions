module

public import RestrictedLCA.SupportDefs
public import RestrictedLCA.Normal

@[expose] public noncomputable section

open RestrictedLCA

namespace RestrictedLCAProof

variable {V : Type} [PartialOrder V]

lemma tips_mono {u v : V} (h : u ≤ v) : tips u ⊆ tips v :=
  fun _ hx => ⟨hx.1, hx.2.trans h⟩

lemma tips_compare [Finite V] (tree : TreePaths V) {u v : V} (h : tips u ⊆ tips v) :
    u ≤ v ∨ v ≤ u := by
  obtain ⟨x, hx, hu, hc⟩ := private_tip tree u
  exact (hc v (h ⟨hx, hu⟩).2).symm

theorem tips_join [Finite V] (tree : TreePaths V) (x y : V)
    (hx : IsMin x) (hy : IsMin y) (T : Set V) :
    ClusterJoin (Set.range tips) x y T ↔
      ∃ u, JoinAt Set.univ x y u ∧ T = tips u := by
  constructor
  · rintro ⟨⟨u, rfl⟩, hx', hy', hc⟩
    obtain ⟨v, hv, hm⟩ := (Set.toFinite {v | tips v = tips u}).exists_minimal ⟨u, rfl⟩
    change tips v = tips u at hv
    rw [← hv] at hx' hy' hc ⊢
    refine ⟨v, ⟨Set.mem_univ _, (Set.singleton_subset_iff.mp hx').2,
      (Set.singleton_subset_iff.mp hy').2, fun w _ hwx hwy => ?_⟩, rfl⟩
    have h : tips v ⊆ tips w := hc _ ⟨w, rfl⟩
      (Set.singleton_subset_iff.mpr ⟨hx, hwx⟩) (Set.singleton_subset_iff.mpr ⟨hy, hwy⟩)
    rcases tips_compare tree h with h' | h'
    · exact h'
    exact hm ((Set.Subset.antisymm (tips_mono h') h).trans hv) h'
  · rintro ⟨v, hv, rfl⟩
    refine ⟨⟨v, rfl⟩, Set.singleton_subset_iff.mpr ⟨hx, hv.2.1⟩,
      Set.singleton_subset_iff.mpr ⟨hy, hv.2.2.1⟩, ?_⟩
    rintro _ ⟨w, rfl⟩ h₁ h₂
    exact tips_mono (hv.2.2.2 w (Set.mem_univ _) (Set.singleton_subset_iff.mp h₁).2
      (Set.singleton_subset_iff.mp h₂).2)

theorem tips_order (x y u v : V)
    (hx : IsMin x) (hy : IsMin y) (hu : JoinAt Set.univ x y u) :
    tips u ⊆ tips v ↔ u ≤ v := by
  refine ⟨fun h => hu.2.2.2 v (Set.mem_univ _) (h ⟨hx, hu.2.1⟩).2
    (h ⟨hy, hu.2.2.1⟩).2, tips_mono⟩

lemma sample_pair [Finite V] (x y : V) (h : ∃ u, x ≤ u ∧ y ≤ u) :
    ∃ a b : V, (x ≤ a ∧ y ≤ a) ∧ ∀ S : Set V, a ∈ S → b ∈ S →
      ∀ u, JoinAt S x y u ↔ JoinAt Set.univ x y u := by
  obtain ⟨a, ha, hm⟩ := (Set.toFinite {u | x ≤ u ∧ y ≤ u}).exists_minimal h
  have aux (S : Set V) (hs : a ∈ S) (u : V) (hu : JoinAt S x y u) : u = a :=
    le_antisymm (hu.2.2.2 a hs ha.1 ha.2)
      (hm ⟨hu.2.1, hu.2.2.1⟩ (hu.2.2.2 a hs ha.1 ha.2))
  by_cases le : ∀ w, x ≤ w → y ≤ w → a ≤ w
  · refine ⟨a, a, ha, fun S hs _ u => ⟨fun hu => ?_, fun hu => ?_⟩⟩
    · rw [aux S hs u hu]
      exact ⟨Set.mem_univ _, ha.1, ha.2, fun w _ => le w⟩
    · rw [aux _ (Set.mem_univ _) u hu]
      exact ⟨hs, ha.1, ha.2, fun w _ => le w⟩
  push Not at le
  obtain ⟨b, hb, hb', hn⟩ := le
  refine ⟨a, b, ha, fun S hs ht u => ⟨fun hu => ?_, fun hu => ?_⟩⟩
  · exact (hn ((aux S hs u hu).symm.trans_le (hu.2.2.2 b ht hb hb'))).elim
  · exact (hn ((aux _ (Set.mem_univ _) u hu).symm.trans_le
      (hu.2.2.2 b (Set.mem_univ _) hb hb'))).elim

theorem support_sample [Finite V] (X : Set V) (P : Set (V × V))
    (h : ∀ p ∈ P, ∃ u, p.1 ≤ u ∧ p.2 ≤ u) :
    ∃ S : Set V, X ⊆ S ∧ S.ncard ≤ X.ncard + 2 * P.ncard ∧
      ∀ p ∈ P, (∃ a ∈ S, p.1 ≤ a ∧ p.2 ≤ a) ∧
        ∀ u, JoinAt S p.1 p.2 u ↔ JoinAt Set.univ p.1 p.2 u := by
  choose a b good using fun p : P => sample_pair p.val.1 p.val.2 (h _ p.property)
  let S := X ∪ (Set.range a ∪ Set.range b)
  have bound (f : P → V) : (Set.range f).ncard ≤ P.ncard := by
    rw [← Set.image_univ]
    exact (Set.ncard_image_le (f := f) (Set.finite_univ)).trans (by simp [Set.ncard_univ])
  refine ⟨S, Set.subset_union_left, ?_, fun p hp => ?_⟩
  · exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left
      ((Set.ncard_union_le _ _).trans (by rw [two_mul]; exact Nat.add_le_add (bound a) (bound b))) _)
  · let i : P := ⟨p,hp⟩
    have ha : a i ∈ S := .inr (.inl ⟨i, rfl⟩)
    have hb : b i ∈ S := .inr (.inr ⟨i, rfl⟩)
    exact ⟨⟨a i, ha, (good i).1⟩, (good i).2 _ ha hb⟩

variable {S : Set V}

lemma principal_mono {u v : V} (h : u ≤ v) : principal S u ⊆ principal S v :=
  fun _ hx => ⟨hx.1, hx.2.trans h⟩

theorem principal_order (S : Set V) (u v : V) (hu : u ∈ S) :
    principal S u ⊆ principal S v ↔ u ≤ v :=
  ⟨fun h => (h ⟨hu, le_rfl⟩).2, principal_mono⟩

theorem tagged_private (S : Set V) (hne : S.Nonempty) :
    Private (tagged S) ∧ S ∈ tagged S ∧ (∀ x ∈ S, ({x} : Set V) ∈ tagged S) ∧
      ∀ A ∈ tagged S, A ⊆ S := by
  have sub : ∀ A ∈ tagged S, A ⊆ S := by
    rintro _ (rfl | ⟨x,hx,rfl⟩ | ⟨u,_,rfl⟩)
    · exact Set.Subset.rfl
    · exact Set.singleton_subset_iff.mpr hx
    · exact fun _ h => h.1
  refine ⟨?_, .inl rfl, fun x hx => .inr (.inl ⟨x,hx,rfl⟩), sub⟩
  rintro _ (rfl | ⟨x,_,rfl⟩ | ⟨u,hu,rfl⟩)
  · obtain ⟨x,hx⟩ := hne
    exact ⟨x, hx, fun B hb _ => .inr (sub B hb)⟩
  · exact ⟨x, Set.mem_singleton _, fun _ _ h => .inl (Set.singleton_subset_iff.mpr h)⟩
  refine ⟨u, ⟨hu, le_rfl⟩, ?_⟩
  rintro _ (rfl | ⟨x,_,rfl⟩ | ⟨v,_,rfl⟩) h
  · exact .inl (fun _ hx => hx.1)
  · have he := Set.mem_singleton_iff.mp h
    subst x
    exact .inr (Set.singleton_subset_iff.mpr ⟨hu, le_rfl⟩)
  · exact .inl (principal_mono h.2)

theorem tagged_join (S : Set V) (x y : V) (hx : x ∈ S) (hy : y ∈ S)
    (hub : ∃ a ∈ S, x ≤ a ∧ y ≤ a) (hmin : IsMin x) (T : Set V) :
    ClusterJoin (tagged S) x y T ↔
      ∃ u, JoinAt S x y u ∧ T = principal S u := by
  constructor
  · rintro ⟨ht,hx',hy',low⟩
    have ex : ∃ u ∈ S, T = principal S u := by
      rcases ht with rfl | ⟨a,_,rfl⟩ | h
      · obtain ⟨a,ha,hxa,hya⟩ := hub
        exact ⟨a,ha,Set.Subset.antisymm
          (low _ (.inr (.inr ⟨a,ha,rfl⟩)) (Set.singleton_subset_iff.mpr ⟨hx,hxa⟩)
            (Set.singleton_subset_iff.mpr ⟨hy,hya⟩)) (fun _ h => h.1)⟩
      · have he := Set.mem_singleton_iff.mp (Set.singleton_subset_iff.mp hx')
        subst a
        exact ⟨x,hx,Set.Subset.antisymm (Set.singleton_subset_iff.mpr ⟨hx, le_rfl⟩)
          (Set.subset_singleton_iff.mpr (fun _ h => le_antisymm h.2 (hmin h.2)))⟩
      · exact h
    obtain ⟨u, hu, rfl⟩ := ex
    refine ⟨u, ⟨hu, (Set.singleton_subset_iff.mp hx').2,
      (Set.singleton_subset_iff.mp hy').2, fun w hw h₁ h₂ => ?_⟩, rfl⟩
    exact (principal_order S u w hu).mp (low _ (.inr (.inr ⟨w,hw,rfl⟩))
      (Set.singleton_subset_iff.mpr ⟨hx,h₁⟩) (Set.singleton_subset_iff.mpr ⟨hy,h₂⟩))
  · rintro ⟨u,hu,rfl⟩
    refine ⟨.inr (.inr ⟨u,hu.1,rfl⟩), Set.singleton_subset_iff.mpr ⟨hx,hu.2.1⟩,
      Set.singleton_subset_iff.mpr ⟨hy,hu.2.2.1⟩, ?_⟩
    rintro _ (rfl | ⟨a,ha,rfl⟩ | ⟨w,hw,rfl⟩) h₁ h₂
    · exact fun _ h => h.1
    · have ex := Set.mem_singleton_iff.mp (Set.singleton_subset_iff.mp h₁)
      have ey := Set.mem_singleton_iff.mp (Set.singleton_subset_iff.mp h₂)
      subst a
      have hux := hu.2.2.2 x hx le_rfl ey.le
      exact Set.subset_singleton_iff.mpr (fun _ h =>
        le_antisymm (h.2.trans hux) (hmin (h.2.trans hux)))
    · exact principal_mono (hu.2.2.2 w hw (Set.singleton_subset_iff.mp h₁).2
        (Set.singleton_subset_iff.mp h₂).2)

end RestrictedLCAProof
