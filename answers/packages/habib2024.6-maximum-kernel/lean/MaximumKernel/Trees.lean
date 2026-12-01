import MaximumKernel.Defs

set_option autoImplicit false

namespace MaximumKernel
open Finset

variable {α : Type*} [DecidableEq α]

theorem laminar_inter {C D S : Finset α} (h : Laminar C D) :
    Laminar (C ∩ S) (D ∩ S) := by
  rcases h with h | h | h
  · exact Or.inl (h.mono Finset.inter_subset_left Finset.inter_subset_left)
  · exact Or.inr (Or.inl (Finset.inter_subset_inter_right h))
  · exact Or.inr (Or.inr (Finset.inter_subset_inter_right h))

theorem trace_trace (H : Family α) {X S : Finset α} (h : S ⊆ X) :
    trace (trace H X) S = trace H S := by
  have hi (B : Finset α) : (B ∩ X) ∩ S = B ∩ S := by
    ext x
    simp only [Finset.mem_inter]
    constructor
    · tauto
    · intro hx; exact ⟨⟨hx.1, h hx.2⟩, hx.2⟩
  ext C
  constructor
  · rintro ⟨B, ⟨A, hA, rfl⟩, hB⟩
    exact ⟨A, hA, (hi A).symm.trans hB⟩
  · rintro ⟨B, hB, rfl⟩
    exact ⟨B ∩ X, ⟨B, hB, rfl⟩, hi B⟩

theorem hierarchy_trace {X S : Finset α} {H : Family α}
    (hH : Hierarchy X H) (hS : S ⊆ X) : Hierarchy S (trace H S) := by
  constructor
  · rintro C ⟨B, hB, rfl⟩; exact Finset.inter_subset_right
  · exact ⟨∅, hH.empty_mem, by simp⟩
  · exact ⟨X, hH.full_mem, Finset.inter_eq_right.mpr hS⟩
  · intro x hx
    exact ⟨{x}, hH.singleton_mem x (hS hx), by simp [hx]⟩
  · rintro C ⟨B, hB, rfl⟩ D ⟨E, hE, rfl⟩
    exact laminar_inter (hH.laminar B hB E hE)

theorem hierarchy_join {X A : Finset α} {H K : Family α}
    (hX : Hierarchy X H) (hA : Hierarchy A K) (hd : Disjoint X A) :
    Hierarchy (X ∪ A) (join (X ∪ A) H K) := by
  have hs : ∀ C ∈ join (X ∪ A) H K, C ⊆ X ∪ A := by
    intro C hC
    rcases hC with hC | hC | rfl
    · exact (hX.supported C hC).trans Finset.subset_union_left
    · exact (hA.supported C hC).trans Finset.subset_union_right
    · exact Finset.Subset.refl _
  refine ⟨hs, Or.inl hX.empty_mem, Or.inr (Or.inr rfl), ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Or.inl (hX.singleton_mem x hx)
    · exact Or.inr (Or.inl (hA.singleton_mem x hx))
  · intro C hC D hD
    have hCs := hs C hC
    have hDs := hs D hD
    rcases hC with hC | hC | rfl <;> rcases hD with hD | hD | rfl
    · exact hX.laminar C hC D hD
    · exact Or.inl (hd.mono (hX.supported C hC) (hA.supported D hD))
    · exact Or.inr (Or.inl hCs)
    · exact Or.inl (hd.symm.mono (hA.supported C hC) (hX.supported D hD))
    · exact hA.laminar C hC D hD
    · exact Or.inr (Or.inl hCs)
    · exact Or.inr (Or.inr hDs)
    · exact Or.inr (Or.inr hDs)
    · exact Or.inr (Or.inl (Finset.Subset.refl _))

/-- Two splits oriented away from one taxon are laminar. -/
theorem oriented_laminar {U : Finset α} {H : Family α}
    (hH : Hierarchy U H) {a : α} (ha : a ∈ U) {C D : Finset α}
    (hC : C ∈ cuts U H) (hD : D ∈ cuts U H) (haC : a ∉ C) (haD : a ∉ D) :
    Laminar C D := by
  rcases hC with hC | ⟨B, hB, rfl⟩
  · rcases hD with hD | ⟨E, hE, rfl⟩
    · exact hH.laminar C hC D hD
    · have haE : a ∈ E := by
        by_contra h; exact haD (Finset.mem_sdiff.mpr ⟨ha, h⟩)
      rcases hH.laminar C hC E hE with hd | h | h
      · right; left
        intro x hx
        exact Finset.mem_sdiff.mpr ⟨hH.supported C hC hx,
          fun he => Finset.disjoint_left.mp hd hx he⟩
      · left
        apply Finset.disjoint_left.mpr
        intro x hx he
        exact (Finset.mem_sdiff.mp he).2 (h hx)
      · exact False.elim (haC (h haE))
  · have haB : a ∈ B := by
      by_contra h; exact haC (Finset.mem_sdiff.mpr ⟨ha, h⟩)
    rcases hD with hD | ⟨E, hE, rfl⟩
    · rcases hH.laminar B hB D hD with hd | h | h
      · right; right
        intro x hx
        exact Finset.mem_sdiff.mpr ⟨hH.supported D hD hx,
          fun hb => Finset.disjoint_left.mp hd hb hx⟩
      · exact False.elim (haD (h haB))
      · left
        apply Finset.disjoint_left.mpr
        intro x hx hd
        exact (Finset.mem_sdiff.mp hx).2 (h hd)
    · have haE : a ∈ E := by
        by_contra h; exact haD (Finset.mem_sdiff.mpr ⟨ha, h⟩)
      rcases hH.laminar B hB E hE with hd | h | h
      · exact False.elim (Finset.disjoint_left.mp hd haB haE)
      · right; right
        intro x hx
        rcases Finset.mem_sdiff.mp hx with ⟨hu, he⟩
        exact Finset.mem_sdiff.mpr ⟨hu, fun hb => he (h hb)⟩
      · right; left
        intro x hx
        rcases Finset.mem_sdiff.mp hx with ⟨hu, hb⟩
        exact Finset.mem_sdiff.mpr ⟨hu, fun he => hb (h he)⟩

theorem hierarchy_rootOn {U X : Finset α} {H : Family α}
    (hH : Hierarchy U H) (hX : X ⊆ U) {a : α} (ha : a ∈ U) (haX : a ∉ X) :
    Hierarchy X (rootOn U H a X) := by
  constructor
  · rintro C ⟨B, hB, rfl⟩; exact Finset.inter_subset_right
  · exact ⟨∅, ⟨Or.inl hH.empty_mem, by simp⟩, by simp⟩
  · refine ⟨U \ {a}, ⟨Or.inr ⟨{a}, hH.singleton_mem a ha, rfl⟩, by simp⟩, ?_⟩
    ext x
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · tauto
    · intro hx
      exact ⟨⟨hX hx, fun he => haX (he ▸ hx)⟩, hx⟩
  · intro x hx
    have hax : a ≠ x := by intro h; exact haX (h.symm ▸ hx)
    refine ⟨{x}, ⟨Or.inl (hH.singleton_mem x (hX hx)), by simp [hax]⟩, ?_⟩
    simp [hx]
  · rintro C ⟨B, ⟨hB, haB⟩, rfl⟩ D ⟨E, ⟨hE, haE⟩, rfl⟩
    exact laminar_inter (oriented_laminar hH ha hB hE haB haE)

theorem trace_rootOn (U X : Finset α) (H : Family α) (a : α)
    {S : Finset α} (hS : S ⊆ X) :
    trace (rootOn U H a X) S = rootOn U H a S :=
  trace_trace _ hS

/-- Equality of restricted unrooted trees preserves their rooting at a retained leaf. -/
theorem rootOn_of_cutTrace {U S V : Finset α} {H K : Family α} {a : α}
    (ha : a ∈ S) (hV : V ⊆ S)
    (h : cutTrace U H S = cutTrace U K S) : rootOn U H a V = rootOn U K a V := by
  have one {H K : Family α} (heq : cutTrace U H S = cutTrace U K S) :
      rootOn U H a V ⊆ rootOn U K a V := by
    rintro C ⟨B, ⟨hB, haB⟩, hBC⟩
    have hb : B ∩ S ∈ cutTrace U H S := ⟨B, hB, rfl⟩
    rw [heq] at hb
    obtain ⟨E, hE, hEB⟩ := hb
    have hae : a ∉ E := by
      intro hae
      have hae' : a ∈ E ∩ S := Finset.mem_inter.mpr ⟨hae, ha⟩
      rw [hEB] at hae'
      exact haB (Finset.mem_inter.mp hae').1
    refine ⟨E, ⟨hE, hae⟩, ?_⟩
    have eqi : E ∩ V = B ∩ V := by
      ext x
      constructor
      · intro hx
        rcases Finset.mem_inter.mp hx with ⟨he, hv⟩
        have hh : x ∈ E ∩ S := Finset.mem_inter.mpr ⟨he, hV hv⟩
        rw [hEB] at hh
        exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hh).1, hv⟩
      · intro hx
        rcases Finset.mem_inter.mp hx with ⟨hb, hv⟩
        have hh : x ∈ B ∩ S := Finset.mem_inter.mpr ⟨hb, hV hv⟩
        rw [← hEB] at hh
        exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hh).1, hv⟩
    exact eqi.trans hBC
  exact Set.Subset.antisymm (one h) (one h.symm)

theorem rootOn_join {X A V : Finset α} {H K : Family α}
    (hH : Hierarchy X H) (hK : Hierarchy A K) (hd : Disjoint X A)
    (hV : V ⊆ X) {a : α} (ha : a ∈ A) :
    rootOn (X ∪ A) (join (X ∪ A) H K) a V = trace H V := by
  have hanX : a ∉ X := fun hx => Finset.disjoint_left.mp hd hx ha
  have haU : a ∈ X ∪ A := Finset.mem_union_right _ ha
  have empty_trace : (∅ : Finset α) ∈ trace H V := ⟨∅, hH.empty_mem, by simp⟩
  have full_trace : V ∈ trace H V := ⟨X, hH.full_mem, Finset.inter_eq_right.mpr hV⟩
  have disj (B : Finset α) (hb : B ∈ K) : Disjoint B V :=
    hd.symm.mono (hK.supported B hb) hV
  ext C
  constructor
  · rintro ⟨B, ⟨hB, haB⟩, hBC⟩
    rcases hB with hB | ⟨E, hE, rfl⟩
    · rcases hB with hB | hB | rfl
      · exact ⟨B, hB, hBC⟩
      · have he : B ∩ V = ∅ := Finset.disjoint_iff_inter_eq_empty.mp (disj B hB)
        exact hBC ▸ (he.symm ▸ empty_trace)
      · exact False.elim (haB haU)
    · rcases hE with hE | hE | rfl
      · have hae : a ∉ E := fun he => hanX (hH.supported E hE he)
        exact False.elim (haB (Finset.mem_sdiff.mpr ⟨haU, hae⟩))
      · have he : ((X ∪ A) \ E) ∩ V = V := by
          ext x
          constructor
          · exact fun hx => (Finset.mem_inter.mp hx).2
          · intro hx
            exact Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr
              ⟨Finset.mem_union_left _ (hV hx),
                fun he => Finset.disjoint_left.mp (disj E hE) he hx⟩, hx⟩
        exact hBC ▸ (he.symm ▸ full_trace)
      · have he : ((X ∪ A) \ (X ∪ A)) ∩ V = ∅ := by simp
        exact hBC ▸ (he.symm ▸ empty_trace)
  · rintro ⟨B, hB, hBC⟩
    exact ⟨B, ⟨Or.inl (Or.inl hB), fun hb => hanX (hH.supported B hB hb)⟩, hBC⟩

/-- Join and leaf restriction commute when all anchors are retained. -/
theorem join_trace_congr {X A V : Finset α} {H J K : Family α}
    (hH : Hierarchy X H) (hJ : Hierarchy X J) (hK : Hierarchy A K)
    (hd : Disjoint X A) (hV : V ⊆ X) (h : trace H V = trace J V) :
    trace (join (X ∪ A) H K) (V ∪ A) =
      trace (join (X ∪ A) J K) (V ∪ A) := by
  have old (B : Finset α) (hB : B ⊆ X) : B ∩ (V ∪ A) = B ∩ V := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨hb, hv | ha⟩
      · exact ⟨hb, hv⟩
      · exact False.elim (Finset.disjoint_left.mp hd (hB hb) ha)
    · intro hx; exact ⟨hx.1, Or.inl hx.2⟩
  have one {H J : Family α} (hsH : Hierarchy X H) (hsJ : Hierarchy X J)
      (heq : trace H V = trace J V) :
      trace (join (X ∪ A) H K) (V ∪ A) ⊆ trace (join (X ∪ A) J K) (V ∪ A) := by
    rintro C ⟨B, hB, hBC⟩
    rcases hB with hB | hB | rfl
    · have hb : B ∩ V ∈ trace H V := ⟨B, hB, rfl⟩
      rw [heq] at hb
      obtain ⟨E, hE, hEB⟩ := hb
      refine ⟨E, Or.inl hE, ?_⟩
      exact (old E (hsJ.supported E hE)).trans
        (hEB.trans ((old B (hsH.supported B hB)).symm.trans hBC))
    · exact ⟨B, Or.inr (Or.inl hB), hBC⟩
    · exact ⟨X ∪ A, Or.inr (Or.inr rfl), hBC⟩
  exact Set.Subset.antisymm (one hH hJ h) (one hJ hH h.symm)

theorem cutTrace_of_trace {U S : Finset α} {H K : Family α}
    (hS : S ⊆ U) (h : trace H S = trace K S) : cutTrace U H S = cutTrace U K S := by
  have comp (B : Finset α) : (U \ B) ∩ S = S \ (B ∩ S) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    constructor
    · intro hx; exact ⟨hx.2, fun hb => hx.1.2 hb.1⟩
    · intro hx
      exact ⟨⟨hS hx.1, fun hb => hx.2 ⟨hb, hx.1⟩⟩, hx.1⟩
  have one {H K : Family α} (heq : trace H S = trace K S) :
      cutTrace U H S ⊆ cutTrace U K S := by
    rintro C ⟨B, hB, hBC⟩
    rcases hB with hB | ⟨E, hE, rfl⟩
    · have hb : B ∩ S ∈ trace K S := heq ▸ ⟨B, hB, rfl⟩
      obtain ⟨E, hE, hEB⟩ := hb
      exact ⟨E, Or.inl hE, hEB.trans hBC⟩
    · have he : E ∩ S ∈ trace K S := heq ▸ ⟨E, hE, rfl⟩
      obtain ⟨F, hF, hFE⟩ := he
      refine ⟨U \ F, Or.inr ⟨F, hF, rfl⟩, ?_⟩
      rw [comp F, hFE, ← comp E]
      exact hBC
  exact Set.Subset.antisymm (one h) (one h.symm)

/-- A cut family contains both sides of each split. -/
theorem cuts_complement {U C : Finset α} {H : Family α}
    (hH : ∀ B ∈ H, B ⊆ U) (hC : C ∈ cuts U H) : U \ C ∈ cuts U H := by
  rcases hC with hC | ⟨B, hB, rfl⟩
  · exact Or.inr ⟨C, hC, rfl⟩
  · rw [Finset.sdiff_sdiff_eq_self (hH B hB)]
    exact Or.inl hB

/-- The sides oriented away from one taxon determine the entire restricted
split family: the other sides are their complements in the retained set. -/
theorem cutTrace_of_rootOn {U S : Finset α} {H K : Family α} {a : α}
    (hH : ∀ B ∈ H, B ⊆ U) (hK : ∀ B ∈ K, B ⊆ U) (hS : S ⊆ U)
    (h : rootOn U H a (S \ {a}) = rootOn U K a (S \ {a})) :
    cutTrace U H S = cutTrace U K S := by
  have without (B : Finset α) (haB : a ∉ B) :
      B ∩ (S \ {a}) = B ∩ S := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · intro hx; exact ⟨hx.1, hx.2.1⟩
    · intro hx
      exact ⟨hx.1, hx.2, fun hxa => haB (hxa ▸ hx.1)⟩
  have comp (B : Finset α) : (U \ B) ∩ S = S \ (B ∩ S) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    constructor
    · intro hx; exact ⟨hx.2, fun hb => hx.1.2 hb.1⟩
    · intro hx
      exact ⟨⟨hS hx.1, fun hb => hx.2 ⟨hb, hx.1⟩⟩, hx.1⟩
  have one {H K : Family α}
      (hsH : ∀ B ∈ H, B ⊆ U) (hsK : ∀ B ∈ K, B ⊆ U)
      (heq : rootOn U H a (S \ {a}) = rootOn U K a (S \ {a})) :
      cutTrace U H S ⊆ cutTrace U K S := by
    have oriented {B : Finset α} (hB : B ∈ cuts U H) (haB : a ∉ B) :
        ∃ E ∈ cuts U K, E ∩ S = B ∩ S := by
      have hb : B ∩ (S \ {a}) ∈ rootOn U H a (S \ {a}) :=
        ⟨B, ⟨hB, haB⟩, rfl⟩
      rw [heq] at hb
      obtain ⟨E, ⟨hE, haE⟩, hEB⟩ := hb
      exact ⟨E, hE, (without E haE).symm.trans (hEB.trans (without B haB))⟩
    rintro C ⟨B, hB, hBC⟩
    by_cases haB : a ∈ B
    · have haBc : a ∉ U \ B := fun hb => (Finset.mem_sdiff.mp hb).2 haB
      obtain ⟨E, hE, hEB⟩ := oriented (cuts_complement hsH hB) haBc
      refine ⟨U \ E, cuts_complement hsK hE, ?_⟩
      calc
        (U \ E) ∩ S = S \ (E ∩ S) := comp E
        _ = S \ ((U \ B) ∩ S) := congrArg (fun D => S \ D) hEB
        _ = S \ (S \ (B ∩ S)) := by rw [comp B]
        _ = B ∩ S := Finset.sdiff_sdiff_eq_self Finset.inter_subset_right
        _ = C := hBC
    · obtain ⟨E, hE, hEB⟩ := oriented hB haB
      exact ⟨E, hE, hEB.trans hBC⟩
  exact Set.Subset.antisymm (one hH hK h) (one hK hH h.symm)

/-- Equality of unrooted restrictions is equivalent to equality of their
outgroup-rooted restrictions whenever that outgroup is retained. -/
theorem cutTrace_eq_iff_rootOn {U S : Finset α} {H K : Family α} {a : α}
    (hH : Hierarchy U H) (hK : Hierarchy U K) (hS : S ⊆ U) (ha : a ∈ S) :
    cutTrace U H S = cutTrace U K S ↔
      rootOn U H a (S \ {a}) = rootOn U K a (S \ {a}) := by
  constructor
  · exact rootOn_of_cutTrace ha Finset.sdiff_subset
  · exact cutTrace_of_rootOn hH.supported hK.supported hS

theorem cutTrace_eq_iff_trace_rootOn {U S : Finset α} {H K : Family α} {a : α}
    (hH : Hierarchy U H) (hK : Hierarchy U K) (hS : S ⊆ U) (ha : a ∈ S) :
    cutTrace U H S = cutTrace U K S ↔
      trace (rootOn U H a (U \ {a})) (S \ {a}) =
        trace (rootOn U K a (U \ {a})) (S \ {a}) := by
  rw [trace_rootOn U (U \ {a}) H a (Finset.sdiff_subset_sdiff_left {a} hS),
    trace_rootOn U (U \ {a}) K a (Finset.sdiff_subset_sdiff_left {a} hS)]
  exact cutTrace_eq_iff_rootOn hH hK hS ha

/-- Rooting at an outgroup and reattaching its singleton clade is a literal
roundtrip on all split restrictions retaining that outgroup. -/
theorem outgroup_roundtrip {U S : Finset α} {H : Family α} {a : α}
    (hH : Hierarchy U H) (hS : S ⊆ U) (ha : a ∈ S) :
    cutTrace U
      (join U (rootOn U H a (U \ {a})) (trace H {a})) S = cutTrace U H S := by
  have haU : a ∈ U := hS ha
  have hsingle : ({a} : Finset α) ⊆ U := by
    intro x hx
    exact (Finset.mem_singleton.mp hx).symm ▸ haU
  have hU : (U \ {a}) ∪ {a} = U := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro (hx | hxa)
      · exact hx.1
      · exact hxa.symm ▸ haU
    · intro hx
      by_cases hxa : x = a
      · exact Or.inr hxa
      · exact Or.inl ⟨hx, hxa⟩
  have hd : Disjoint (U \ {a}) ({a} : Finset α) := by
    apply Finset.disjoint_left.mpr
    intro x hx hxa
    exact (Finset.mem_sdiff.mp hx).2 hxa
  have hR : Hierarchy (U \ {a}) (rootOn U H a (U \ {a})) :=
    hierarchy_rootOn hH Finset.sdiff_subset haU (by simp)
  have hA : Hierarchy ({a} : Finset α) (trace H {a}) :=
    hierarchy_trace hH hsingle
  have hJ : Hierarchy U (join U (rootOn U H a (U \ {a})) (trace H {a})) := by
    simpa only [hU] using hierarchy_join hR hA hd
  apply cutTrace_of_rootOn hJ.supported hH.supported hS
  have hr := rootOn_join hR hA hd (Finset.sdiff_subset_sdiff_left {a} hS)
    (a := a) (by simp : a ∈ ({a} : Finset α))
  rw [hU] at hr
  exact hr.trans (trace_rootOn U (U \ {a}) H a (Finset.sdiff_subset_sdiff_left {a} hS))

end MaximumKernel
