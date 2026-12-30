module

public import LocusQuartets.Defs

@[expose] public section

namespace LocusQuartets.Geometry

variable {α : Type*}

namespace Compatible

variable {A B : Set α}

theorem refl (A : Set α) : Compatible A A := by
  intro a b c d _ hb _ _ _ hn _ _
  exact hn hb

theorem symm (h : Compatible A B) : Compatible B A := by
  intro a b c d ha hb hc hd ha' hb' hc' hd'
  exact h ha' hc' hb' hd' ha hc hb hd

theorem compl_left (h : Compatible A B) : Compatible Aᶜ B := by
  intro a b c d ha hb hc hd ha' hb' hc' hd'
  exact h (not_not.mp hc) (not_not.mp hd) ha hb hc' hd' ha' hb'

theorem of_subset (h : A ⊆ B) : Compatible A B := by
  intro a b c d _ hb _ _ _ hn _ _
  exact hn (h hb)

theorem of_disjoint (h : Disjoint A B) : Compatible A B := by
  intro a b c d ha _ _ _ ha' _ _ _
  exact Set.disjoint_left.mp h ha ha'

end Compatible

namespace Topology

variable (T : Topology α)

variable {a b c d : α} {A : Set α}

theorem edge_compl (h : T.Edge A) : T.Edge Aᶜ := by
  obtain ⟨ha,hb⟩ := T.proper h
  exact T.maximal hb (by simpa using ha) fun _ hk => (T.compatible h hk).compl_left

theorem pendant (a b : α) (h : a ≠ b) : T.Edge {a} := by
  refine T.maximal ⟨a,rfl⟩ ⟨b, h.symm⟩ ?_
  intro B _ x y z w hx hy _ _ hxb hyb _ _
  rw [Set.mem_singleton_iff.mp hx, ← Set.mem_singleton_iff.mp hy] at hxb
  exact hyb hxb

/-- A proper split is an edge exactly when all its crossing quartets agree with it. -/
theorem edge_iff (A : Set α) (ha : A.Nonempty) (hb : Aᶜ.Nonempty) :
    T.Edge A ↔ ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ∀ c ∉ A, ∀ d ∉ A, c ≠ d →
      T.Displays a b c d := by
  refine ⟨fun h _ hu _ hv _ _ hw _ hx _ => ⟨A,h,hu,hv,hw,hx⟩, ?_⟩
  intro h
  apply T.maximal ha hb
  intro B hB a b c d ha hb hc hd ha' hb' hc' hd'
  obtain ⟨E,hE,h₁,h₂,h₃,h₄⟩ :=
    h a ha b hb (fun e => hb' (e ▸ ha')) c hc d hd (fun e => hd' (e ▸ hc'))
  exact T.compatible hE hB h₁ h₂ h₃ h₄ ha' hb' hc' hd'

theorem cherry_iff (hab : a ≠ b) (ho : ({a,b} : Set α)ᶜ.Nonempty) :
    T.Cherry a b ↔ ∀ c ∉ ({a,b} : Set α), ∀ d ∉ ({a,b} : Set α), c ≠ d →
      T.Displays a b c d := by
  refine ⟨fun h => (T.edge_iff _ ⟨a,by simp⟩ ho).mp h.2 a (by simp) b (by simp) hab, ?_⟩
  intro h
  refine ⟨hab,(T.edge_iff _ ⟨a,by simp⟩ ho).mpr ?_⟩
  intro x hx y hy _ u hu v hv huv
  obtain ⟨E,hE,ha,hb,h₁,h₂⟩ := h u hu v hv huv
  have hsub : ({a,b} : Set α) ⊆ E := Set.insert_subset ha (Set.singleton_subset_iff.mpr hb)
  exact ⟨E,hE,hsub hx,hsub hy,h₁,h₂⟩

/-- Agreement on displayed quartets identifies the entire topology. -/
theorem equal_of_displays {U : Topology α}
    (h : ∀ a b c d, a ≠ b → c ≠ d → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      T.Displays a b c d → U.Displays a b c d) : T = U := by
  have sub : T.side ⊆ U.side := by
    intro A hA
    obtain ⟨ha,hb⟩ := T.proper hA
    apply (U.edge_iff A ha hb).mpr
    intro a ha b hb hab c hc d hd hcd
    exact h a b c d hab hcd (fun e => hc (e ▸ ha)) (fun e => hd (e ▸ ha))
      (fun e => hc (e ▸ hb)) (fun e => hd (e ▸ hb)) ⟨A,hA,ha,hb,hc,hd⟩
  apply Topology.ext
  refine Set.Subset.antisymm sub ?_
  intro A hA
  obtain ⟨ha,hb⟩ := U.proper hA
  exact T.maximal ha hb fun _ hB => U.compatible hA (sub hB)

instance [Finite α] : Finite (Topology α) :=
  Finite.of_injective side fun _ _ h => Topology.ext h

variable {T}

theorem Displays.symm (h : T.Displays a b c d) : T.Displays c d a b := by
  obtain ⟨E,hE,ha,hb,hc,hd⟩ := h
  exact ⟨Eᶜ,T.edge_compl hE,hc,hd,fun hn => hn ha,fun hn => hn hb⟩

theorem Displays.left_ne (h : T.Displays a b c d) : a ≠ c := by
  obtain ⟨_,_,ha,_,hc,_⟩ := h
  exact fun e => hc (e ▸ ha)

theorem Displays.right_ne (h : T.Displays a b c d) : b ≠ d := by
  obtain ⟨_,_,_,hb,_,hd⟩ := h
  exact fun e => hd (e ▸ hb)

theorem Displays.swap_left (h : T.Displays a b c d) : T.Displays b a c d := by
  obtain ⟨E,hE,ha,hb,hc,hd⟩ := h
  exact ⟨E,hE,hb,ha,hc,hd⟩

theorem Displays.swap_right (h : T.Displays a b c d) : T.Displays a b d c := by
  obtain ⟨E,hE,ha,hb,hc,hd⟩ := h
  exact ⟨E,hE,ha,hb,hd,hc⟩

theorem Cherry.symm (h : T.Cherry a b) : T.Cherry b a :=
  ⟨h.1.symm,by rw [Set.pair_comm]; exact h.2⟩

theorem Cherry.displays (h : T.Cherry a b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) : T.Displays a b c d :=
  ⟨{a,b},h.2,by simp,by simp,by simp [hac.symm,hbc.symm],by simp [had.symm,hbd.symm]⟩

private theorem Cherry.mem (h : T.Cherry a b) (he : T.Edge A)
    (hin : A.Nontrivial) (hout : Aᶜ.Nontrivial) (ha : a ∈ A) : b ∈ A := by
  by_contra hb
  obtain ⟨x,hx,hxa⟩ := hin.exists_ne a
  obtain ⟨y,hy,hyb⟩ := hout.exists_ne b
  have hxb : x ≠ b := fun e => hb (e ▸ hx)
  have hya : y ≠ a := fun e => hy (e.symm ▸ ha)
  exact T.compatible he h.2 ha hx hb hy (by simp) (by simp [hxa,hxb])
    (by simp) (by simp [hya,hyb])

/-- No internal edge separates the tips of a cherry. -/
theorem Cherry.together (h : T.Cherry a b) (he : T.Edge A)
    (hin : A.Nontrivial) (hout : Aᶜ.Nontrivial) : a ∈ A ↔ b ∈ A :=
  ⟨h.mem he hin hout,h.symm.mem he hin hout⟩

theorem Displays.not_cross (h : T.Displays a b c d) : ¬ T.Displays a c b d := by
  rintro ⟨S,hS,ha,hc,hb,hd⟩
  obtain ⟨E,hE,ha',hb',hc',hd'⟩ := h
  exact T.compatible hE hS ha' hb' hc' hd' ha hb hc hd

theorem Displays.not_flip (h : T.Displays a b c d) : ¬ T.Displays a d b c := by
  rintro ⟨S,hS,ha,hd,hb,hc⟩
  obtain ⟨E,hE,ha',hb',hc',hd'⟩ := h
  exact T.compatible hE hS ha' hb' hd' hc' ha hb hd hc

variable (T)

/-- The union of edge sides meeting the first set and avoiding the second. -/
private def hull (A B : Set α) : Set α :=
  {x | ∃ E, T.Edge E ∧ x ∈ E ∧ (∃ a ∈ A, a ∈ E) ∧ ∀ b ∈ B, b ∉ E}

private theorem marks {A B E : Set α} {x y z : α} (he : T.Edge E)
    (hx : x ∈ T.hull A B) (hxe : x ∈ E) (hy : y ∉ T.hull A B) (hye : y ∈ E)
    (hz : z ∉ T.hull A B) (hze : z ∉ E) :
    (∃ a ∈ A, a ∈ E) ∧ ∃ b ∈ B, b ∈ E := by
  obtain ⟨S,hS,hxs,hm,ho⟩ := hx
  have hys : y ∉ S := fun h => hy ⟨S,hS,h,hm,ho⟩
  have hzs : z ∉ S := fun h => hz ⟨S,hS,h,hm,ho⟩
  obtain ⟨a,ha,has⟩ := hm
  have hae : a ∈ E := by
    by_contra h
    exact T.compatible he hS hxe hye h hze hxs hys has hzs
  refine ⟨⟨a,ha,hae⟩, ?_⟩
  by_contra h
  exact hy ⟨E,he,hye,⟨a,ha,hae⟩,fun b hb hbe => h ⟨b,hb,hbe⟩⟩

/-- If no edge separates members of A and members of B simultaneously, a single edge
separates A from B. Other labels may lie on either side. -/
theorem separate (A B : Set α) (ha : A.Nonempty) (hb : B.Nonempty) (hd : Disjoint A B)
    (h : ∀ a ∈ A, ∀ a' ∈ A, ∀ b ∈ B, ∀ b' ∈ B, ¬ T.Displays a b a' b') :
    ∃ E, T.Edge E ∧ A ⊆ E ∧ B ⊆ Eᶜ := by
  have hin : A ⊆ T.hull A B := by
    obtain ⟨b,hb⟩ := hb
    intro a ha
    have hn : ∀ b ∈ B, b ≠ a := by
      rintro b hb rfl
      exact Set.disjoint_left.mp hd ha hb
    exact ⟨{a},T.pendant a b (hn b hb).symm,rfl,⟨a,ha,rfl⟩,hn⟩
  have hout : B ⊆ (T.hull A B)ᶜ := by
    rintro b hb ⟨E,_,he,_,ho⟩
    exact ho b hb he
  refine ⟨T.hull A B,T.maximal (ha.mono hin) (hb.mono hout) ?_,hin,hout⟩
  intro S hs x u y v hx hu hy hv hxs hus hys hvs
  obtain ⟨⟨a,ha,has⟩,b,hb,hbs⟩ := T.marks hs hx hxs hy hys hv hvs
  obtain ⟨⟨a',ha',has'⟩,b',hb',hbs'⟩ :=
    T.marks (T.edge_compl hs) hu hus hv hvs hy (fun h => h hys)
  exact h a ha a' ha' b hb b' hb' ⟨S,hs,has,hbs,has',hbs'⟩

private theorem both_mem_pair {x y a b : α} (hx : x ∈ ({a,b} : Set α))
    (hy : y ∈ ({a,b} : Set α)) (hn : x ≠ y) :
    (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx hy
  grind

/-- Maximality resolves every quartet. -/
theorem resolved (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    T.Displays a b c d ∨ T.Displays a c b d ∨ T.Displays a d b c := by
  by_cases h₁ : T.Displays a c b d
  · exact .inr (.inl h₁)
  by_cases h₂ : T.Displays a d b c
  · exact .inr (.inr h₂)
  have hd : Disjoint ({a,b} : Set α) {c,d} := by
    simp only [Set.disjoint_left,Set.mem_insert_iff,Set.mem_singleton_iff]
    grind
  have hs : ∀ x ∈ ({a,b} : Set α), ∀ y ∈ ({a,b} : Set α), ∀ u ∈ ({c,d} : Set α),
      ∀ v ∈ ({c,d} : Set α), ¬ T.Displays x u y v := by
    intro x hx y hy u hu v hv h
    rcases both_mem_pair hx hy h.left_ne with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      rcases both_mem_pair hu hv h.right_ne with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact h₁ h
    · exact h₂ h
    · exact h₂ h.symm
    · exact h₁ h.symm
  obtain ⟨E,hE,hin,hout⟩ := T.separate _ _ ⟨a,by simp⟩ ⟨c,by simp⟩ hd hs
  exact .inl ⟨E,hE,hin (by simp),hin (by simp),hout (by simp),hout (by simp)⟩

/-- A split determines the remaining topology if each triple on the same side contains
a shared cherry. -/
theorem equal_of_edge_and_cherries {U : Topology α} (he : T.Edge A) (hu : U.Edge A)
    (h : ∀ x y z : α, x ≠ y → x ≠ z → y ≠ z → (x ∈ A ↔ y ∈ A) → (x ∈ A ↔ z ∈ A) →
      (T.Cherry x y ∧ U.Cherry x y) ∨ (T.Cherry x z ∧ U.Cherry x z) ∨
        (T.Cherry y z ∧ U.Cherry y z)) : T = U := by
  have noTriple {x y z w : α} (xy : x ≠ y) (zw : z ≠ w) (hx : T.Displays x y z w)
      (hy : ¬ U.Displays x y z w) (p : x ∈ A ↔ y ∈ A) (q : x ∈ A ↔ z ∈ A) : False := by
    have xz := hx.left_ne
    have xw := hx.swap_right.left_ne
    have yz := hx.swap_left.left_ne
    have yw := hx.right_ne
    rcases h x y z xy xz yz p q with ⟨_,hc⟩ | ⟨hc,_⟩ | ⟨hc,_⟩
    · exact hy (hc.displays xz xw yz yw)
    · exact hx.not_cross (hc.displays xy xw yz.symm zw)
    · exact hx.swap_left.not_cross (hc.displays xy.symm yw xz.symm zw)
  apply T.equal_of_displays
  intro x y z w xy zw _ _ _ _ hT
  by_contra hU
  have h₁ := noTriple xy zw hT hU
  have h₂ := noTriple xy zw.symm hT.swap_right (fun q => hU q.swap_right)
  have h₃ := noTriple zw xy hT.symm (fun q => hU q.symm)
  have h₄ := noTriple zw xy.symm hT.symm.swap_right (fun q => hU q.swap_right.symm)
  have test (B : Set α) (ht : T.Edge B) (hv : U.Edge B) :
      x ∈ B → ((y ∈ B → z ∉ B → w ∉ B → False) ∧
               (z ∈ B → y ∉ B → w ∉ B → False) ∧
               (w ∈ B → y ∉ B → z ∉ B → False)) :=
    fun hx => ⟨fun hy hz hw => hU ⟨B,hv,hx,hy,hz,hw⟩,
      fun hz hy hw => hT.not_cross ⟨B,ht,hx,hz,hy,hw⟩,
      fun hw hy hz => hT.not_flip ⟨B,ht,hx,hw,hy,hz⟩⟩
  have h₅ := test A he hu
  have h₆ := test Aᶜ (T.edge_compl he) (U.edge_compl hu)
  simp only [Set.mem_compl_iff, not_not] at h₆
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;>
    by_cases hz : z ∈ A <;> by_cases hw : w ∈ A <;> grind only

/-- For a six-taxon topology retaining both designated cherries, the quartet on one
representative per block determines the remaining internal edge. -/
theorem six_resolution {a a' b c c' d : α}
    (h : ∀ x, x ∈ [a,a',b,c,c',d]) (hn : [a,a',b,c,c',d].Nodup)
    (ta : T.Cherry a a') (tc : T.Cherry c c') :
    T.Edge {a,a',b} ∨ T.Edge {a,a',c,c'} ∨ T.Edge {a,a',d} := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  simp at hn
  rcases T.resolved (a := a) (b := b) (c := c) (d := d)
      (by grind) (by grind) (by grind) (by grind) with
      ⟨E,hE,ha,hb,hc,hd⟩ | ⟨E,hE,ha,hc,hb,hd⟩ | ⟨E,hE,ha,hd,hb,hc⟩
  · have hi : E.Nontrivial := ⟨a,ha,b,hb,by grind⟩
    have ho : Eᶜ.Nontrivial := ⟨c,hc,d,hd,by grind⟩
    have ha' := ta.together hE hi ho
    have hc' := tc.together hE hi ho
    have he : E = {a,a',b} := by
      ext x
      have hx := h x
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
      grind only
    exact .inl (he ▸ hE)
  · have hi : E.Nontrivial := ⟨a,ha,c,hc,by grind⟩
    have ho : Eᶜ.Nontrivial := ⟨b,hb,d,hd,by grind⟩
    have ha' := ta.together hE hi ho
    have hc' := tc.together hE hi ho
    have he : E = {a,a',c,c'} := by
      ext x
      have hx := h x
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
      grind only
    exact .inr (.inl (he ▸ hE))
  · have hi : E.Nontrivial := ⟨a,ha,d,hd,by grind⟩
    have ho : Eᶜ.Nontrivial := ⟨b,hb,c,hc,by grind⟩
    have ha' := ta.together hE hi ho
    have hc' := tc.together hE hi ho
    have he : E = {a,a',d} := by
      ext x
      have hx := h x
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
      grind only
    exact .inr (.inr (he ▸ hE))

/-- Each of the possible central splits determines a unique six-taxon topology with the
specified cherries. -/
theorem equal_of_six {U : Topology α} {a a' b c c' d : α}
    (h : ∀ x, x ∈ [a,a',b,c,c',d]) (ta : T.Cherry a a') (tc : T.Cherry c c')
    (ua : U.Cherry a a') (uc : U.Cherry c c') (te : T.Edge A) (ue : U.Edge A)
    (hs : A = {a,a',b} ∨ A = {a,a',c,c'} ∨ A = {a,a',d}) : T = U := by
  apply T.equal_of_edge_and_cherries te ue
  intro x y z hxy hxz hyz hx hy
  have hx' := h x
  have hy' := h y
  have hz' := h z
  have ta' := ta.symm
  have tc' := tc.symm
  have ua' := ua.symm
  have uc' := uc.symm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx' hy' hz'
  rcases hs with rfl | rfl | rfl <;>
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx hy <;> grind only

end Topology

/-- A collection of prescribed sides before resolution. -/
def CompatibleFamily (F : Set (Set α)) : Prop :=
  (∀ ⦃A⦄, A ∈ F → A.Nonempty ∧ Aᶜ.Nonempty) ∧
    ∀ ⦃A B⦄, A ∈ F → B ∈ F → Compatible A B

theorem CompatibleFamily.insert {F : Set (Set α)} (hF : CompatibleFamily F)
    {A : Set α} (ha : A.Nonempty) (hb : Aᶜ.Nonempty)
    (hc : ∀ B ∈ F, Compatible A B) : CompatibleFamily (insert A F) := by
  constructor
  · rintro B (h | h)
    · exact h.symm ▸ And.intro ha hb
    · exact hF.1 h
  · intro B C hB hC
    rcases Set.mem_insert_iff.mp hB with rfl | hbf <;>
      rcases Set.mem_insert_iff.mp hC with rfl | hC
    · exact Compatible.refl _
    · exact hc _ hC
    · exact (hc _ hbf).symm
    · exact hF.2 hbf hC

/-- Any collection of compatible splits on a finite label set extends to a binary topology. -/
theorem exists_extension [Finite α] (F : Set (Set α)) (hf : CompatibleFamily F) :
    ∃ T : Topology α, F ⊆ T.side := by
  let S := {G | F ⊆ G ∧ CompatibleFamily G}
  obtain ⟨G,⟨hfg,hg⟩,hm⟩ := S.toFinite.exists_maximal ⟨F,Set.Subset.rfl,hf⟩
  refine ⟨⟨G,hg.1,hg.2,?_⟩,hfg⟩
  intro A ha hb h
  have hi : insert A G ∈ S := ⟨hfg.trans (Set.subset_insert A G),hg.insert ha hb h⟩
  exact hm hi (Set.subset_insert A G) (Set.mem_insert A G)

variable {ι : Type*}

/-- Prescribed disjoint cherries can be resolved along any separating edge that keeps each
cherry together. Other taxa, including singletons, may be on either side. -/
theorem exists_cherries_along [Finite α] (p : ι × Bool ↪ α) (A : Set α)
    (ha : A.Nonempty) (hb : Aᶜ.Nonempty)
    (h : ∀ i, p (i,false) ∈ A ↔ p (i,true) ∈ A) :
    ∃ T : Topology α, T.Edge A ∧ ∀ i, T.Cherry (p (i,false)) (p (i,true)) := by
  let P (i : ι) : Set α := {p (i,false),p (i,true)}
  have same : ∀ i, P i ⊆ A ∨ P i ⊆ Aᶜ := by
    intro i
    by_cases he : p (i,false) ∈ A
    · exact .inl (Set.insert_subset he (Set.singleton_subset_iff.mpr ((h i).mp he)))
    · exact .inr (Set.insert_subset he (Set.singleton_subset_iff.mpr ((h i).not.mp he)))
  have hf : CompatibleFamily (Set.range P) := by
    constructor
    · rintro _ ⟨i,rfl⟩
      refine ⟨⟨p (i,false),by simp [P]⟩,?_⟩
      rcases same i with hin | hout
      · obtain ⟨x,hx⟩ := hb
        exact ⟨x,fun h => hx (hin h)⟩
      · obtain ⟨x,hx⟩ := ha
        exact ⟨x,fun h => hout h hx⟩
    · rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
      by_cases hij : i = j
      · rw [hij]
        exact Compatible.refl _
      apply Compatible.of_disjoint
      apply Set.disjoint_left.mpr
      intro x hi hj
      simp only [P,Set.mem_insert_iff,Set.mem_singleton_iff] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with hj | hj <;>
        exact hij (congrArg Prod.fst (p.injective hj))
  have hc : ∀ B ∈ Set.range P, Compatible A B := by
    rintro _ ⟨i,rfl⟩
    rcases same i with hin | hout
    · exact (Compatible.of_subset hin).symm
    · exact Compatible.of_disjoint (Set.disjoint_left.mpr fun _ hx hy => hout hy hx)
  obtain ⟨T,hT⟩ := exists_extension _ (hf.insert ha hb hc)
  refine ⟨T,hT (Set.mem_insert A _),fun i => ⟨?_,hT (Set.mem_insert_of_mem _ ⟨i,rfl⟩)⟩⟩
  intro he
  have : false = true := congrArg Prod.snd (p.injective he)
  contradiction

/-- There is a topology with all designated cherries on one side and all other labels on
the opposite side. -/
theorem exists_cherries [Finite α] (p : ι × Bool ↪ α) (ha : (Set.range p).Nonempty)
    (hb : (Set.range p)ᶜ.Nonempty) :
    ∃ T : Topology α, T.Edge (Set.range p) ∧ ∀ i, T.Cherry (p (i,false)) (p (i,true)) :=
  exists_cherries_along p _ ha hb fun _ =>
    iff_of_true (Set.mem_range_self _) (Set.mem_range_self _)

/-- Resolutions retaining the designated cherries and grouping them with different neighbors. -/
theorem exists_six [Finite α] {a a' b c c' d : α} (h : [a,a',b,c,c',d].Nodup) :
    ∃ T U : Topology α, T.Cherry a a' ∧ T.Cherry c c' ∧ T.Edge {a,a',b} ∧
      U.Cherry a a' ∧ U.Cherry c c' ∧ U.Edge {a,a',c,c'} := by
  simp at h
  let p : Bool × Bool ↪ α :=
    ⟨fun q => if q.1 then (if q.2 then c' else c) else (if q.2 then a' else a), by
      rintro ⟨_|_,_|_⟩ ⟨_|_,_|_⟩ he <;> simp at he ⊢ <;> grind⟩
  have ht (A : Set α) (ha : a ∈ A) (ha' : a' ∈ A) (hd : d ∉ A)
      (hc : c ∈ A ↔ c' ∈ A) : ∃ T : Topology α, T.Cherry a a' ∧ T.Cherry c c' ∧ T.Edge A := by
    obtain ⟨T,hT,hp⟩ := exists_cherries_along p A ⟨a,ha⟩ ⟨d,hd⟩ (by
      intro i
      cases i
      · exact iff_of_true ha ha'
      · exact hc)
    exact ⟨T,hp false,hp true,hT⟩
  obtain ⟨T,hT,hT',he⟩ := ht {a,a',b} (by simp) (by simp) (by simp; grind) (by simp; grind)
  obtain ⟨U,hU,hU',hf⟩ := ht {a,a',c,c'} (by simp) (by simp) (by simp; grind) (by simp)
  exact ⟨T,U,hT,hT',he,hU,hU',hf⟩

end LocusQuartets.Geometry
