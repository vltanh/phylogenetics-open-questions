import TimeConsistentEnumeration.Defs

namespace TimeConsistentEnumeration

variable {A : Type*} [DecidableEq A]
variable (B : Finset (Finset A)) (code : Finset A → ℕ)

/-- A canonical owner exists whenever the hierarchy has a binary refinement. -/
theorem owner_exists (h : Finset A) (hext : ∃ b ∈ B, h ⊆ b) :
    ∃ b, Owns B code b h := by
  classical
  let C := B.filter (fun b => h ⊆ b)
  have hC : C.Nonempty := by
    rcases hext with ⟨b,hb,hhb⟩
    exact ⟨b,Finset.mem_filter.mpr ⟨hb,hhb⟩⟩
  obtain ⟨b,hb,hmin⟩ := C.exists_min_image code hC
  rcases Finset.mem_filter.mp hb with ⟨hbB,hhb⟩
  refine ⟨b,hbB,hhb,?_⟩
  intro c hc hhc
  exact hmin c (Finset.mem_filter.mpr ⟨hc,hhc⟩)

theorem owner_unique (hinj : Set.InjOn code (↑B : Set (Finset A)))
    {b c h : Finset A} (hb : Owns B code b h) (hc : Owns B code c h) : b = c := by
  apply hinj hb.1 hc.1
  exact le_antisymm (hb.2.2 c hc.1 hc.2.1) (hc.2.2 b hb.1 hb.2.1)

/-- Stability throughout a refinement interval follows from minimality. -/
theorem owner_interval {b h k : Finset A} (hb : Owns B code b h)
    (hhk : h ⊆ k) (hkb : k ⊆ b) : Owns B code b k := by
  refine ⟨hb.1,hkb,?_⟩
  intro c hc hkc
  exact hb.2.2 c hc (Finset.Subset.trans hhk hkc)

theorem deletion_injective {b d e : Finset A} (hd : d ⊆ b) (he : e ⊆ b)
    (hsame : b \ d = b \ e) : d = e := by
  ext a
  by_cases hab : a ∈ b
  · have h : (a ∈ b \ d) ↔ (a ∈ b \ e) := by rw [hsame]
    simpa [Finset.mem_sdiff,hab] using not_congr h
  · have had : a ∉ d := fun h => hab (hd h)
    have hae : a ∉ e := fun h => hab (he h)
    simp [had,hae]

/-- Contraction prefixes are hereditary within their unique owner's tree. -/
theorem goodDeletion_downward (feasible : Finset A → Prop) {b d e : Finset A}
    (hup : ∀ h k : Finset A, h ⊆ k → k ⊆ b → feasible h → feasible k)
    (hd : GoodDeletion B code feasible b d) (hed : e ⊆ d) :
    GoodDeletion B code feasible b e := by
  have heb : e ⊆ b := Finset.Subset.trans hed hd.1
  have hinc : b \ d ⊆ b \ e := by
    intro a ha
    rcases Finset.mem_sdiff.mp ha with ⟨hab,had⟩
    exact Finset.mem_sdiff.mpr ⟨hab,fun hae => had (hed hae)⟩
  have hsub : b \ e ⊆ b := Finset.sdiff_subset
  exact ⟨heb,hup _ _ hinc hsub hd.2.1,owner_interval B code hd.2.2 hinc hsub⟩

/-- The current deletion set itself is a completion, so the hereditary
predicate is an exact extension oracle for the subset traversal. -/
theorem deletion_extension_iff (feasible : Finset A → Prop) (b p available : Finset A)
    (hup : ∀ h k : Finset A, h ⊆ k → k ⊆ b → feasible h → feasible k) :
    (∃ e, e ⊆ available ∧ GoodDeletion B code feasible b (p ∪ e)) ↔
      GoodDeletion B code feasible b p := by
  constructor
  · rintro ⟨e,_,hgood⟩
    exact goodDeletion_downward B code feasible hup hgood Finset.subset_union_left
  · intro hgood
    exact ⟨∅,Finset.empty_subset _,by simpa using hgood⟩

theorem goodDeletion_owner_feasible (feasible : Finset A → Prop) {b d : Finset A}
    (hup : ∀ h k : Finset A, h ⊆ k → k ⊆ b → feasible h → feasible k)
    (hd : GoodDeletion B code feasible b d) : feasible b := by
  exact hup (b \ d) b Finset.sdiff_subset (Finset.Subset.refl b) hd.2.1

/-- Binary species hierarchies are maximal under inclusion, so the empty
deletion is an output for every feasible binary owner. -/
theorem binary_owns_itself {b : Finset A} (hb : b ∈ B)
    (hmax : ∀ c ∈ B, b ⊆ c → b = c) : Owns B code b b := by
  refine ⟨hb,Finset.Subset.refl b,?_⟩
  intro c hc hbc
  rw [← hmax c hc hbc]

/-- Every feasible hierarchy is emitted in its owner's contraction search. -/
theorem complete_owned_cover (feasible : Finset A → Prop) (h : Finset A)
    (hext : ∃ b ∈ B, h ⊆ b) :
    feasible h ↔ ∃ b d, GoodDeletion B code feasible b d ∧ b \ d = h := by
  constructor
  · intro hf
    rcases owner_exists B code h hext with ⟨b,hb⟩
    have heq : b \ (b \ h) = h := by
      ext a
      by_cases hah : a ∈ h
      · have hab : a ∈ b := hb.2.1 hah
        simp [Finset.mem_sdiff,hah,hab]
      · simp [Finset.mem_sdiff,hah]
    refine ⟨b,b \ h,?_,heq⟩
    exact ⟨Finset.sdiff_subset,by simpa [heq] using hf,by simpa [heq] using hb⟩
  · rintro ⟨b,d,hd,heq⟩
    simpa [heq] using hd.2.1

/-- No hierarchy can occur in two owners or through two deletion subsets. -/
theorem owned_outputs_unique (hinj : Set.InjOn code (↑B : Set (Finset A)))
    (feasible : Finset A → Prop) {b c d e : Finset A}
    (hd : GoodDeletion B code feasible b d) (he : GoodDeletion B code feasible c e)
    (hsame : b \ d = c \ e) : b = c ∧ d = e := by
  have howner : Owns B code c (b \ d) := by simpa [hsame] using he.2.2
  have hbc : b = c := owner_unique B code hinj hd.2.2 howner
  subst c
  exact ⟨rfl,deletion_injective hd.1 he.1 hsame⟩

end TimeConsistentEnumeration
