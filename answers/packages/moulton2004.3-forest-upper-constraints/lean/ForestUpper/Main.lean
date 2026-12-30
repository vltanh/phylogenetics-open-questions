import ForestUpper.Defs

namespace ForestUpper

variable {α : Type*}

lemma apart_symm {A B : Set α} (h : Apart A B) : Apart B A := by
  intro x hx hy
  exact h x hy hx

lemma separates_symm {S A B : Set α} (h : Separates S A B) :
    Separates S B A := Or.symm h

lemma separates_mono {S A B A' B' : Set α}
    (h : Separates S A B) (ha : A' ⊆ A) (hb : B' ⊆ B) :
    Separates S A' B' := by
  rcases h with ⟨haS, hSB⟩ | ⟨hbS, hSA⟩
  · exact Or.inl ⟨fun x hx => haS (ha hx), fun x hx hy => hSB x hx (hb hy)⟩
  · exact Or.inr ⟨fun x hx => hbS (hb hx), fun x hx hy => hSA x hx (ha hy)⟩

/-- The display clause is exactly a partial-split separation requirement. -/
theorem restricts_iff_separates {S B C : Set α} (hCB : C ⊆ B) :
    Restricts S B C ↔ Separates S C (B \ C) := by
  constructor
  · intro h
    rcases h with h | h
    · left
      constructor
      · intro x hx
        have : x ∈ S ∩ B := h.symm ▸ hx
        exact this.1
      · intro x hx hy
        exact hy.2 (h ▸ And.intro hx hy.1)
    · right
      constructor
      · intro x hx
        by_contra hn
        exact hx.2 (h ▸ And.intro hx.1 hn)
      · intro x hx hy
        have : x ∈ B \ S := h.symm ▸ hy
        exact this.2 hx
  · intro h
    rcases h with ⟨hCS, hSC⟩ | ⟨hDS, hSD⟩
    · left
      ext x
      constructor
      · intro hx
        by_contra hn
        exact hSC x hx.1 ⟨hx.2, hn⟩
      · intro hx
        exact ⟨hCS hx, hCB hx⟩
    · right
      ext x
      constructor
      · intro hx
        by_contra hn
        exact hx.2 (hDS ⟨hx.1, hn⟩)
      · intro hx
        exact ⟨hCB hx, fun hs => hSD x hs hx⟩

lemma completion_locate (F : Forest α) {S : Set α} (hS : S ∈ Completion F) :
    ∃ B ∈ F.partition.blocks, S ⊆ B ∧ (S = B ∨ S ∈ F.clades B) := by
  rcases hS with hS | ⟨B, hB, hSB⟩
  · exact ⟨S, hS, fun _ hx => hx, Or.inl rfl⟩
  · exact ⟨B, hB, F.within B hB S hSB, Or.inr hSB⟩

/-- Component completion is an explicit connected-tree construction. -/
theorem completion_laminar (F : Forest α) : Laminar (Completion F) := by
  intro S hS T hT
  obtain ⟨B, hB, hSB, hSlocal⟩ := completion_locate F hS
  obtain ⟨C, hC, hTC, hTlocal⟩ := completion_locate F hT
  by_cases hBC : B = C
  · subst C
    rcases hSlocal with rfl | hs
    · exact Or.inr (Or.inl hTC)
    rcases hTlocal with rfl | ht
    · exact Or.inl hSB
    exact F.laminar B hB S hs T ht
  · exact Or.inr (Or.inr (fun x hx hy =>
      F.partition.apart B hB C hC hBC x (hSB hx) (hTC hy)))

/-- Adding leaves does not disturb the split-compatibility constraints. -/
theorem add_singletons_laminar {H : Set (Set α)} (h : Laminar H) :
    Laminar (AddSingletons H) := by
  intro A hA B hB
  rcases hA with hA | ⟨a, rfl⟩
  · rcases hB with hB | ⟨b, rfl⟩
    · exact h A hA B hB
    · by_cases hb : b ∈ A
      · exact Or.inr (Or.inl (by simpa using hb))
      · right; right
        intro x hx hy
        have : x = b := Set.mem_singleton_iff.mp hy
        subst x
        exact hb hx
  · by_cases ha : a ∈ B
    · exact Or.inl (by simpa using ha)
    · right; right
      intro x hx hy
      have : x = a := Set.mem_singleton_iff.mp hx
      subst x
      exact ha hy

/-- A single-block forest representing the hierarchy H. -/
def connectedForest [Nonempty α] (H : Set (Set α)) (hH : Laminar H) : Forest α where
  partition := {
    blocks := {Set.univ}
    nonempty := by
      intro B hB
      have : B = Set.univ := Set.mem_singleton_iff.mp hB
      subst B
      exact Set.univ_nonempty
    cover := fun x => ⟨Set.univ, by simp, by simp⟩
    apart := by
      intro B hB C hC hBC
      have hb : B = Set.univ := Set.mem_singleton_iff.mp hB
      have hc : C = Set.univ := Set.mem_singleton_iff.mp hC
      exact (hBC (hb.trans hc.symm)).elim }
  clades := fun _ => H
  within := by
    intro B hB S _
    have : B = Set.univ := Set.mem_singleton_iff.mp hB
    subst B
    exact Set.subset_univ S
  laminar := fun _ _ => hH

/-- Every recorded demand has nonempty, disjoint sides. -/
theorem constraints_valid (F : Forest α) :
    ∀ d ∈ Constraints F, ValidDemand d := by
  intro d hd
  rcases hd with ⟨B, hB, C, hC, ⟨hne, hdiff⟩, rfl⟩ |
    ⟨B, hB, C, hC, hBC, rfl⟩
  · exact ⟨hne, hdiff, fun x hx hy => hy.2 hx⟩
  · exact ⟨F.partition.nonempty B hB, F.partition.nonempty C hC,
      F.partition.apart B hB C hC hBC⟩

/-- A genuine forest upper witness explicitly yields every separation demand. -/
theorem below_yields_constraints {F G : Forest α} (h : Below F G) :
    ∀ d ∈ Constraints F, ∃ S ∈ Completion G, Separates S d.1 d.2 := by
  intro d hd
  rcases hd with ⟨B, hB, C, hC, hactive, rfl⟩ |
    ⟨B, hB, C, hC, hBC, rfl⟩
  · obtain ⟨A, hA, hBA, hdisplay⟩ := h.1 B hB
    obtain ⟨S, hS, hrestrict⟩ := hdisplay C hC hactive
    exact ⟨S, Or.inr ⟨A, hA, hS⟩,
      (restricts_iff_separates (F.within B hB C hC)).mp hrestrict⟩
  · obtain ⟨A, hA, hBA, _⟩ := h.1 B hB
    obtain ⟨D, hD, hCD, _⟩ := h.1 C hC
    by_cases hAD : A = D
    · subst D
      obtain ⟨S, hS, hsep⟩ := h.2 B hB C hC hBC A hA hBA hCD
      exact ⟨S, Or.inr ⟨A, hA, hS⟩, hsep⟩
    · refine ⟨A, Or.inl hA, Or.inl ⟨hBA, ?_⟩⟩
      intro x hx hy
      exact G.partition.apart A hA D hD hAD x hx (hCD hy)

/-- All demands suffice for the original O1/O2 upper-bound relation. -/
theorem constraints_yield_below [Nonempty α] {F : Forest α}
    {H : Set (Set α)} (hH : Laminar H)
    (hsat : ∀ d ∈ Constraints F, ∃ S ∈ H, Separates S d.1 d.2) :
    Below F (connectedForest H hH) := by
  constructor
  · intro B hB
    refine ⟨Set.univ, by simp [connectedForest], Set.subset_univ B, ?_⟩
    intro C hC hactive
    have hd : (C, B \ C) ∈ Constraints F :=
      Or.inl ⟨B, hB, C, hC, hactive, rfl⟩
    obtain ⟨S, hS, hsep⟩ := hsat (C, B \ C) hd
    exact ⟨S, hS, (restricts_iff_separates (F.within B hB C hC)).mpr hsep⟩
  · intro B hB C hC hBC A hA _ _
    have hd : (B, C) ∈ Constraints F := Or.inr ⟨B, hB, C, hC, hBC, rfl⟩
    obtain ⟨S, hS, hsep⟩ := hsat (B, C) hd
    exact ⟨S, hS, hsep⟩

/-- Main all-family characterization; neither direction assumes a connected witness. -/
theorem hasUpper_iff_compatible [Nonempty α] (Fs : Set (Forest α)) :
    HasUpper Fs ↔ Compatible (AllConstraints Fs) := by
  constructor
  · rintro ⟨G, hG⟩
    refine ⟨Completion G, completion_laminar G, ?_⟩
    rintro d ⟨F, hF, hd⟩
    exact below_yields_constraints (hG F hF) d hd
  · rintro ⟨H, hH, hsat⟩
    refine ⟨connectedForest H hH, ?_⟩
    intro F hF
    apply constraints_yield_below hH
    intro d hd
    exact hsat d ⟨F, hF, hd⟩

/-- A useful witness normal form with every singleton available. -/
theorem compatible_resolved {D : Set (Set α × Set α)} (h : Compatible D) :
    ∃ H, Laminar H ∧ (∀ x, ({x} : Set α) ∈ H) ∧
      ∀ d ∈ D, ∃ S ∈ H, Separates S d.1 d.2 := by
  obtain ⟨H, hH, hsat⟩ := h
  refine ⟨AddSingletons H, add_singletons_laminar hH, ?_, ?_⟩
  · intro x
    exact Or.inr ⟨x, rfl⟩
  · intro d hd
    obtain ⟨S, hS, hsep⟩ := hsat d hd
    exact ⟨S, Or.inl hS, hsep⟩

end ForestUpper
