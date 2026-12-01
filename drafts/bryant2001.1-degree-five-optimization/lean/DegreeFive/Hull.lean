module

public import DegreeFive.Defs

@[expose] public section
namespace DegreeFive
variable {α : Type*} [DecidableEq α]

attribute [local simp] Finset.insert_subset_iff Finset.singleton_subset_iff

theorem weak_forbids {C : Finset (Finset α)} (h : WeakHierarchy C)
    {A B D : Finset α} (hA : A ∈ C) (hB : B ∈ C) (hD : D ∈ C)
    {x y z : α} (xA : x ∈ A) (xB : x ∈ B) (xD : x ∉ D)
    (yA : y ∈ A) (yD : y ∈ D) (yB : y ∉ B)
    (zB : z ∈ B) (zD : z ∈ D) (zA : z ∉ A) : False := by
  rcases h A hA B hB D hD with h | h | h
  · have hx : x ∈ (A ∩ B) \ D := by simp [xA, xB, xD]
    simpa [h] using hx
  · have hy : y ∈ (A ∩ D) \ B := by simp [yA, yD, yB]
    simpa [h] using hy
  · have hz : z ∈ (B ∩ D) \ A := by simp [zB, zD, zA]
    simpa [h] using hz

theorem mem_hull {U : Finset α} {C : Finset (Finset α)} {A : Finset α} {x : α} :
    x ∈ hull U C A ↔ x ∈ U ∧ ∀ D ∈ C, A ⊆ D → x ∈ D := by
  classical
  simp [hull]

theorem hull_subset (U : Finset α) (C : Finset (Finset α)) (A : Finset α) :
    hull U C A ⊆ U := by
  intro x hx
  exact (mem_hull.mp hx).1

theorem subset_hull (U : Finset α) (C : Finset (Finset α)) {A : Finset α}
    (hA : A ⊆ U) : A ⊆ hull U C A := by
  intro x hx
  exact mem_hull.mpr ⟨hA hx, fun D _ hAD => hAD hx⟩

theorem hull_le {U : Finset α} {C : Finset (Finset α)} {A D : Finset α}
    (hD : D ∈ C) (hAD : A ⊆ D) : hull U C A ⊆ D := by
  intro x hx
  exact (mem_hull.mp hx).2 D hD hAD

theorem hull_mono {U : Finset α} {C : Finset (Finset α)} {A B : Finset α}
    (hAB : A ⊆ B) : hull U C A ⊆ hull U C B := by
  intro x hx
  obtain ⟨hxU, hx⟩ := mem_hull.mp hx
  exact mem_hull.mpr ⟨hxU, fun D hD hBD => hx D hD (hAB.trans hBD)⟩

theorem hull_of_cluster {U : Finset α} {C : Finset (Finset α)} {A : Finset α}
    (hA : A ∈ C) (hAU : A ⊆ U) : hull U C A = A :=
  Finset.Subset.antisymm (hull_le hA (by intro x hx; exact hx)) (subset_hull U C hAU)

theorem hull_idem (U : Finset α) (C : Finset (Finset α)) (A : Finset α) :
    hull U C (hull U C A) = hull U C A := by
  apply Finset.Subset.antisymm
  · intro x hx
    obtain ⟨hxU, hx⟩ := mem_hull.mp hx
    exact mem_hull.mpr ⟨hxU, fun D hD hAD => hx D hD (hull_le hD hAD)⟩
  · exact subset_hull U C (hull_subset U C A)

theorem hull_mono_closed {U : Finset α} {C : Finset (Finset α)} {A B : Finset α}
    (hAB : A ⊆ hull U C B) : hull U C A ⊆ hull U C B := by
  simpa [hull_idem] using (hull_mono (U := U) (C := C) hAB)

theorem hull_eq_of_generate {U : Finset α} {C : Finset (Finset α)}
    {A B : Finset α} (hAB : A ⊆ B) (hBA : B ⊆ hull U C A) :
    hull U C A = hull U C B :=
  Finset.Subset.antisymm (hull_mono hAB) (hull_mono_closed hBA)

theorem triple_compression {U : Finset α} {C : Finset (Finset α)}
    (hW : WeakHierarchy C) {a b c : α} (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U) :
    c ∈ hull U C {a, b} ∨ b ∈ hull U C {a, c} ∨ a ∈ hull U C {b, c} := by
  classical
  by_contra hn
  push_neg at hn
  obtain ⟨hnc, hnb, hna⟩ := hn
  have eab : ∃ D ∈ C, {a, b} ⊆ D ∧ c ∉ D := by
    by_contra he
    push_neg at he
    exact hnc (mem_hull.mpr ⟨hc, he⟩)
  have eac : ∃ D ∈ C, {a, c} ⊆ D ∧ b ∉ D := by
    by_contra he
    push_neg at he
    exact hnb (mem_hull.mpr ⟨hb, he⟩)
  have ebc : ∃ D ∈ C, {b, c} ⊆ D ∧ a ∉ D := by
    by_contra he
    push_neg at he
    exact hna (mem_hull.mpr ⟨ha, he⟩)
  obtain ⟨Dab, habC, hab, hcab⟩ := eab
  obtain ⟨Dac, hacC, hac, hbac⟩ := eac
  obtain ⟨Dbc, hbcC, hbc, habc⟩ := ebc
  exact weak_forbids hW habC hacC hbcC
    (hab (by simp)) (hac (by simp)) habc
    (hab (by simp)) (hbc (by simp)) hbac
    (hac (by simp)) (hbc (by simp)) hcab

/-- Every nonempty set has a closure-generating pair drawn from that set.
The pair may repeat a taxon. -/
theorem pair_generated {U : Finset α} {C : Finset (Finset α)}
    (hW : WeakHierarchy C) (A : Finset α) (hA : A.Nonempty) (hAU : A ⊆ U) :
    ∃ a ∈ A, ∃ b ∈ A, hull U C {a, b} = hull U C A := by
  classical
  revert hA hAU
  induction A using Finset.induction_on with
  | empty => intro hA; simpa using hA
  | @insert c S hc ih =>
    intro hA hAU
    by_cases hs : S.Nonempty
    · have hSU : S ⊆ U := (Finset.subset_insert c S).trans hAU
      obtain ⟨a, ha, b, hb, hgen⟩ := ih hs hSU
      have haU := hSU ha
      have hbU := hSU hb
      have hcU : c ∈ U := hAU (by simp)
      have hS : S ⊆ hull U C {a, b} := by
        rw [hgen]
        exact subset_hull U C hSU
      rcases triple_compression hW haU hbU hcU with hcAB | hbAC | haBC
      · refine ⟨a, by simp [ha], b, by simp [hb], ?_⟩
        apply hull_eq_of_generate (by simp [ha, hb])
        exact Finset.insert_subset_iff.mpr ⟨hcAB, hS⟩
      · refine ⟨a, by simp [ha], c, by simp, ?_⟩
        apply hull_eq_of_generate (by simp [ha])
        have haAC : a ∈ hull U C {a, c} :=
          subset_hull U C (A := {a,c}) (by simp [haU, hcU]) (by simp)
        have hcAC : c ∈ hull U C {a, c} :=
          subset_hull U C (A := {a,c}) (by simp [haU, hcU]) (by simp)
        have hh : hull U C {a, b} ⊆ hull U C {a, c} :=
          hull_mono_closed (by simp [haAC, hbAC])
        exact Finset.insert_subset_iff.mpr ⟨hcAC, hS.trans hh⟩
      · refine ⟨b, by simp [hb], c, by simp, ?_⟩
        apply hull_eq_of_generate (by simp [hb])
        have hbBC : b ∈ hull U C {b, c} :=
          subset_hull U C (A := {b,c}) (by simp [hbU, hcU]) (by simp)
        have hcBC : c ∈ hull U C {b, c} :=
          subset_hull U C (A := {b,c}) (by simp [hbU, hcU]) (by simp)
        have hh : hull U C {a, b} ⊆ hull U C {b, c} :=
          hull_mono_closed (by simp [haBC, hbBC])
        exact Finset.insert_subset_iff.mpr ⟨hcBC, hS.trans hh⟩
    · have hSe : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      subst S
      exact ⟨c, by simp, c, by simp, by simp⟩

theorem cluster_pair {U : Finset α} {C : Finset (Finset α)}
    (hW : WeakHierarchy C) {A : Finset α} (hA : A ∈ C) (hne : A.Nonempty)
    (hAU : A ⊆ U) : ∃ a ∈ A, ∃ b ∈ A, hull U C {a, b} = A := by
  simpa [hull_of_cluster hA hAU] using pair_generated hW A hne hAU

theorem cluster_count {U : Finset α} {C : Finset (Finset α)}
    (hW : WeakHierarchy C) (hC : ∀ A ∈ C, A.Nonempty ∧ A ⊆ U) :
    C.card ≤ U.card ^ 2 := by
  classical
  have hsub : C ⊆ (U ×ˢ U).image (fun p => hull U C {p.1, p.2}) := by
    intro A hA
    obtain ⟨a, ha, b, hb, hab⟩ := cluster_pair hW hA (hC A hA).1 (hC A hA).2
    exact Finset.mem_image.mpr ⟨(a,b), by simp [(hC A hA).2 ha, (hC A hA).2 hb], hab⟩
  calc
    C.card ≤ ((U ×ˢ U).image (fun p => hull U C {p.1,p.2})).card := Finset.card_le_card hsub
    _ ≤ (U ×ˢ U).card := Finset.card_image_le
    _ = U.card ^ 2 := by simp [pow_two]

/-- Weak hierarchy can be recognized through the already computed pair closures. -/
theorem weak_iff_pair_closure {U : Finset α} {C : Finset (Finset α)}
    (hC : ∀ A ∈ C, A ⊆ U) :
    WeakHierarchy C ↔
      ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U,
        c ∈ hull U C {a,b} ∨ b ∈ hull U C {a,c} ∨ a ∈ hull U C {b,c} := by
  classical
  constructor
  · intro hW a ha b hb c hc
    exact triple_compression hW ha hb hc
  · intro ht A hA B hB D hD
    by_cases hAB : (A ∩ B) \ D = ∅
    · exact Or.inl hAB
    by_cases hAD : (A ∩ D) \ B = ∅
    · exact Or.inr (Or.inl hAD)
    by_cases hBD : (B ∩ D) \ A = ∅
    · exact Or.inr (Or.inr hBD)
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hAB
    obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.mpr hAD
    obtain ⟨w, hw⟩ := Finset.nonempty_iff_ne_empty.mpr hBD
    simp only [Finset.mem_sdiff, Finset.mem_inter] at hx hy hw
    exfalso
    rcases ht x (hC A hA hx.1.1) y (hC A hA hy.1.1) w (hC B hB hw.1.1) with h | h | h
    · exact hw.2 (hull_le hA (by simp [hx.1.1, hy.1.1]) h)
    · exact hy.2 (hull_le hB (by simp [hx.1.2, hw.1.1]) h)
    · exact hx.2 (hull_le hD (by simp [hy.1.2, hw.1.2]) h)

end DegreeFive
