module

public import DegreeFive.Hull
public import DegreeFive.Sauer

@[expose] public section
namespace DegreeFive

/-- A shattered cube can prescribe any binary pattern for a label that is
available at all selected coordinates. -/
theorem cube_color_pattern {n q : ℕ} {F : Finset (Fin n → Fin q)}
    {I : Finset (Fin n)} {lo hi : Fin n → Fin q}
    (hneq : ∀ x ∈ I, lo x ≠ hi x)
    (hcube : ∀ S ⊆ I, ∃ f ∈ F, ∀ x ∈ I,
      f x = if x ∈ S then lo x else hi x)
    (c : Fin q) (T : Finset (Fin n)) (hTI : T ⊆ I)
    (hlabel : ∀ x ∈ T, lo x = c ∨ hi x = c) (S : Finset (Fin n)) :
    ∃ f ∈ F, ∀ x ∈ T, (f x = c ↔ x ∈ S) := by
  classical
  let J := I.filter (fun x => if lo x = c then x ∈ S else x ∉ S)
  obtain ⟨f, hf, he⟩ := hcube J (Finset.filter_subset _ _)
  refine ⟨f, hf, ?_⟩
  intro x hx
  have hIx := hTI hx
  rw [he x hIx]
  rcases hlabel x hx with hlo | hhi
  · have hhi' : hi x ≠ c := fun h => hneq x hIx (hlo.trans h.symm)
    by_cases hs : x ∈ S <;> simp [J, hIx, hlo, hhi', hs]
  · have hlo' : lo x ≠ c := fun h => hneq x hIx (h.trans hhi.symm)
    by_cases hs : x ∈ S <;> simp [J, hIx, hlo', hhi, hs]

/-- The same cube realizes arbitrary patterns in the parent fiber as well as
in every child fiber. The parent uses the complement of the outside color. -/
theorem cube_oriented_pattern {n q : ℕ} {F : Finset (Fin n → Fin q)}
    {I : Finset (Fin n)} {lo hi : Fin n → Fin q}
    (hneq : ∀ x ∈ I, lo x ≠ hi x)
    (hcube : ∀ S ⊆ I, ∃ f ∈ F, ∀ x ∈ I,
      f x = if x ∈ S then lo x else hi x)
    (z c : Fin q) (T : Finset (Fin n)) (hTI : T ⊆ I)
    (hlabel : ∀ x ∈ T, lo x = c ∨ hi x = c) (S : Finset (Fin n)) :
    ∃ f ∈ F, ∀ x ∈ T, (x ∈ orientedFiber z c f ↔ x ∈ S) := by
  classical
  by_cases hcz : c = z
  · obtain ⟨f, hf, he⟩ := cube_color_pattern hneq hcube c T hTI hlabel (T \ S)
    refine ⟨f, hf, ?_⟩
    intro x hx
    have h := he x hx
    simp only [Finset.mem_sdiff, hx, true_and] at h
    simpa [orientedFiber, hcz, h] using not_congr h
  · obtain ⟨f, hf, he⟩ := cube_color_pattern hneq hcube c T hTI hlabel S
    refine ⟨f, hf, ?_⟩
    intro x hx
    simpa [orientedFiber, hcz] using he x hx

/-- No label is incident to three of the two-label choices in a shattered cube. -/
theorem cube_label_degree {n q : ℕ} {C : Finset (Finset (Fin n))}
    (hW : WeakHierarchy C) {z : Fin q} {F : Finset (Fin n → Fin q)}
    (hF : ∀ f ∈ F, ValidColoring C z f)
    {I : Finset (Fin n)} {lo hi : Fin n → Fin q}
    (hneq : ∀ x ∈ I, lo x ≠ hi x)
    (hcube : ∀ S ⊆ I, ∃ f ∈ F, ∀ x ∈ I,
      f x = if x ∈ S then lo x else hi x) (c : Fin q) :
    (I.filter (fun x => lo x = c ∨ hi x = c)).card ≤ 2 := by
  classical
  let T := I.filter (fun x => lo x = c ∨ hi x = c)
  have hTI : T ⊆ I := Finset.filter_subset _ _
  have hlabel : ∀ x ∈ T, lo x = c ∨ hi x = c :=
    fun _ hx => (Finset.mem_filter.mp hx).2
  by_contra hnot
  have hlarge : 2 < T.card := by dsimp [T]; omega
  obtain ⟨x, y, w, hx, hy, hw, hxy, hxw, hyw⟩ :=
    Finset.two_lt_card_iff.mp hlarge
  obtain ⟨fA, hfA, hA⟩ := cube_oriented_pattern hneq hcube z c T hTI hlabel {x,y}
  obtain ⟨fB, hfB, hB⟩ := cube_oriented_pattern hneq hcube z c T hTI hlabel {x,w}
  obtain ⟨fD, hfD, hD⟩ := cube_oriented_pattern hneq hcube z c T hTI hlabel {y,w}
  exact weak_forbids hW (hF fA hfA c) (hF fB hfB c) (hF fD hfD c)
    (x := x) (y := y) (z := w)
    (by simpa using hA x hx)
    (by simpa using hB x hx)
    (by simpa [hxy, hxw] using hD x hx)
    (by simpa using hA y hy)
    (by simpa using hD y hy)
    (by simpa [hxy.symm, hyw] using hB y hy)
    (by simpa using hB w hw)
    (by simpa using hD w hw)
    (by simpa [hxw.symm, hyw.symm] using hA w hw)

/-- There are at most `q` shattered coordinates: every coordinate contributes
two label incidences, and each of the `q` labels receives at most two. -/
theorem weak_hierarchy_ndim {n q : ℕ} {C : Finset (Finset (Fin n))}
    (hW : WeakHierarchy C) (z : Fin q) (F : Finset (Fin n → Fin q))
    (hF : ∀ f ∈ F, ValidColoring C z f) : NDimLE F q := by
  classical
  intro I hI
  obtain ⟨lo, hi, hneq, hcube⟩ := hI
  have hdegree (c : Fin q) := cube_label_degree hW hF hneq hcube c
  have hsplit (c : Fin q) :
      (I.filter (fun x => lo x = c ∨ hi x = c)).card =
      (I.filter (fun x => lo x = c)).card + (I.filter (fun x => hi x = c)).card := by
    have hd : Disjoint (I.filter (fun x => lo x = c)) (I.filter (fun x => hi x = c)) := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      exact hneq x (Finset.mem_filter.mp hx).1
        ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
    rw [Finset.filter_or, Finset.card_union_of_disjoint hd]
  have hsumLo : (∑ c : Fin q, (I.filter (fun x => lo x = c)).card) = I.card := by
    simpa using Finset.sum_card_fiberwise_eq_card_filter I (Finset.univ : Finset (Fin q)) lo
  have hsumHi : (∑ c : Fin q, (I.filter (fun x => hi x = c)).card) = I.card := by
    simpa using Finset.sum_card_fiberwise_eq_card_filter I (Finset.univ : Finset (Fin q)) hi
  have hcount : 2 * I.card ≤ 2 * q := by
    calc
      2 * I.card = ∑ c : Fin q, (I.filter (fun x => lo x = c ∨ hi x = c)).card := by
        simp_rw [hsplit]
        rw [Finset.sum_add_distrib, hsumLo, hsumHi]
        omega
      _ ≤ ∑ _c : Fin q, 2 := Finset.sum_le_sum (fun c _ => hdegree c)
      _ = 2 * q := by simp [Nat.mul_comm]
  omega

/-- All parent-and-child colorings have the exponent required by the original
fixed-degree question. Empty child fibers are permitted at prefix stages. -/
theorem coloring_count {n q : ℕ} {C : Finset (Finset (Fin n))}
    (hW : WeakHierarchy C) (z : Fin q) :
    (validColorings C z).card ≤ (q * q + 1) ^ q * (n + 1) ^ q := by
  classical
  apply multiclass_sauer q n q z
  apply weak_hierarchy_ndim hW z
  intro f hf
  exact (Finset.mem_filter.mp hf).2

/-- Adjoining the empty trace preserves weak hierarchy. -/
theorem weak_insert_empty {α : Type*} [DecidableEq α]
    {C : Finset (Finset α)} (hW : WeakHierarchy C) : WeakHierarchy (insert ∅ C) := by
  intro A hA B hB D hD
  rcases Finset.mem_insert.mp hA with rfl | hA
  · exact Or.inl (by simp)
  rcases Finset.mem_insert.mp hB with rfl | hB
  · exact Or.inl (by simp)
  rcases Finset.mem_insert.mp hD with rfl | hD
  · exact Or.inr (Or.inl (by simp))
  exact hW A hA B hB D hD

theorem weak_trace {n : ℕ} {C : Finset (Finset (Fin (n + 1)))}
    (hW : WeakHierarchy C) : WeakHierarchy (traceClusters C) := by
  apply weak_insert_empty
  intro A hA B hB D hD
  obtain ⟨A₀, hA₀, rfl⟩ := Finset.mem_image.mp hA
  obtain ⟨B₀, hB₀, rfl⟩ := Finset.mem_image.mp hB
  obtain ⟨D₀, hD₀, rfl⟩ := Finset.mem_image.mp hD
  have carry (A B D : Finset (Fin (n + 1)))
      (h : (A ∩ B) \ D = ∅) : (traceOne A ∩ traceOne B) \ traceOne D = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro x hx
    have hx' : x.castSucc ∈ (A ∩ B) \ D := by simpa [traceOne] using hx
    simpa [h] using hx'
  rcases hW A₀ hA₀ B₀ hB₀ D₀ hD₀ with h | h | h
  · exact Or.inl (carry A₀ B₀ D₀ h)
  · exact Or.inr (Or.inl (carry A₀ D₀ B₀ h))
  · exact Or.inr (Or.inr (carry B₀ D₀ A₀ h))

theorem trace_oriented {n q : ℕ} (z c : Fin q) (f : Fin (n + 1) → Fin q) :
    orientedFiber z c (Fin.init f) = traceOne (orientedFiber z c f) := by
  ext x
  by_cases hcz : c = z <;> simp [orientedFiber, traceOne, Fin.init, hcz]

/-- A single extension-and-filter step is complete for the next prefix. -/
theorem prefix_step_exact {n q : ℕ} (C : Finset (Finset (Fin (n + 1))))
    (z : Fin q) :
    prefixStep C z (validColorings (traceClusters C) z) = validColorings C z := by
  classical
  ext f
  constructor
  · intro hf
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hf).2⟩
  · intro hf
    have hv : ValidColoring C z f := (Finset.mem_filter.mp hf).2
    apply Finset.mem_filter.mpr
    refine ⟨?_, hv⟩
    apply Finset.mem_image.mpr
    refine ⟨(Fin.init f, f (Fin.last n)), ?_, Fin.snoc_init_self f⟩
    apply Finset.mem_product.mpr
    refine ⟨?_, Finset.mem_univ _⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    intro c
    rw [trace_oriented]
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨orientedFiber z c f, hv c, rfl⟩)

/-- The explicit prefix enumerator returns exactly the allowed colorings. -/
theorem prefix_enum_exact {q : ℕ} (z : Fin q) (n : ℕ) :
    ∀ C : Finset (Finset (Fin n)), prefixEnum z n C = validColorings C z := by
  induction n with
  | zero => intro C; rfl
  | succ n ih =>
    intro C
    rw [prefixEnum, ih, prefix_step_exact]

/-- The same polynomial bound applies to the actual enumerator output. -/
theorem prefix_count {n q : ℕ} {C : Finset (Finset (Fin n))}
    (hW : WeakHierarchy C) (z : Fin q) :
    (prefixEnum z n C).card ≤ (q * q + 1) ^ q * (n + 1) ^ q := by
  rw [prefix_enum_exact]
  exact coloring_count hW z

theorem partition_member_unique {α : Type*} [DecidableEq α]
    {C P : Finset (Finset α)} {V A B : Finset α} (hP : Partition C P V)
    (hA : A ∈ P) (hB : B ∈ P) {x : α} (hxA : x ∈ A) (hxB : x ∈ B) : A = B := by
  by_contra hne
  exact Finset.disjoint_left.mp (hP.2.2.1 A hA B hB hne) hxA hxB

/-- Every literal unordered decomposition has a valid labeling, including the
outside-parent color. This is the coverage bridge, not a surrogate assumption. -/
theorem partition_has_coloring {n r : ℕ} {C P : Finset (Finset (Fin n))}
    {V : Finset (Fin n)} (hP : Partition C P V) (hV : V ∈ C) (hcard : P.card = r) :
    ∃ f ∈ validColorings C (0 : Fin (r + 1)),
      decoded 0 f = P ∧ orientedFiber 0 0 f = V := by
  classical
  let e : P ≃ Fin r := Finset.equivFinOfCardEq hcard
  have hcover : ∀ x ∈ V, ∃ A ∈ P, x ∈ A := by
    intro x hx
    rw [← hP.2.2.2] at hx
    exact Finset.mem_biUnion.mp hx
  let chosen (x : Fin n) (hx : x ∈ V) : P :=
    ⟨Classical.choose (hcover x hx), (Classical.choose_spec (hcover x hx)).1⟩
  have hchosen (x : Fin n) (hx : x ∈ V) : x ∈ (chosen x hx).val :=
    (Classical.choose_spec (hcover x hx)).2
  let f : Fin n → Fin (r + 1) :=
    fun x => if hx : x ∈ V then (e (chosen x hx)).succ else 0
  have hfiber (j : Fin r) : orientedFiber 0 j.succ f = (e.symm j).val := by
    ext x
    by_cases hx : x ∈ V
    · have hm := hchosen x hx
      have heq : f x = j.succ ↔ x ∈ (e.symm j).val := by
        constructor
        · intro hl
          have hl' : e (chosen x hx) = j := by simpa [f, hx] using hl
          have hp : chosen x hx = e.symm j := e.injective (by simpa using hl')
          simpa [hp] using hm
        · intro hm'
          have hp : chosen x hx = e.symm j := by
            apply Subtype.ext
            exact partition_member_unique hP (chosen x hx).property (e.symm j).property hm hm'
          simp [f, hx, hp]
      simpa [orientedFiber] using heq
    · have hm : x ∉ (e.symm j).val := by
        intro hx'
        apply hx
        rw [← hP.2.2.2]
        exact Finset.mem_biUnion.mpr ⟨(e.symm j).val, (e.symm j).property, hx'⟩
      simp [orientedFiber, f, hx, hm]
      exact Ne.symm (Fin.succ_ne_zero j)
  have hparent : orientedFiber 0 0 f = V := by
    ext x
    by_cases hx : x ∈ V <;> simp [orientedFiber, f, hx]
  have hv : ValidColoring C 0 f := by
    intro c
    cases c using Fin.cases with
    | zero => rw [hparent]; exact hV
    | succ j => rw [hfiber]; exact hP.1 (e.symm j).property
  have hdecode : decoded 0 f = P := by
    ext A
    constructor
    · intro hA
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hA
      have hc0 : c ≠ 0 := (Finset.mem_erase.mp hc).1
      cases c using Fin.cases with
      | zero => exact False.elim (hc0 rfl)
      | succ j => rw [hfiber]; exact (e.symm j).property
    · intro hA
      let j := e ⟨A, hA⟩
      apply Finset.mem_image.mpr
      refine ⟨j.succ, by simp, ?_⟩
      rw [hfiber]
      exact congrArg Subtype.val (e.symm_apply_apply ⟨A, hA⟩)
  exact ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, hdecode, hparent⟩

/-- Valid nonempty color fibers decode to an actual cluster partition. -/
theorem decoded_partition {n q : ℕ} {C : Finset (Finset (Fin n))}
    {z : Fin q} {f : Fin n → Fin q} (hv : ValidColoring C z f)
    (hn : ∀ A ∈ decoded z f, A.Nonempty) :
    Partition C (decoded z f) (orientedFiber z z f) := by
  classical
  refine ⟨?_, hn, ?_, ?_⟩
  · intro A hA
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hA
    exact hv c
  · intro A hA B hB hAB
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hB
    have hcz : c ≠ z := (Finset.mem_erase.mp hc).1
    have hdz : d ≠ z := (Finset.mem_erase.mp hd).1
    apply Finset.disjoint_left.mpr
    intro x hxA hxB
    have hxc : f x = c := by simpa [orientedFiber, hcz] using hxA
    have hxd : f x = d := by simpa [orientedFiber, hdz] using hxB
    exact hAB (congrArg (fun k => orientedFiber z k f) (hxc.symm.trans hxd))
  · ext x
    constructor
    · intro hx
      obtain ⟨A, hA, hxA⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hA
      have hcz : c ≠ z := (Finset.mem_erase.mp hc).1
      have hxc : f x = c := by simpa [orientedFiber, hcz] using hxA
      simp [orientedFiber, hxc, hcz]
    · intro hx
      have hfx : f x ≠ z := by simpa [orientedFiber] using hx
      apply Finset.mem_biUnion.mpr
      refine ⟨orientedFiber z (f x) f, ?_, ?_⟩
      · exact Finset.mem_image.mpr ⟨f x, by simp [hfx], rfl⟩
      · simp [orientedFiber, hfx]

/-- The new prefix construction enumerates exactly the original literal table. -/
theorem colored_enumeration_exact {n : ℕ} (C : Finset (Finset (Fin n))) (r : ℕ) :
    coloredDecompositions C r = decompositions C r := by
  classical
  ext P
  constructor
  · intro hP
    obtain ⟨himage, hcard, hn⟩ := Finset.mem_filter.mp hP
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp himage
    rw [prefix_enum_exact] at hf
    have hv : ValidColoring C 0 f := (Finset.mem_filter.mp hf).2
    have hp := decoded_partition hv hn
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powersetCard.mpr ⟨hp.1, hcard⟩, ?_, ?_⟩
    · simpa [hp.2.2.2] using hp
    · simpa [hp.2.2.2] using hv 0
  · intro hP
    obtain ⟨hpowers, hp, hparent⟩ := Finset.mem_filter.mp hP
    have hcard : P.card = r := (Finset.mem_powersetCard.mp hpowers).2
    obtain ⟨f, hf, hdecode, _⟩ := partition_has_coloring hp hparent hcard
    apply Finset.mem_filter.mpr
    refine ⟨?_, hcard, hp.2.1⟩
    apply Finset.mem_image.mpr
    exact ⟨f, by simpa [prefix_enum_exact] using hf, hdecode⟩

/-- Complete tables have `O_r(n^(r+1))` entries for every child count `r`. -/
theorem all_degree_decomposition_count {n : ℕ} {C : Finset (Finset (Fin n))}
    (hW : WeakHierarchy C) (r : ℕ) :
    (decompositions C r).card ≤
      ((r + 1) * (r + 1) + 1) ^ (r + 1) * (n + 1) ^ (r + 1) := by
  rw [← colored_enumeration_exact]
  calc
    (coloredDecompositions C r).card ≤
        ((prefixEnum (0 : Fin (r + 1)) n C).image (decoded 0)).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    _ ≤ (prefixEnum (0 : Fin (r + 1)) n C).card := Finset.card_image_le
    _ ≤ _ := prefix_count hW 0

end DegreeFive
