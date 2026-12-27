module
public import CharacterObstructions.Factors

@[expose] public section

noncomputable section

open scoped Classical
open Finset

namespace CharacterObstructions

variable {α : Type*} [DecidableEq α]

/-- The published three-state obstruction theorem in the split representation. -/
def ThreeStateObstructions (X : Finset α) : Prop :=
  ∀ C : Profile α, valid X C → (∀ c ∈ C, c.card ≤ 3) → ¬ compatible X C →
    ∃ D ⊆ C, D.card ≤ 3 ∧ ¬ compatible X D

/-- Extension from pairwise compatibility for one character and binary splits. -/
def OneCharacterExtension (X : Finset α) : Prop :=
  ∀ (B : Profile α) (c : Char α), (∀ b ∈ B, isChar X b ∧ b.card = 2) →
    isChar X c → (∀ u ∈ insert c B, ∀ v ∈ insert c B, compatible X {u,v}) →
    compatible X (insert c B)

/-- State-tree factorization for each displayed character. -/
def StateTreeFactorization (X : Finset α) : Prop :=
  ∀ (T : Profile α) (c : Char α), isTree X T → isChar X c →
    displays T c → ∃ E ⊆ T, resolution X c E

theorem compatible_mono {X : Finset α} {C D : Profile α} (sub : C ⊆ D)
    (h : compatible X D) : compatible X C := by
  obtain ⟨T, hT, disp⟩ := h
  exact ⟨T, hT, fun c hc ↦ disp c (sub hc)⟩

private theorem compatible_insert_pair {X : Finset α} {D : Profile α} {c u v : Char α}
    (h : compatible X (insert c D)) (hu : u ∈ insert c D)
    (hv : v ∈ insert c D) : compatible X {u,v} := by
  apply compatible_mono _ h
  simp only [insert_subset_iff, singleton_subset_iff]
  exact ⟨hu, hv⟩

theorem displayed_binary_mem {X : Finset α} {T : Profile α} (tree : isTree X T)
    {c : Char α} (hc : isChar X c) (card : c.card = 2) (shown : displays T c) : c ∈ T := by
  obtain ⟨A, B, hab, rfl⟩ := Finset.card_eq_two.mp card
  obtain ⟨b, hb, U, hu, V, hv, huv, subA, subB⟩ :=
    shown A (by simp) B (by simp) hab
  have config := (tree.1 b hb).1
  have disj := Finset.disjoint_left.mp (config.2.2 U hu V hv huv)
  have whole : A ∪ B = X := by simpa using hc.1
  have inX {W : Finset α} {x : α} (hW : W ∈ b) (hx : x ∈ W) : x ∈ X := by
    rw [← config.1]
    exact mem_biUnion.mpr ⟨W, hW, hx⟩
  have eqA : U = A := by
    apply Subset.antisymm _ subA
    intro x hx
    have hm := inX hu hx
    rw [← whole, mem_union] at hm
    exact hm.resolve_right (fun h ↦ disj hx (subB h))
  have eqB : V = B := by
    apply Subset.antisymm _ subB
    intro x hx
    have hm := inX hv hx
    rw [← whole, mem_union] at hm
    exact hm.resolve_left (fun h ↦ disj (subA h) hx)
  have sub : {A,B} ⊆ b := by
    simp [insert_subset_iff, ← eqA, ← eqB, hu, hv]
  have eq : {A,B} = b := eq_of_subset_of_card_le sub (by
    simp only [card, (tree.1 b hb).2, le_refl])
  simpa only [eq] using hb

private theorem split_pair_symm {a b : Char α} (h : binaryOK a b) : binaryOK b a := by
  obtain ⟨A, hA, B, hB, disj⟩ := h
  exact ⟨B, hB, A, hA, disj.symm⟩

private theorem compatible_with_leaf_split {X : Finset α} {u : Char α}
    (part : isChar X u) (card : u.card = 2) {x : α} (hx : x ∈ X) :
    binaryOK u (split X {x}) := by
  have cover : x ∈ u.biUnion id := by simpa [part.1] using hx
  obtain ⟨A, hA, hxA⟩ := mem_biUnion.mp cover
  obtain ⟨P, Q, hPQ, eq⟩ := Finset.card_eq_two.mp card
  have other : ∃ D ∈ u, A ≠ D := by
    by_cases eqA : A = P
    · exact ⟨Q, by simp [eq], eqA ▸ hPQ⟩
    · exact ⟨P, by simp [eq], eqA⟩
  obtain ⟨D, hD, different⟩ := other
  refine ⟨D, hD, {x}, by simp [split], Finset.disjoint_left.mpr ?_⟩
  intro y hy hxy
  rw [mem_singleton.mp hxy] at hy
  exact (Finset.disjoint_left.mp (part.2.2 A hA D hD different)) hxA hy

private theorem binary_profile_compatible {X : Finset α} {L B : Profile α}
    (base : compatible X L) (binary : ∀ b ∈ B, isChar X b ∧ b.card = 2)
    (pairs : ∀ u ∈ B, ∀ w ∈ B, u ≠ w → binaryOK u w) : compatible X B := by
  obtain ⟨T, tr, _⟩ := base
  let S := B ∪ X.image (fun x ↦ split X {x})
  have trS : isTree X S := by
    refine ⟨?_, fun x hx ↦ mem_union_right _ (mem_image_of_mem _ hx), ?_⟩
    · intro u hu
      rcases mem_union.mp hu with hb | hleaf
      · exact binary u hb
      · obtain ⟨x, hx, rfl⟩ := mem_image.mp hleaf
        exact tr.1 _ (tr.2.1 x hx)
    · intro u hu w hw different
      rcases mem_union.mp hu with hb | hleaf
      · rcases mem_union.mp hw with hb' | hleaf'
        · exact pairs u hb w hb' different
        · obtain ⟨x, hx, rfl⟩ := mem_image.mp hleaf'
          exact compatible_with_leaf_split (binary u hb).1 (binary u hb).2 hx
      · obtain ⟨x, hx, rfl⟩ := mem_image.mp hleaf
        rcases mem_union.mp hw with hb' | hleaf'
        · exact split_pair_symm (compatible_with_leaf_split (binary w hb').1 (binary w hb').2 hx)
        · obtain ⟨y, hy, rfl⟩ := mem_image.mp hleaf'
          exact tr.2.2 _ (tr.2.1 x hx) _ (tr.2.1 y hy) different
  refine ⟨S, trS, fun b hb A hA C hC different ↦ ?_⟩
  exact ⟨b, mem_union_left _ hb, A, hA, C, hC, different, Subset.rfl, Subset.rfl⟩

theorem safe_factors_of (X : Finset α)
    (three : ThreeStateObstructions X) (extend : OneCharacterExtension X)
    (L E : Profile α) (v : valid X L) (lo : ∀ c ∈ L, c.card ≤ 3)
    (base : compatible X L) (bi : ∀ b ∈ E, isChar X b ∧ b.card = 2) :
    compatible X (L ∪ E) ↔
      (∀ b ∈ E, compatible X (insert b L)) ∧
      (∀ u ∈ E, ∀ w ∈ E, u ≠ w → binaryOK u w) := by
  constructor
  · intro h
    refine ⟨fun b hb ↦ compatible_mono ?_ h, ?_⟩
    · rw [insert_subset_iff]
      exact ⟨mem_union_right _ hb, subset_union_left⟩
    · intro u hu w hw different
      obtain ⟨T, tr, all⟩ := h
      have hU := displayed_binary_mem tr (bi u hu).1 (bi u hu).2 (all u (mem_union_right _ hu))
      have hW := displayed_binary_mem tr (bi w hw).1 (bi w hw).2 (all w (mem_union_right _ hw))
      exact tr.2.2 u hU w hW different
  · rintro ⟨safe, pairs⟩
    by_contra incompatible
    have wholeValid : valid X (L ∪ E) := by
      intro c hc
      rcases mem_union.mp hc with hl | he
      · exact v c hl
      · exact (bi c he).1
    have wholeLow : ∀ c ∈ L ∪ E, c.card ≤ 3 := by
      intro c hc
      rcases mem_union.mp hc with hl | he
      · exact lo c hl
      · rw [(bi c he).2]
        decide
    obtain ⟨D, sub, small, bad⟩ := three _ wholeValid wholeLow incompatible
    have inL (c : Char α) (hc : c ∈ D) (he : c ∉ E) : c ∈ L :=
      (mem_union.mp (sub hc)).resolve_right he
    let B := D.filter (· ∈ E)
    let remaining := D \ B
    have remainingInL : remaining ⊆ L := by
      intro c h
      obtain ⟨hD, hB⟩ := mem_sdiff.mp h
      exact inL c hD (fun he ↦ hB (mem_filter.mpr ⟨hD, he⟩))
    by_cases hB : 2 ≤ B.card
    · have cardRemaining : remaining.card ≤ 1 := by
        have hc := card_sdiff_add_card_eq_card (filter_subset (s := D) (· ∈ E))
        change remaining.card + B.card = D.card at hc
        omega
      have binary : ∀ b ∈ B, isChar X b ∧ b.card = 2 :=
        fun b hb ↦ bi b (mem_filter.mp hb).2
      have binTree : compatible X B := binary_profile_compatible base binary
        (fun u hu w hw different ↦ pairs u (mem_filter.mp hu).2 w (mem_filter.mp hw).2 different)
      rcases remaining.eq_empty_or_nonempty with empty | ⟨c, hc⟩
      · apply bad
        exact compatible_mono (by
          intro x hx
          by_contra h
          have impossible : x ∈ remaining := mem_sdiff.mpr ⟨hx, h⟩
          simp [empty] at impossible) binTree
      · have single : remaining = {c} := by
          ext a
          rw [mem_singleton]
          exact ⟨fun h ↦ card_le_one_iff.mp cardRemaining h hc, fun eq ↦ eq.symm ▸ hc⟩
        have hcL : c ∈ L := remainingInL hc
        apply bad
        apply compatible_mono (D := insert c B) _ (extend B c binary (v c hcL) ?_)
        · intro x hx
          by_cases hxB : x ∈ B
          · exact mem_insert_of_mem hxB
          · have hxR : x ∈ remaining := mem_sdiff.mpr ⟨hx, hxB⟩
            exact mem_insert.mpr (Or.inl (by simpa only [single, mem_singleton] using hxR))
        · intro u hu w hw
          rcases mem_insert.mp hu with rfl | hU
          · rcases mem_insert.mp hw with rfl | hW
            · exact compatible_mono (by simp [hcL]) base
            · exact compatible_insert_pair (c := w) (D := L) (safe w (mem_filter.mp hW).2)
                (mem_insert_of_mem hcL) (mem_insert_self _ _)
          · rcases mem_insert.mp hw with rfl | hW
            · exact compatible_insert_pair (c := u) (D := L) (safe u (mem_filter.mp hU).2)
                (mem_insert_self _ _) (mem_insert_of_mem hcL)
            · exact compatible_mono (by simp [insert_subset_iff, hU, hW]) binTree
    · have cap : B.card ≤ 1 := by omega
      rcases B.eq_empty_or_nonempty with empty | ⟨b, hBmem⟩
      · apply bad
        exact compatible_mono (fun c hc ↦ inL c hc (by
          intro he
          have hb : c ∈ B := mem_filter.mpr ⟨hc, he⟩
          simp [empty] at hb)) base
      · have single : B = {b} := by
          ext a
          rw [mem_singleton]
          exact ⟨fun h ↦ card_le_one_iff.mp cap h hBmem, fun eq ↦ eq.symm ▸ hBmem⟩
        have hb : b ∈ E := (mem_filter.mp hBmem).2
        apply bad
        exact compatible_mono (fun c hc ↦ by
          by_cases he : c ∈ E
          · have hcB : c ∈ B := mem_filter.mpr ⟨hc, he⟩
            exact mem_insert.mpr (Or.inl (by simpa only [single, mem_singleton] using hcB))
          · exact mem_insert_of_mem (inL c hc he)) (safe b hb)

private theorem small_unsafe {X : Finset α} (three : ThreeStateObstructions X)
    {L : Profile α} (v : valid X L) (lo : ∀ c ∈ L, c.card ≤ 3) (base : compatible X L)
    {b : Char α} (vb : isChar X b) (cb : b.card = 2) (incompatible : ¬ compatible X (insert b L)) :
    ∃ K ⊆ L, K.card ≤ 2 ∧ ¬ compatible X (insert b K) := by
  have vInsert : valid X (insert b L) := by
    intro c hc
    rcases mem_insert.mp hc with rfl | hl
    · exact vb
    · exact v c hl
  have loInsert : ∀ c ∈ insert b L, c.card ≤ 3 := by
    intro c hc
    rcases mem_insert.mp hc with rfl | hl
    · omega
    · exact lo c hl
  obtain ⟨D, subset, card, bad⟩ := three _ vInsert loInsert incompatible
  have hb : b ∈ D := by
    by_contra absent
    apply bad
    exact compatible_mono (fun c hc ↦ (mem_insert.mp (subset hc)).resolve_left
      (fun eq ↦ absent (eq ▸ hc))) base
  refine ⟨D.erase b, ?_, ?_, ?_⟩
  · intro c hc
    exact (mem_insert.mp (subset (mem_erase.mp hc).2)).resolve_left (mem_erase.mp hc).1
  · rw [card_erase_of_mem hb]
    omega
  · simpa [insert_erase hb] using bad

/-- A single retained subprofile preserves feasibility against every collection
    of binary factors in the given universe. -/
theorem preserve_factor_profiles (X : Finset α) (three : ThreeStateObstructions X)
    (extend : OneCharacterExtension X) (L F : Profile α) (v : valid X L)
    (lo : ∀ c ∈ L, c.card ≤ 3) (base : compatible X L)
    (binary : ∀ b ∈ F, isChar X b ∧ b.card = 2) :
    ∃ K ⊆ L, K.card ≤ 2 * F.card ∧
      ∀ E ⊆ F, compatible X (K ∪ E) ↔ compatible X (L ∪ E) := by
  classical
  let bad := F.filter (fun b ↦ ¬ compatible X (insert b L))
  have chooseWitness (b : Char α) (hb : b ∈ bad) :
      ∃ W ⊆ L, W.card ≤ 2 ∧ ¬ compatible X (insert b W) := by
    have hm := mem_filter.mp hb
    exact small_unsafe three v lo base (binary b hm.1).1 (binary b hm.1).2 hm.2
  let witness (b : Char α) : Profile α :=
    if hb : b ∈ bad then Classical.choose (chooseWitness b hb) else ∅
  have spec {b : Char α} (h : b ∈ bad) :
      witness b ⊆ L ∧ (witness b).card ≤ 2 ∧ ¬ compatible X (insert b (witness b)) := by
    simpa only [witness, dite_eq_left h] using Classical.choose_spec (chooseWitness b h)
  let K := bad.biUnion witness
  have sub : K ⊆ L := biUnion_subset.mpr (fun b h ↦ (spec h).1)
  have cardK : K.card ≤ 2 * F.card := by
    calc
      K.card ≤ bad.card * 2 := card_biUnion_le_card_mul _ _ _ (fun b h ↦ (spec h).2.1)
      _ ≤ F.card * 2 := Nat.mul_le_mul_right _ (card_le_card (filter_subset _ _))
      _ = 2 * F.card := Nat.mul_comm _ _
  refine ⟨K, sub, cardK, fun E subE ↦ ?_⟩
  have fw (b : Char α) (h : b ∈ E) :
      compatible X (insert b K) → compatible X (insert b L) := by
    intro good
    by_contra badB
    have hb : b ∈ bad := mem_filter.mpr ⟨subE h, badB⟩
    apply (spec hb).2.2
    apply compatible_mono _ good
    rw [insert_subset_iff]
    refine ⟨mem_insert_self _ _, ?_⟩
    intro c hc
    exact mem_insert_of_mem (mem_biUnion.mpr ⟨b, hb, hc⟩)
  have safetyK := safe_factors_of X three extend K E (fun c hc ↦ v c (sub hc))
    (fun c hc ↦ lo c (sub hc)) (compatible_mono sub base) (fun b hb ↦ binary b (subE hb))
  have safetyL := safe_factors_of X three extend L E v lo base (fun b hb ↦ binary b (subE hb))
  constructor
  · intro h
    obtain ⟨safe, pairs⟩ := safetyK.mp h
    exact safetyL.mpr ⟨fun b hb ↦ fw b hb (safe b hb), pairs⟩
  · exact compatible_mono (union_subset_union sub Subset.rfl)

private theorem use_resolution {X : Finset α} {T : Profile α} {c : Char α} {R : Profile α}
    (hr : resolution X c R) (hR : R ⊆ T) : displays T c := by
  intro A hA B hB different
  obtain ⟨b, hb, sep⟩ := hr.2.2.2 A hA B hB different
  exact ⟨b, hR hb, sep⟩

private theorem resolve_profile {X : Finset α} (factorize : StateTreeFactorization X)
    {L J H : Profile α} (validJ : valid X J) (sub : J ⊆ H)
    (h : compatible X (L ∪ J)) :
    ∃ E ⊆ H.biUnion (factors X), compatible X (L ∪ E) ∧
      ∀ c ∈ J, ∃ R ⊆ E, resolution X c R := by
  obtain ⟨T, tree, shown⟩ := h
  have resolve (c : Char α) (hc : c ∈ J) : ∃ R ⊆ T, resolution X c R :=
    factorize T c tree (validJ c hc) (shown c (mem_union_right _ hc))
  let R (c : Char α) : Profile α :=
    if hc : c ∈ J then Classical.choose (resolve c hc) else ∅
  have spec {c : Char α} (hc : c ∈ J) : R c ⊆ T ∧ resolution X c (R c) := by
    simpa only [R, dite_eq_left hc] using Classical.choose_spec (resolve c hc)
  refine ⟨J.biUnion R, ?_, ⟨T, tree, ?_⟩, ?_⟩
  · intro b hb
    obtain ⟨c, hc, hb⟩ := mem_biUnion.mp hb
    exact mem_biUnion.mpr ⟨c, sub hc, (spec hc).2.1 hb⟩
  · intro c hc
    rcases mem_union.mp hc with hl | he
    · exact shown c (mem_union_left _ hl)
    · obtain ⟨d, hd, he⟩ := mem_biUnion.mp he
      exact fun A hA B hB different ↦ ⟨c, (spec hd).1 he, A, hA, B, hB,
        different, Subset.rfl, Subset.rfl⟩
  · intro c hc
    exact ⟨R c, fun b hb ↦ mem_biUnion.mpr ⟨c, hc, hb⟩, (spec hc).2⟩

private theorem combine_profile {X : Finset α} {L J E : Profile α}
    (binary : ∀ b ∈ E, isChar X b ∧ b.card = 2)
    (resolved : ∀ c ∈ J, ∃ R ⊆ E, resolution X c R)
    (h : compatible X (L ∪ E)) : compatible X (L ∪ J) := by
  obtain ⟨T, tree, shown⟩ := h
  refine ⟨T, tree, fun c hc ↦ ?_⟩
  rcases mem_union.mp hc with hl | hj
  · exact shown c (mem_union_left _ hl)
  · obtain ⟨R, sub, hR⟩ := resolved c hj
    exact use_resolution hR (fun b hb ↦ displayed_binary_mem tree
      (binary b (sub hb)).1 (binary b (sub hb)).2
      (shown b (mem_union_right _ (sub hb))))

theorem compress_of (X : Finset α) (three : ThreeStateObstructions X)
    (extend : OneCharacterExtension X) (factorize : StateTreeFactorization X)
    (C : Profile α) (vc : valid X C) (base : compatible X (low C)) :
    ∃ K ⊆ low C, K.card ≤ 2 * ((high C).biUnion (factors X)).card ∧
      ∀ J ⊆ high C, compatible X (K ∪ J) ↔ compatible X (low C ∪ J) := by
  have binaryF (b : Char α) (hb : b ∈ (high C).biUnion (factors X)) :
      isChar X b ∧ b.card = 2 := by
    obtain ⟨c, hc, hb⟩ := mem_biUnion.mp hb
    exact factor_is_binary (vc c (mem_sdiff.mp hc).1) hb
  obtain ⟨K, sub, cardK, preserve⟩ := preserve_factor_profiles X three extend (low C) _
    (fun c hc ↦ vc c (mem_filter.mp hc).1) (fun c hc ↦ (mem_filter.mp hc).2) base binaryF
  refine ⟨K, sub, cardK, fun J subJ ↦ ?_⟩
  have validJ : valid X J := fun c hc ↦ vc c (mem_sdiff.mp (subJ hc)).1
  constructor
  · intro h
    obtain ⟨E, subE, yes, resolved⟩ := resolve_profile factorize validJ subJ h
    exact combine_profile (fun b hb ↦ binaryF b (subE hb)) resolved ((preserve E subE).mp yes)
  · exact compatible_mono (union_subset_union sub Subset.rfl)

private theorem minimal_no_smaller {X : Finset α} {C D : Profile α}
    (minimal : minimalBad X C) (sub : D ⊆ C) (bad : ¬ compatible X D) : D = C := by
  apply Subset.antisymm sub
  intro c hc
  by_contra h
  apply bad
  exact compatible_mono (fun {_} ha ↦ mem_erase.mpr ⟨fun eq ↦ h (by simpa only [eq] using ha), sub ha⟩)
    (minimal.2 c hc)

theorem linear_obstruction_of (X : Finset α) (size : 2 ≤ X.card)
    (three : ThreeStateObstructions X) (extend : OneCharacterExtension X)
    (factorize : StateTreeFactorization X)
    (C : Profile α) (vc : valid X C) (r : ℕ) (hr : 3 ≤ r)
    (arity : ∀ c ∈ C, c.card ≤ r) (bad : minimalBad X C) :
    C.card ≤ max 3 ((2^r - 1) * (high C).card) := by
  have loSub : low C ⊆ C := filter_subset _ _
  have hiSub : high C ⊆ C := sdiff_subset
  by_cases hlow : compatible X (low C)
  · obtain ⟨K, subK, sizeK, preserved⟩ := compress_of X three extend factorize C vc hlow
    have join : low C ∪ high C = C := by
      apply Subset.antisymm (union_subset loSub hiSub)
      intro c hc
      by_cases hl : c ∈ low C
      · exact mem_union_left _ hl
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hc, hl⟩)
    have compressed : ¬ compatible X (K ∪ high C) := by
      intro yes
      apply bad.1
      rw [← join]
      exact (preserved _ Subset.rfl).mp yes
    have same := minimal_no_smaller bad (union_subset (subK.trans loSub) hiSub) compressed
    let t := 2 ^ (r - 1) - 1
    have countFactors (c : Char α) (hc : c ∈ high C) : (factors X c).card ≤ t := by
      have v := vc c (hiSub hc)
      have ne : c.Nonempty := by
        by_contra hn
        have eq := not_nonempty_iff_eq_empty.mp hn
        have noX : X = ∅ := by simpa [eq] using v.1.symm
        simp [noX] at size
      rw [factor_count X c v ne]
      exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide)
        (Nat.sub_le_sub_right (arity c (hiSub hc)) 1)) 1
    have cardFactors := card_biUnion_le_card_mul (high C) (factors X) t countFactors
    have changeT : 2 * t + 1 = 2 ^ r - 1 := by
      have hpos : 0 < 2 ^ (r - 1) := by positivity
      have succ : r = (r - 1) + 1 := by omega
      conv_rhs => rw [succ, pow_succ']
      unfold t
      omega
    apply le_trans _ (le_max_right _ _)
    calc
      C.card = (K ∪ high C).card := congrArg Finset.card same.symm
      _ ≤ K.card + (high C).card := card_union_le _ _
      _ ≤ 2 * ((high C).biUnion (factors X)).card + (high C).card :=
        Nat.add_le_add_right sizeK _
      _ ≤ 2 * ((high C).card * t) + (high C).card :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ cardFactors) _
      _ = (2 * t + 1) * (high C).card := by ring
      _ = _ := by rw [changeT]
  · obtain ⟨D, subD, cardD, badD⟩ := three _ (fun c hc ↦ vc c (loSub hc))
      (fun c hc ↦ (mem_filter.mp hc).2) hlow
    have same := minimal_no_smaller bad (subD.trans loSub) badD
    exact (same ▸ cardD).trans (le_max_left _ _)

end CharacterObstructions
