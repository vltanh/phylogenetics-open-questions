module

public import CollapsedHomology.Defs

@[expose] public section

set_option autoImplicit false

namespace CollapsedHomology

theorem exact_lock_criterion {k : ℕ} (W : Window k) (R : Finset (Label k))
    (H J : Homology k) (hH : partitionOf H R) (hJ : partitionOf J R) :
    locks W J = locks W H ↔ ∀ C ∈ J, allowedBlock (locks W H) C := by
  classical
  constructor
  · intro h C hC D hD
    have hDJ : D ∈ J := (Finset.mem_filter.mp (h ▸ hD)).1
    by_cases heq : C = D
    · exact Or.inr heq
    left
    refine Finset.disjoint_left.mpr fun a haC haD => heq ?_
    obtain ⟨E, _, hUnique⟩ := hJ.2 a ((hJ.1 C hC).2 haC)
    exact (hUnique C ⟨hC, haC⟩).trans (hUnique D ⟨hDJ, haD⟩).symm
  · intro h
    have locked_mem : ∀ D ∈ locks W H, D ∈ J := by
      intro D hD
      have hDH := (Finset.mem_filter.mp hD).1
      obtain ⟨a, haD⟩ := (hH.1 D hDH).1
      obtain ⟨C, ⟨hCJ, haC⟩, _⟩ := hJ.2 a ((hH.1 D hDH).2 haD)
      rcases h C hCJ D hD with hd | heq
      · exact (Finset.disjoint_left.mp hd haC haD).elim
      · exact heq ▸ hCJ
    apply Finset.Subset.antisymm
    · intro C hC
      obtain ⟨hCJ, hCW⟩ := Finset.mem_filter.mp hC
      obtain ⟨a, haC, haW⟩ := Finset.not_subset.mp hCW
      obtain ⟨D, ⟨hDH, haD⟩, _⟩ := hH.2 a ((hJ.1 C hCJ).2 haC)
      have hDL : D ∈ locks W H := Finset.mem_filter.mpr ⟨hDH, fun hDW => haW (hDW haD)⟩
      rcases h C hCJ D hDL with hd | heq
      · exact (Finset.disjoint_left.mp hd haC haD).elim
      · exact heq.symm ▸ hDL
    · intro D hD
      exact Finset.mem_filter.mpr ⟨locked_mem D hD, (Finset.mem_filter.mp hD).2⟩

theorem canonical_projection {Path History Output : Type} [DecidableEq Output]
    (representative : Path ≃ History) (mass : History → ℝ)
    (emit : History → Output) (target : Output) :
    (∑' p : Path, if emit (representative p) = target then mass (representative p) else 0) =
      ∑' h : History, if emit h = target then mass h else 0 := by
  classical
  exact representative.tsum_eq (fun h => if emit h = target then mass h else 0)

theorem silent_closure {S : Type} [Fintype S] [DecidableEq S]
    (E : MatrixOn S) (c : ℝ) (hc : 0 ≤ c ∧ c < 1)
    (hE : ∀ s t, 0 ≤ E s t) (hRows : ∀ s, ∑ t, E s t ≤ c) :
    (∀ s t, Summable (fun n : ℕ => (E^n) s t)) ∧
      silentFold E = 1 + E * silentFold E := by
  classical
  have bounds (n : ℕ) : (∀ s t, 0 ≤ (E ^ n) s t) ∧ (∀ s, ∑ t, (E ^ n) s t ≤ c ^ n) := by
    induction n with
    | zero =>
      constructor
      · intro s t
        by_cases h : s = t <;> simp [h]
      · intro s
        simp [Matrix.one_apply]
    | succ n hn =>
      constructor
      · intro s t
        rw [pow_succ', Matrix.mul_apply]
        exact Finset.sum_nonneg fun u _ => mul_nonneg (hE _ _) (hn.1 _ _)
      · intro s
        simp only [pow_succ', Matrix.mul_apply]
        rw [Finset.sum_comm]
        calc
          (∑ u, ∑ t, E s u * (E ^ n) u t) = ∑ u, E s u * ∑ t, (E ^ n) u t := by
            simp only [Finset.mul_sum]
          _ ≤ ∑ u, E s u * c ^ n :=
            Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hn.2 u) (hE _ _)
          _ ≤ c * c ^ n := by
            rw [← Finset.sum_mul]
            exact mul_le_mul_of_nonneg_right (hRows s) (pow_nonneg hc.1 _)
  have sums (s t : S) : Summable fun n : ℕ => (E ^ n) s t := by
    apply Summable.of_nonneg_of_le (fun n => (bounds n).1 s t) _ (summable_geometric_of_lt_one hc.1 hc.2)
    intro n
    exact (Finset.single_le_sum (fun u _ => (bounds n).1 s u) (Finset.mem_univ t)).trans ((bounds n).2 s)
  refine ⟨sums, ?_⟩
  ext s t
  rw [silentFold, Matrix.add_apply, Matrix.mul_apply, (sums s t).tsum_eq_zero_add]
  simp only [pow_zero, pow_succ', Matrix.mul_apply]
  congr 1
  rw [Summable.tsum_finsetSum]
  · exact Finset.sum_congr rfl fun u _ => tsum_mul_left
  · exact fun u _ => (sums u t).mul_left (E s u)

theorem normalize_next_batches {k : ℕ} {S : Type} [Fintype S]
    (advance : Prefix k → Batch k → MatrixOn S)
    (after : Prefix k → Batch k → Prefix k)
    (suffix : Prefix k → Weights S) (p : Prefix k) (alpha : Weights S)
    (allowed : Finset (Batch k)) (hPositive : 0 < dot alpha (suffix p))
    (hBackward : ∀ s, suffix p s =
      ∑ b ∈ allowed, ∑ t, advance p b s t * suffix (after p b) t) :
    ∑ b ∈ allowed, chosenWeight advance after suffix p alpha b / dot alpha (suffix p) = 1 := by
  classical
  rw [← Finset.sum_div]
  apply (div_eq_iff (ne_of_gt hPositive)).2
  simp only [one_mul, dot, chosenWeight, rowApply]
  calc
    (∑ b ∈ allowed, ∑ t, (∑ s, alpha s * advance p b s t) * suffix (after p b) t)
        = ∑ b ∈ allowed, ∑ s, ∑ t, alpha s * (advance p b s t * suffix (after p b) t) := by
          apply Finset.sum_congr rfl
          intro b _
          simp only [Finset.sum_mul, mul_assoc]
          exact Finset.sum_comm
    _ = _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ => by rw [hBackward s, Finset.mul_sum]; simp only [Finset.mul_sum]

theorem batch_probability {k : ℕ} {S : Type} [Fintype S]
    (advance : Prefix k → Batch k → MatrixOn S)
    (after : Prefix k → Batch k → Prefix k)
    (suffix : Prefix k → Weights S) (last p : Prefix k) (alpha : Weights S) (bs : List (Batch k))
    (hPath : feasibleTranscript advance after suffix last p alpha bs) :
    transcriptProb advance after suffix p alpha bs =
      transcriptMass advance after (suffix last) p alpha bs / dot alpha (suffix p) := by
  induction bs generalizing p alpha with
  | nil =>
    obtain ⟨rfl, hPositive⟩ := hPath
    simp [transcriptProb, transcriptMass, ne_of_gt hPositive]
  | cons b bs ih =>
    obtain ⟨hPositive, hTail⟩ := hPath
    have hNext : 0 < dot (rowApply alpha (advance p b)) (suffix (after p b)) := by
      cases bs with
      | nil => exact hTail.2
      | cons b bs => exact hTail.1
    simp only [transcriptProb, transcriptMass, ih _ _ hTail, chosenWeight]
    field_simp [ne_of_gt hPositive, ne_of_gt hNext]

theorem heat_bath_balance {H L : Type} [Fintype H] [DecidableEq L]
    (lockOf : H → L) (pi : H → ℝ) (h j : H) :
    pi h * heatBath lockOf pi h j = pi j * heatBath lockOf pi j h := by
  by_cases hSame : lockOf h = lockOf j
  · have hFiber : fiberMass lockOf pi h = fiberMass lockOf pi j := by
      unfold fiberMass
      rw [hSame]
    simp only [heatBath, ite_eq_left hSame, ite_eq_left hSame.symm, hFiber]
    ring
  · simp [heatBath, hSame, Ne.symm hSame]

theorem prefix_record_injective {k : ℕ} (R : Finset (Label k)) (L : Homology k)
    (p q : Prefix k) (hp : prefixState R L p) (hq : prefixState R L q)
    (hLocked : lockedPrefix L p = lockedPrefix L q)
    (hFree : freePrefix R L p = freePrefix R L q)
    (_hIndices : ∀ a ∈ R, 0 < a.2) :
    p = q := by
  have bound (u v : Prefix k) (hu : prefixState R L u) (hv : prefixState R L v)
      (hl : lockedPrefix L u = lockedPrefix L v) (hf : freePrefix R L u = freePrefix R L v)
      (i : Fin k) : u i ≤ v i := by
    by_contra! h
    let a : Label k := (i, v i + 1)
    have haR : a ∈ R := hu.1 i (v i + 1) (Nat.succ_pos _) h
    have haNotLocked : ¬ ∃ C ∈ L, a ∈ C := by
      rintro ⟨C, hCL, haC⟩
      rcases hu.2 C hCL with hc | hc
      · have hCu : C ∈ lockedPrefix L u := Finset.mem_filter.mpr ⟨hCL, hc⟩
        have hCv : C ∈ lockedPrefix L v := hl ▸ hCu
        have hConsumed : consumed v C := (Finset.mem_filter.mp hCv).2
        exact (Nat.not_succ_le_self _) (hConsumed a haC)
      · exact (Nat.not_lt.mpr h) (hc a haC)
    let free (w : Prefix k) :=
      R.filter fun a => a.1 = i ∧ a.2 ≤ w a.1 ∧ ¬ ∃ C ∈ L, a ∈ C
    have hSub : free v ⊆ free u := by
      intro b hb
      obtain ⟨hbR, hbi, hbv, hbFree⟩ := Finset.mem_filter.mp hb
      exact Finset.mem_filter.mpr ⟨hbR, hbi, hbv.trans (hbi.symm ▸ h.le), hbFree⟩
    have haIn : a ∈ free u := Finset.mem_filter.mpr ⟨haR, rfl, h, haNotLocked⟩
    have haOut : a ∉ free v := fun ha => (Nat.not_succ_le_self _) (Finset.mem_filter.mp ha).2.2.1
    have hCard := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hSub, fun heq => haOut (heq.symm ▸ haIn)⟩)
    have hFreeCard (w : Prefix k) : (free w).card = freePrefix R L w i := by
      unfold freePrefix
      congr 1
      ext b
      simp only [free, Finset.mem_filter]
      constructor
      · rintro ⟨hbR, hbi, hb, hbF⟩
        exact ⟨hbR, hbi, hbi ▸ hb, hbF⟩
      · rintro ⟨hbR, hbi, hb, hbF⟩
        exact ⟨hbR, hbi, hbi.symm ▸ hb, hbF⟩
    exact (Nat.ne_of_lt hCard) ((hFreeCard v).trans ((congrFun hf i).symm.trans (hFreeCard u).symm))
  funext i
  exact le_antisymm (bound p q hp hq hLocked hFree i)
    (bound q p hq hp hLocked.symm hFree.symm i)

private theorem split_block {k : ℕ} {R : Finset (Label k)} {H : Homology k}
    (hH : legal H R) {C : Block k} (hC : C ∈ H) :
    let refined := H.erase C ∪ C.image (fun a => ({a} : Block k))
    legal refined R ∧ neighbors H refined := by
  classical
  let others := H.erase C
  let singles := C.image (fun a => ({a} : Block k))
  let refined := others ∪ singles
  let parent (B : Block k) := if B ∈ others then B else C
  obtain ⟨⟨hBlocks, hCover⟩, order, hOrder⟩ := hH
  have parent_spec (B : Block k) (hB : B ∈ refined) :
      B.Nonempty ∧ parent B ∈ H ∧ B ⊆ parent B := by
    by_cases hb : B ∈ others
    · have hbH := (Finset.mem_erase.mp hb).2
      simpa [parent, hb] using And.intro (hBlocks B hbH).1 (And.intro hbH (Finset.Subset.refl B))
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ((Finset.mem_union.mp hB).resolve_left hb)
      simpa [parent, hb] using And.intro hC ha
  have same_block (B D : Block k) (hB : B ∈ refined) (hD : D ∈ refined)
      (a : Label k) (haB : a ∈ B) (haD : a ∈ D) : B = D := by
    have hpB := parent_spec B hB
    have hpD := parent_spec D hD
    have haPB := hpB.2.2 haB
    have haPD := hpD.2.2 haD
    obtain ⟨_, _, hUnique⟩ := hCover a ((hBlocks _ hpB.2.1).2 haPB)
    have hEq := (hUnique _ ⟨hpB.2.1, haPB⟩).trans (hUnique _ ⟨hpD.2.1, haPD⟩).symm
    by_cases hParent : parent B = C
    · have single_of_parent (E : Block k) (hE : E ∈ refined) (haE : a ∈ E)
          (hPE : parent E = C) : E = {a} := by
        have hEO : E ∉ others := fun h => (Finset.mem_erase.mp h).1
          (by simpa [parent, h] using hPE)
        obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ((Finset.mem_union.mp hE).resolve_left hEO)
        rw [Finset.mem_singleton.mp haE]
      exact (single_of_parent B hB haB hParent).trans
        (single_of_parent D hD haD (hEq.symm.trans hParent)).symm
    · have hBO : B ∈ others := by
        by_contra h
        exact hParent (by simp [parent, h])
      have hDO : D ∈ others := by
        by_contra h
        exact hParent (hEq.trans (by simp [parent, h]))
      simpa [parent, hBO, hDO] using hEq
  refine ⟨⟨⟨?_, ?_⟩, order ∘ parent, ?_⟩, C, ?_, ?_⟩
  · intro B hB
    have hP := parent_spec B hB
    exact ⟨hP.1, hP.2.2.trans (hBlocks _ hP.2.1).2⟩
  · intro a ha
    obtain ⟨B, ⟨hBH, haB⟩, _⟩ := hCover a ha
    have hNew : ∃ D ∈ refined, a ∈ D := by
      by_cases hBC : B = C
      · subst B
        exact ⟨{a}, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, haB, rfl⟩),
          Finset.mem_singleton_self a⟩
      · exact ⟨B, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hBC, hBH⟩), haB⟩
    obtain ⟨D, hD, haD⟩ := hNew
    exact ⟨D, ⟨hD, haD⟩, fun E ⟨hE, haE⟩ => same_block E D hE hD a haE haD⟩
  · intro B hB D hD i p q hp hq hpq
    have hPB := (parent_spec B hB).2
    have hPD := (parent_spec D hD).2
    exact hOrder _ hPB.1 _ hPD.1 i p q (hPB.2 hp) (hPD.2 hq) hpq
  · intro i
    apply Finset.card_le_one.mpr
    rintro ⟨j, p⟩ hp ⟨l, q⟩ hq
    obtain ⟨hpC, hji⟩ := Finset.mem_filter.mp hp
    obtain ⟨hqC, hli⟩ := Finset.mem_filter.mp hq
    change j = i at hji
    change l = i at hli
    subst j
    subst l
    rcases lt_trichotomy p q with h | h | h
    · exact (lt_irrefl _ (hOrder C hC C hC i p q hpC hqC h)).elim
    · exact congrArg (Prod.mk i) h
    · exact (lt_irrefl _ (hOrder C hC C hC i q p hqC hpC h)).elim
  · apply Finset.Subset.antisymm
    · intro B hB
      obtain ⟨hbH, hbC⟩ := Finset.mem_filter.mp hB
      have hBO : B ∈ others := Finset.mem_erase.mpr
        ⟨fun h => hbC (h.symm ▸ Finset.Subset.refl C), hbH⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hBO, hbC⟩
    · intro B hB
      obtain ⟨hBR, hBC⟩ := Finset.mem_filter.mp hB
      rcases Finset.mem_union.mp hBR with hBO | hBS
      · exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hBO).2, hBC⟩
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hBS
        exact (hBC (Finset.singleton_subset_iff.mpr ha)).elim

theorem local_window_connectivity {k : ℕ} (R : Finset (Label k)) (H J : Homology k)
    (hH : legal H R) (hJ : legal J R) :
    Relation.ReflTransGen (fun H' J' : Homology k =>
      legal H' R ∧ legal J' R ∧ neighbors H' J') H J := by
  classical
  let step (H' J' : Homology k) := legal H' R ∧ legal J' R ∧ neighbors H' J'
  let discrete : Homology k := R.image (fun a => ({a} : Block k))
  let nontrivial (H' : Homology k) := H'.filter fun C => 1 < C.card
  have reaches (n : ℕ) : ∀ H' : Homology k, (nontrivial H').card = n →
      legal H' R → Relation.ReflTransGen step H' discrete := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro H' hSize hLegal
      by_cases hx : ∃ C ∈ H', 1 < C.card
      · obtain ⟨C, hC, hMulti⟩ := hx
        let refined := H'.erase C ∪ C.image (fun a => ({a} : Block k))
        obtain ⟨hR, hN⟩ := split_block hLegal hC
        have hSubset : nontrivial refined ⊆ (nontrivial H').erase C := by
          intro B hB
          obtain ⟨hBR, hBM⟩ := Finset.mem_filter.mp hB
          rcases Finset.mem_union.mp hBR with hBO | hBS
          · obtain ⟨hBC, hBH⟩ := Finset.mem_erase.mp hBO
            exact Finset.mem_erase.mpr ⟨hBC, Finset.mem_filter.mpr ⟨hBH, hBM⟩⟩
          · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hBS
            simp at hBM
        have hProper : (nontrivial refined).card < n := by
          rw [← hSize]
          exact (Finset.card_le_card hSubset).trans_lt
            (Finset.card_erase_lt_of_mem (Finset.mem_filter.mpr ⟨hC, hMulti⟩))
        exact Relation.ReflTransGen.head ⟨hLegal, hR, hN⟩
          (ih _ hProper refined rfl hR)
      · have hSingle (C : Block k) (hC : C ∈ H') : ∃ a, C = {a} :=
          Finset.card_eq_one.mp (le_antisymm
            (Nat.le_of_not_gt fun hc => hx ⟨C, hC, hc⟩) (hLegal.1.1 C hC).1.card_pos)
        have hEq : H' = discrete := by
          ext C
          constructor
          · intro hC
            have hSub := (hLegal.1.1 C hC).2
            obtain ⟨a, rfl⟩ := hSingle C hC
            exact Finset.mem_image.mpr ⟨a, hSub (Finset.mem_singleton_self a), rfl⟩
          · intro hC
            obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hC
            obtain ⟨B, ⟨hB, haB⟩, _⟩ := hLegal.1.2 a ha
            obtain ⟨b, rfl⟩ := hSingle B hB
            have h : a = b := Finset.mem_singleton.mp haB
            simpa [h] using hB
        rw [hEq]
  have reverse {A B : Homology k} (h : Relation.ReflTransGen step A B) :
      Relation.ReflTransGen step B A := by
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ h ih =>
      obtain ⟨hA, hB, W, hOne, hLocks⟩ := h
      exact Relation.ReflTransGen.head ⟨hB, hA, W, hOne, hLocks.symm⟩ ih
  exact (reaches _ H rfl hH).trans (reverse (reaches _ J rfl hJ))

end CollapsedHomology
