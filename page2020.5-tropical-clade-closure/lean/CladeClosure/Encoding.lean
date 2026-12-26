import CladeClosure.Joint
import CladeClosure.Padding

namespace CladeClosure

theorem triple_symmetric (a b : ℝ) (x y : Fin 3) :
    tripleMetric a b x y = tripleMetric a b y x := by
  fin_cases x <;> fin_cases y <;> simp [tripleMetric]

theorem triple_ultrametric (a b : ℝ) : IsUltrametric (tripleMetric a b) := by
  refine ⟨triple_symmetric a b, ?_⟩
  intro x y z hxy hxz hyz
  fin_cases x <;> fin_cases y <;> fin_cases z <;>
    simp_all [tripleMetric, max_assoc, max_left_comm, max_comm]

theorem triple_lt (a b H : ℝ) (hH : 0 < H) (ha : a < H) (hb : b < H)
    (x y : Fin 3) : tripleMetric a b x y < H := by
  fin_cases x <;> fin_cases y <;> simp_all [tripleMetric, max_lt_iff]

theorem triple_no_equilateral (a b : ℝ) (hab : a ≠ b) :
    NoEquilateral (tripleMetric a b) := by
  intro x y z hxy hxz hyz heq
  fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all [tripleMetric]

theorem block_ultrametric {R : Type*} [DecidableEq R]
    (S : Dissimilarity R) (A B : R → ℝ) (H : ℝ) (hH : 0 < H)
    (hS : IsUltrametric S) (hSH : ∀ r s, r ≠ s → H ≤ S r s)
    (hA : ∀ r, A r < H) (hB : ∀ r, B r < H) :
    IsUltrametric (blockMetric S A B) := by
  constructor
  · rintro ⟨r,a⟩ ⟨s,b⟩
    by_cases hrs : r = s
    · subst s
      simp [blockMetric, triple_symmetric]
    · simp [blockMetric, hrs, Ne.symm hrs, hS.1 r s]
  · rintro ⟨r,a⟩ ⟨s,b⟩ ⟨t,c⟩ hxy hxz hyz
    by_cases hrs : r = s
    · subst s
      by_cases hrt : r = t
      · subst t
        have hab : a ≠ b := by simpa using hxy
        have hac : a ≠ c := by simpa using hxz
        have hbc : b ≠ c := by simpa using hyz
        simpa [blockMetric] using (triple_ultrametric (A r) (B r)).2 a b c hab hac hbc
      · have hi := (triple_lt (A r) (B r) H hH (hA r) (hB r) a b).le
        have hs := hSH r t hrt
        simpa [blockMetric, hrt] using hi.trans hs
    · by_cases hrt : r = t
      · subst t
        simpa [blockMetric, hrs, Ne.symm hrs, hS.1 s r] using
          (le_max_right (tripleMetric (A r) (B r) a c) (S r s))
      · by_cases hst : s = t
        · subst t
          simpa [blockMetric, hrs] using
            (le_max_left (S r s) (tripleMetric (A s) (B s) b c))
        · simpa [blockMetric, hrs, hrt, hst] using hS.2 r s t hrs hrt hst

theorem block_no_equilateral {R : Type*} [DecidableEq R]
    (S : Dissimilarity R) (A B : R → ℝ) (H : ℝ) (hH : 0 < H)
    (hS : NoEquilateral S) (hSH : ∀ r s, r ≠ s → H ≤ S r s)
    (hA : ∀ r, A r < H) (hB : ∀ r, B r < H) (hne : ∀ r, A r ≠ B r) :
    NoEquilateral (blockMetric S A B) := by
  rintro ⟨r,a⟩ ⟨s,b⟩ ⟨t,c⟩ hxy hxz hyz heq
  by_cases hrs : r = s
  · subst s
    by_cases hrt : r = t
    · subst t
      apply triple_no_equilateral (A r) (B r) (hne r) a b c
        (by simpa using hxy) (by simpa using hxz) (by simpa using hyz)
      simpa [blockMetric] using heq
    · have hi := triple_lt (A r) (B r) H hH (hA r) (hB r) a b
      have hs := hSH r t hrt
      have he := heq.1
      simp only [blockMetric, if_pos rfl, if_neg hrt] at he
      linarith
  · by_cases hrt : r = t
    · subst t
      have hi := triple_lt (A r) (B r) H hH (hA r) (hB r) a c
      have hs := hSH r s hrs
      have he := heq.1
      simp only [blockMetric, if_neg hrs, if_pos rfl] at he
      linarith
    · by_cases hst : s = t
      · subst t
        have hi := triple_lt (A s) (B s) H hH (hA s) (hB s) b c
        have hs := hSH r s hrs
        have he := heq.2
        simp only [blockMetric, if_neg hrs, if_pos rfl] at he
        linarith
      · apply hS r s t hrs hrt hst
        simpa [blockMetric, hrs, hrt, hst] using heq

theorem block_positive {R : Type*} [DecidableEq R]
    (S : Dissimilarity R) (A B : R → ℝ)
    (hS : ∀ r s, r ≠ s → 0 < S r s) (hA : ∀ r, 0 < A r) (hB : ∀ r, 0 < B r) :
    ∀ x y, x ≠ y → 0 < blockMetric S A B x y := by
  rintro ⟨r,a⟩ ⟨s,b⟩ hxy
  by_cases hrs : r = s
  · subst s
    have hab : a ≠ b := by simpa using hxy
    fin_cases a <;> fin_cases b <;> simp_all [blockMetric, tripleMetric, lt_max_iff]
  · simpa [blockMetric, hrs] using hS r s hrs

theorem comb_skeleton_ultrametric (n : ℕ) (H : ℝ) :
    IsUltrametric (combSkeleton n H) := by
  constructor
  · intro a b
    simp [combSkeleton, max_comm]
  · intro a b c _ _ _
    have h : max (a.val : ℝ) (b.val : ℝ) ≤
        max (max (a.val : ℝ) (c.val : ℝ)) (max (b.val : ℝ) (c.val : ℝ)) := by
      apply max_le
      · exact (le_max_left _ _).trans (le_max_left _ _)
      · exact (le_max_left _ _).trans (le_max_right _ _)
    simpa only [combSkeleton, ← add_max] using add_le_add_left h H

theorem comb_skeleton_high (n : ℕ) (H : ℝ) (a b : Fin n) :
    H ≤ combSkeleton n H a b := by
  have h : 0 ≤ max (a.val : ℝ) (b.val : ℝ) := le_trans (by positivity) (le_max_left _ _)
  unfold combSkeleton
  linarith

theorem max_triangle_eq_forces_tie (a b c : ℝ)
    (h₁ : max a b = max a c) (h₂ : max a b = max b c) :
    a = b ∨ a = c ∨ b = c := by
  rcases le_total a b with hab | hba
  · rcases le_total b c with hbc | hcb
    · have hac := hab.trans hbc
      simp only [max_eq_right hab, max_eq_right hac, max_eq_right hbc] at h₁ h₂
      exact Or.inr (Or.inr h₁)
    · rcases le_total a c with hac | hca
      · simp only [max_eq_right hab, max_eq_right hac, max_eq_left hcb] at h₁ h₂
        exact Or.inr (Or.inr h₁)
      · simp only [max_eq_right hab, max_eq_left hca, max_eq_left hcb] at h₁ h₂
        exact Or.inl h₁.symm
  · rcases le_total a c with hac | hca
    · have hbc := hba.trans hac
      simp only [max_eq_left hba, max_eq_right hac, max_eq_right hbc] at h₁ h₂
      exact Or.inr (Or.inl h₁)
    · rcases le_total b c with hbc | hcb
      · simp only [max_eq_left hba, max_eq_left hca, max_eq_right hbc] at h₁ h₂
        exact Or.inr (Or.inl h₂)
      · simp only [max_eq_left hba, max_eq_left hca, max_eq_left hcb] at h₁ h₂
        exact Or.inl h₂

theorem comb_skeleton_no_equilateral (n : ℕ) (H : ℝ) :
    NoEquilateral (combSkeleton n H) := by
  intro a b c hab hac hbc heq
  have h₁ : max (a.val : ℝ) (b.val : ℝ) = max (a.val : ℝ) (c.val : ℝ) := by
    have h := heq.1
    unfold combSkeleton at h
    linarith
  have h₂ : max (a.val : ℝ) (b.val : ℝ) = max (b.val : ℝ) (c.val : ℝ) := by
    have h := heq.2
    unfold combSkeleton at h
    linarith
  rcases max_triangle_eq_forces_tie _ _ _ h₁ h₂ with h | h | h
  · apply hab
    apply Fin.ext
    exact_mod_cast h
  · apply hac
    apply Fin.ext
    exact_mod_cast h
  · apply hbc
    apply Fin.ext
    exact_mod_cast h

variable {R I : Type*} [Fintype R] [DecidableEq R] [Fintype I] [Nonempty I]

theorem finiteMax_add_const (f : I → ℝ) (c : ℝ) :
    finiteMax (fun j => f j + c) = finiteMax f + c := by
  apply le_antisymm
  · apply finiteMax_le
    intro j
    exact add_le_add_right (le_finiteMax f j) c
  · obtain ⟨j, hj⟩ := finiteMax_attained f
    have h := le_finiteMax (fun j => f j + c) j
    simpa only [hj] using h

theorem finiteMax_pair_max (f g : I → ℝ) :
    finiteMax (fun j => max (f j) (g j)) = max (finiteMax f) (finiteMax g) := by
  apply le_antisymm
  · apply finiteMax_le
    intro j
    exact max_le_max (le_finiteMax f j) (le_finiteMax g j)
  · apply max_le
    · apply finiteMax_le
      intro j
      exact (le_max_left _ _).trans (le_finiteMax (fun j => max (f j) (g j)) j)
    · apply finiteMax_le
      intro j
      exact (le_max_right _ _).trans (le_finiteMax (fun j => max (f j) (g j)) j)

theorem encoded_pair_values (S : Dissimilarity R) (A B : R → I → ℝ)
    (λ : I → ℝ) (r : R) :
    tropical (fun j => blockMetric S (fun r => A r j) (fun r => B r j)) λ (r,0) (r,1) = rowMax A λ r ∧
    tropical (fun j => blockMetric S (fun r => A r j) (fun r => B r j)) λ (r,0) (r,2) = rowMax B λ r ∧
    tropical (fun j => blockMetric S (fun r => A r j) (fun r => B r j)) λ (r,1) (r,2) = max (rowMax A λ r) (rowMax B λ r) := by
  constructor
  · simp [tropical, blockMetric, tripleMetric, rowMax]
  constructor
  · simp [tropical, blockMetric, tripleMetric, rowMax]
  · have h12 : ∀ j, tripleMetric (A r j) (B r j) (1 : Fin 3) 2 = max (A r j) (B r j) := by
      intro j
      norm_num [tripleMetric]
    simp only [tropical, blockMetric, if_pos rfl, h12, add_max]
    exact finiteMax_pair_max (fun j => λ j + A r j) (fun j => λ j + B r j)

theorem encoded_external (S : Dissimilarity R) (A B : R → I → ℝ)
    (λ : I → ℝ) (r s : R) (hrs : r ≠ s) (a b : Fin 3) :
    tropical (fun j => blockMetric S (fun r => A r j) (fun r => B r j)) λ (r,a) (s,b) =
      S r s + finiteMax λ := by
  simp only [tropical, blockMetric, if_neg hrs, finiteMax_add_const, add_comm]

theorem cherry_height (u : Dissimilarity (R × Fin 3))
    (hs : ∀ x y, u x y = u y x) (r : R) :
    height u (cherryQuery r).taxa (cherryQuery r).hasPair = u (r,0) (r,1) := by
  apply le_antisymm
  · apply height_le
    intro a ha b hb hab
    simp only [cherryQuery, cherryPair, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact False.elim (hab rfl)
    · exact le_rfl
    · exact (hs _ _).le
    · exact False.elim (hab rfl)
  · exact internal_le_height u (cherryQuery r).hasPair
      (by simp [cherryQuery, cherryPair]) (by simp [cherryQuery, cherryPair]) (by simp)

theorem encoded_margin (S : Dissimilarity R) (A B : R → I → ℝ)
    (hS : ∀ r s, S r s = S s r)
    (hB : ∀ r s, r ≠ s → ∀ j, B r j ≤ S r s)
    (λ : I → ℝ) (r : R) :
    separation (tropical (fun j => blockMetric S (fun r => A r j) (fun r => B r j)) λ)
      (cherryQuery r).taxa (cherryQuery r).hasPair (cherryQuery r).proper =
      rowMax B λ r - rowMax A λ r := by
  let U := fun j => blockMetric S (fun r => A r j) (fun r => B r j)
  let w := tropical U λ
  have hsym : ∀ x y, w x y = w y x := by
    rintro ⟨s,a⟩ ⟨t,b⟩
    apply congrArg finiteMax
    funext j
    by_cases hst : s = t
    · subst t
      simp [U, blockMetric, triple_symmetric]
    · simp [U, blockMetric, hst, Ne.symm hst, hS s t]
  have hvals := encoded_pair_values S A B λ r
  have hh : height w (cherryQuery r).taxa (cherryQuery r).hasPair = rowMax A λ r := by
    rw [cherry_height w hsym r]
    exact hvals.1
  have hmin : (crossPairs (cherryQuery r).taxa).inf'
      (crossPairs_nonempty (cherryQuery r).hasPair (cherryQuery r).proper)
      (fun p => w p.1 p.2) = rowMax B λ r := by
    apply le_antisymm
    · have hp : ((r,0),(r,2)) ∈ crossPairs (cherryQuery r).taxa := by
        simp [crossPairs, cherryQuery, cherryPair]
      have hi := Finset.inf'_le (fun p : (R × Fin 3) × (R × Fin 3) => w p.1 p.2) hp
      exact hi.trans hvals.2.1.le
    · apply Finset.le_inf'
      rintro ⟨⟨s,a⟩,⟨t,b⟩⟩ hp
      simp only [crossPairs, Finset.mem_product, Finset.mem_sdiff,
        Finset.mem_univ, true_and] at hp
      have hx := hp.1
      simp only [cherryQuery, cherryPair, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hx | hx <;> cases hx
      · by_cases hrt : r = t
        · subst t
          have hb2 : b = 2 := by
            fin_cases b <;> simp_all [cherryQuery, cherryPair]
          subst b
          exact hvals.2.1.ge
        · rw [encoded_external S A B λ r t hrt 0 b]
          apply finiteMax_le
          intro j
          have hj := le_finiteMax λ j
          have hb := hB r t hrt j
          change λ j + B r j ≤ S r t + finiteMax λ
          linarith
      · by_cases hrt : r = t
        · subst t
          have hb2 : b = 2 := by
            fin_cases b <;> simp_all [cherryQuery, cherryPair]
          subst b
          rw [hvals.2.2]
          exact le_max_right _ _
        · rw [encoded_external S A B λ r t hrt 1 b]
          apply finiteMax_le
          intro j
          have hj := le_finiteMax λ j
          have hb := hB r t hrt j
          change λ j + B r j ≤ S r t + finiteMax λ
          linarith
  unfold separation
  rw [hmin, hh]

theorem encoded_joint_iff (S : Dissimilarity R) (A B : R → I → ℝ)
    (hS : ∀ r s, S r s = S s r)
    (hB : ∀ r s, r ≠ s → ∀ j, B r j ≤ S r s) :
    (∃ λ, ∀ r, IsClade
      (tropical (fun j => blockMetric S (fun r => A r j) (fun r => B r j)) λ)
      (cherryPair r)) ↔ ∃ λ, StrictMatrix A B λ := by
  constructor
  · rintro ⟨λ, hλ⟩
    refine ⟨λ, fun r => ?_⟩
    have hg := (clade_iff_positive_separation _ (cherryQuery r).hasPair
      (cherryQuery r).proper).mp (hλ r)
    rw [encoded_margin S A B hS hB λ r] at hg
    linarith
  · rintro ⟨λ, hλ⟩
    refine ⟨λ, fun r => ?_⟩
    apply (clade_iff_positive_separation _ (cherryQuery r).hasPair (cherryQuery r).proper).mpr
    rw [encoded_margin S A B hS hB λ r]
    exact sub_pos.mpr (hλ r)

theorem encoded_topology_iff (S : Dissimilarity R) (A B : R → I → ℝ)
    (hB : ∀ r s, r ≠ s → ∀ j, B r j < S r s) (λ : I → ℝ) :
    MatchesBlockTopology S
      (tropical (fun j => blockMetric S (fun r => A r j) (fun r => B r j)) λ) ↔
      StrictMatrix A B λ := by
  constructor
  · rintro ⟨L, _, ht⟩ r
    have hv := encoded_pair_values S A B λ r
    have hr := (ht r).1
    rwa [hv.1, hv.2.1] at hr
  · intro h
    refine ⟨finiteMax λ, encoded_external S A B λ, ?_⟩
    intro r
    have hv := encoded_pair_values S A B λ r
    rw [hv.1, hv.2.1, hv.2.2]
    refine ⟨h r, max_eq_right (h r).le, ?_⟩
    intro s hrs
    apply (finiteMax_lt_iff _ _).mpr
    intro j
    have hj := le_finiteMax λ j
    have hb := hB r s hrs j
    change λ j + B r j < S r s + finiteMax λ
    linarith

theorem integer_binary_encoding {q : ℕ} (A B : Fin q → I → ℤ)
    (W : ℤ) (hW : 0 ≤ W)
    (hA : ∀ r j, |A r j| ≤ W) (hB : ∀ r j, |B r j| ≤ W)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1)
    (hsmall : ((Fintype.card I : ℝ) + (q : ℝ)) * ε < 1) :
    (∀ j, IsUltrametric (integerBlocks A B W ε j) ∧
      NoEquilateral (integerBlocks A B W ε j) ∧
      ∀ x y, x ≠ y → 0 < integerBlocks A B W ε j x y) ∧
    ((∃ λ, MatrixMargin (fun r j => (A r j : ℝ)) (fun r j => (B r j : ℝ)) 0 λ) ↔
      ∃ λ, MatchesBlockTopology (combSkeleton q (2 * (W : ℝ) + 3))
        (tropical (integerBlocks A B W ε) λ)) := by
  classical
  let A' : Fin q → I → ℝ := fun r j => (A r j : ℝ) - ε + ((W : ℝ) + 1)
  let B' : Fin q → I → ℝ := fun r j => (B r j : ℝ) + ((W : ℝ) + 1)
  let H : ℝ := 2 * (W : ℝ) + 3
  let S := combSkeleton q H
  have hWr : 0 ≤ (W : ℝ) := by exact_mod_cast hW
  have hH : 0 < H := by dsimp [H]; linarith
  have hA' : ∀ r j, 0 < A' r j ∧ A' r j < H := by
    intro r j
    have hlo : -(W : ℝ) ≤ (A r j : ℝ) := by exact_mod_cast (abs_le.mp (hA r j)).1
    have hhi : (A r j : ℝ) ≤ (W : ℝ) := by exact_mod_cast (abs_le.mp (hA r j)).2
    dsimp [A', H]
    constructor <;> linarith
  have hB' : ∀ r j, 0 < B' r j ∧ B' r j < H := by
    intro r j
    have hlo : -(W : ℝ) ≤ (B r j : ℝ) := by exact_mod_cast (abs_le.mp (hB r j)).1
    have hhi : (B r j : ℝ) ≤ (W : ℝ) := by exact_mod_cast (abs_le.mp (hB r j)).2
    dsimp [B', H]
    constructor <;> linarith
  have hSH : ∀ r s : Fin q, r ≠ s → H ≤ S r s := fun r s _ => comb_skeleton_high q H r s
  have hne : ∀ r j, A' r j ≠ B' r j := by
    intro r j h
    apply integer_shift_no_ties (A r j) (B r j) ε hε hε1
    dsimp [A', B'] at h
    linarith
  constructor
  · intro j
    refine ⟨block_ultrametric S (fun r => A' r j) (fun r => B' r j) H hH
      (comb_skeleton_ultrametric q H) hSH (fun r => (hA' r j).2) (fun r => (hB' r j).2), ?_, ?_⟩
    · exact block_no_equilateral S (fun r => A' r j) (fun r => B' r j) H hH
        (comb_skeleton_no_equilateral q H) hSH (fun r => (hA' r j).2)
        (fun r => (hB' r j).2) (fun r => hne r j)
    · exact block_positive S (fun r => A' r j) (fun r => B' r j)
        (fun r s hrs => hH.trans_le (hSH r s hrs))
        (fun r => (hA' r j).1) (fun r => (hB' r j).1)
  · have hc : ((Fintype.card I : ℝ) + (Fintype.card (Fin q) : ℝ)) * ε < 1 := by
      simpa only [Fintype.card_fin] using hsmall
    rw [weak_integer_iff_strict A B ε hε hc]
    have hshift : ∀ λ, StrictMatrix (fun r j => (A r j : ℝ) - ε)
        (fun r j => (B r j : ℝ)) λ ↔ StrictMatrix A' B' λ := by
      intro λ
      unfold StrictMatrix
      constructor <;> intro h r
      · have ha := rowMax_shift (fun r j => (A r j : ℝ) - ε) λ r ((W : ℝ) + 1)
        have hb := rowMax_shift (fun r j => (B r j : ℝ)) λ r ((W : ℝ) + 1)
        change rowMax A' λ r < rowMax B' λ r
        change rowMax A' λ r = _ at ha
        change rowMax B' λ r = _ at hb
        rw [ha, hb]
        exact add_lt_add_right (h r) _
      · have ha := rowMax_shift (fun r j => (A r j : ℝ) - ε) λ r ((W : ℝ) + 1)
        have hb := rowMax_shift (fun r j => (B r j : ℝ)) λ r ((W : ℝ) + 1)
        have hr := h r
        change rowMax A' λ r = _ at ha
        change rowMax B' λ r = _ at hb
        rw [ha, hb] at hr
        linarith
    have htop : ∀ λ, MatchesBlockTopology S (tropical (integerBlocks A B W ε) λ) ↔
        StrictMatrix A' B' λ := by
      intro λ
      exact encoded_topology_iff S A' B'
        (fun r s hrs j => (hB' r j).2.trans_le (hSH r s hrs)) λ
    constructor
    · rintro ⟨λ, hλ⟩
      exact ⟨λ, (htop λ).mpr ((hshift λ).mp hλ)⟩
    · rintro ⟨λ, hλ⟩
      exact ⟨λ, (hshift λ).mpr ((htop λ).mp hλ)⟩

end CladeClosure
