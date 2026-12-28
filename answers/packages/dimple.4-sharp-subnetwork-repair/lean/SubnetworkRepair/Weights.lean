module

public import SubnetworkRepair.Unit

set_option autoImplicit false

@[expose] public section

namespace SubnetworkRepairProof

open SubnetworkRepairDraft

open Finset

theorem subset_sum_formula {I : Type*} [DecidableEq I] (S : Finset I)
    (w : I → ℝ) (nonnegative : ∀ i, 0 ≤ w i) :
    ∃ side ⊆ S, 2 * weightOn w side ≤ weightOn w S ∧
      (∀ J ⊆ S, 2 * weightOn w J ≤ weightOn w S → weightOn w J ≤ weightOn w side) ∧
      ∀ B : ℝ, (∃ J ⊆ S, weightOn w J ≤ B ∧ weightOn w (S \ J) ≤ B) ↔
        weightOn w S - weightOn w side ≤ B := by
  let parts := S.powerset.filter (fun J => 2 * weightOn w J ≤ weightOn w S)
  have h0 : ∅ ∈ parts := by
    have h := weights_mono nonnegative (empty_subset S)
    have h' : weightOn w ∅ = 0 := by simp [weightOn]
    exact mem_filter.mpr ⟨mem_powerset.mpr (empty_subset S),by linarith⟩
  obtain ⟨side,hs,hm⟩ := exists_max_image parts (weightOn w) ⟨_,h0⟩
  obtain ⟨hsub,hhalf⟩ := mem_filter.mp hs
  have sub := mem_powerset.mp hsub
  have best (J) (hJ : J ⊆ S) (h : 2 * weightOn w J ≤ weightOn w S) :=
    hm J (mem_filter.mpr ⟨mem_powerset.mpr hJ,h⟩)
  refine ⟨side,sub,hhalf,best,fun B => ?_⟩
  constructor
  · rintro ⟨J,hJ,h1,h2⟩
    have he : weightOn w (S \ J) + weightOn w J = weightOn w S := sum_sdiff hJ
    by_cases h : 2 * weightOn w J ≤ weightOn w S
    · have := best J hJ h
      linarith
    · have := best (S \ J) sdiff_subset (by linarith)
      linarith
  · intro h
    have he : weightOn w (S \ side) + weightOn w side = weightOn w S := sum_sdiff sub
    exact ⟨side,sub,by linarith,by linarith⟩

theorem weighted_threshold
    {I T A G N : Type*} [DecidableEq I] [DecidableEq A] [Fintype T] [Nonempty T]
    (active : Finset I) (coverage : T → Finset I) (record : N → I → A) (guide : N → G)
    (w : I → ℝ) (nonnegative : ∀ i, 0 ≤ w i)
    (separation : ∀ a b, a ≠ b → guide a = guide b →
      ∃ t, coverage t ∩ active ⊆ differing active (record a) (record b))
    (witness : ∀ t, ∃ a b, a ≠ b ∧ guide a = guide b ∧
      differing active (record a) (record b) = coverage t ∩ active) :
    ∃ t, ∃ J ⊆ coverage t ∩ active, ∀ B : ℝ,
      (∃ a b observed, a ≠ b ∧ guide a = guide b ∧
        errorCost active w (record a) observed ≤ B ∧
        errorCost active w (record b) observed ≤ B) ↔
      max (weightOn w J) (weightOn w ((coverage t ∩ active) \ J)) ≤ B := by
  let S := fun t => coverage t ∩ active
  let cost := fun t J => max (weightOn w J) (weightOn w (S t \ J))
  have opt (t) := exists_min_image (S t).powerset (cost t) (powerset_nonempty (S t))
  let side := fun t => (opt t).choose
  obtain ⟨t,_,ht⟩ := exists_min_image univ (fun t => cost t (side t)) univ_nonempty
  have sub : side t ⊆ S t := mem_powerset.mp (opt t).choose_spec.1
  refine ⟨t,side t,sub,fun B => ?_⟩
  rw [weighted_ambiguity_criterion active coverage record guide w B nonnegative separation witness]
  constructor
  · rintro ⟨q,J,hJ,hl,hr⟩
    exact (ht q (mem_univ _)).trans (((opt q).choose_spec.2 J (mem_powerset.mpr hJ)).trans
      (max_le hl hr))
  · exact fun h => ⟨t,side t,sub,max_le_iff.mp h⟩

lemma strict_vote_unique {I T B : Type*} [DecidableEq I] [DecidableEq B]
    {active : Finset I} {coverage : T → Finset I} {votes : I → T → B}
    {w : I → ℝ} (nonnegative : ∀ i, 0 ≤ w i) {t : T} {x y : B}
    (hx : weightOn w (coverage t ∩ active) < 2 * voteMass active coverage votes w t x)
    (hy : weightOn w (coverage t ∩ active) < 2 * voteMass active coverage votes w t y) :
    x = y := by
  by_contra h
  let S := votePositions active coverage votes t x
  have sub : S ⊆ coverage t ∩ active := filter_subset _ _
  have hsub : votePositions active coverage votes t y ⊆ (coverage t ∩ active) \ S := by
    intro i hi
    obtain ⟨ha,he⟩ := mem_filter.mp hi
    exact mem_sdiff.mpr ⟨ha,fun hs => h ((mem_filter.mp hs).2.symm.trans he)⟩
  have sum : weightOn w ((coverage t ∩ active) \ S) + weightOn w S =
      weightOn w (coverage t ∩ active) := sum_sdiff sub
  have hy' := weights_mono nonnegative hsub
  change _ < 2 * weightOn w S at hx
  unfold voteMass at hy
  linarith

theorem local_repair
    {I T A B N G : Type*} [DecidableEq I] [DecidableEq A] [DecidableEq B]
    (active : Finset I) (coverage : T → Finset I)
    (record : N → I → A) (trinet : N → T → B) (project : I → A → T → B) (guide : N → G)
    (compatible : ∀ n i t, i ∈ coverage t → project i (record n i) t = trinet n t)
    (encode : ∀ n m, guide n = guide m → (∀ t, trinet n t = trinet m t) → n = m)
    (truth : N) (observed : I → A) (w : I → ℝ) (nonnegative : ∀ i, 0 ≤ w i)
    (good : ∀ t, weightOn w (coverage t ∩ active) <
      2 * weightOn w (kept (coverage t ∩ active) (record truth) observed)) :
    ∀ m, (guide m = guide truth ∧ ∀ t, weightOn w (coverage t ∩ active) <
      2 * voteMass active coverage (fun i t => project i (observed i) t) w t (trinet m t)) ↔
        m = truth ∧ ∀ i, record m i = record truth i := by
  have wins (t) : weightOn w (coverage t ∩ active) <
      2 * voteMass active coverage (fun i t => project i (observed i) t) w t (trinet truth t) := by
    refine lt_of_lt_of_le (good t) (mul_le_mul_of_nonneg_left (weights_mono nonnegative ?_)
      (by norm_num))
    intro i hi
    obtain ⟨ha,he⟩ := mem_kept.mp hi
    refine mem_filter.mpr ⟨ha,?_⟩
    exact (congrArg (fun z => project i z t) he.symm).trans
      (compatible truth i t (mem_inter.mp ha).1)
  intro m
  constructor
  · rintro ⟨hg,h⟩
    have eq := encode m truth hg (fun t => strict_vote_unique nonnegative (h t) (wins t))
    exact ⟨eq, by rw [eq]; exact fun _ => rfl⟩
  · rintro ⟨rfl,_⟩
    exact ⟨rfl,wins⟩

theorem weighted_repair
    {I T A B N G : Type*} [DecidableEq I] [DecidableEq A] [DecidableEq B]
    (active : Finset I) (coverage : T → Finset I)
    (record : N → I → A) (trinet : N → T → B) (project : I → A → T → B) (guide : N → G)
    (compatible : ∀ n i t, i ∈ coverage t → project i (record n i) t = trinet n t)
    (encode : ∀ n m, guide n = guide m → (∀ t, trinet n t = trinet m t) → n = m)
    (truth : N) (observed : I → A) (w : I → ℝ) (budget : ℝ)
    (nonnegative : ∀ i, 0 ≤ w i)
    (errors : errorCost active w (record truth) observed ≤ budget)
    (noSplit : ∀ t, ¬ ∃ left ⊆ coverage t ∩ active,
      weightOn w left ≤ budget ∧ weightOn w ((coverage t ∩ active) \ left) ≤ budget) :
    ∀ m, (guide m = guide truth ∧ ∀ t, weightOn w (coverage t ∩ active) <
      2 * voteMass active coverage (fun i t => project i (observed i) t) w t (trinet m t)) ↔
        m = truth ∧ ∀ i, record m i = record truth i := by
  have wins := weighted_majority_identifies_each_trinet active coverage record trinet project
    compatible truth observed w budget nonnegative errors noSplit
  intro m
  constructor
  · rintro ⟨hg,h⟩
    have eq := encode m truth hg (fun t => strict_vote_unique nonnegative (h t) (wins t))
    exact ⟨eq, by rw [eq]; exact fun _ => rfl⟩
  · rintro ⟨rfl,_⟩
    exact ⟨rfl,wins⟩

end SubnetworkRepairProof
