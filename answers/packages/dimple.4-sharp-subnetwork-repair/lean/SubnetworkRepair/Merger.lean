module

public import SubnetworkRepair.Main
public import SubnetworkRepair.MergerDefs

set_option autoImplicit false

@[expose] public section

namespace SubnetworkRepairProof

open SubnetworkRepairDraft

open Finset

lemma mem_kept {I A : Type*} [DecidableEq I] [DecidableEq A]
    {active : Finset I} {truth observed : I → A} {i : I} :
    i ∈ kept active truth observed ↔ i ∈ active ∧ truth i = observed i := by
  simp only [kept, differing, mem_sdiff, mem_filter, ne_eq]
  tauto

lemma kept_add_cost {I A : Type*} [DecidableEq I] [DecidableEq A]
    (active : Finset I) (w : I → ℝ) (truth observed : I → A) :
    weightOn w (kept active truth observed) + errorCost active w truth observed =
      weightOn w active :=
  sum_sdiff (filter_subset _ _)

lemma eligible_of_feasible {I A N G R : Type*} [DecidableEq I] [DecidableEq A]
    {p : Merger I A N G R} {active : Finset I} {observed : I → A} {g : G}
    {n : N} {selected : Finset I} (h : p.feasible active observed g n selected) :
    p.eligible active observed g n := by
  refine ⟨h.1, Subset.rfl, ?_⟩
  intro r hr
  obtain ⟨i,hi,hs⟩ := h.2.2 r hr
  exact ⟨i,h.2.1 hi,hs⟩

theorem binary_size (leaves tree reticulation edges : ℕ)
    (outgoing : edges = 2 * tree + reticulation)
    (incoming : edges + 1 = tree + 2 * reticulation + leaves) :
    (tree + reticulation + leaves) + 1 = 2 * (leaves + reticulation) := by
  omega

theorem finite_winner {I A N G R : Type*} [DecidableEq I] [DecidableEq A] [Fintype N]
    (p : Merger I A N G R) (active : Finset I) (w : I → ℝ) (score : N → ℝ)
    (observed : I → A) (g : G) (available : ∃ n C, p.feasible active observed g n C) :
    ∃ n, p.winner active w score observed g n := by
  classical
  obtain ⟨n,C,h⟩ := available
  let F := univ.filter (p.eligible active observed g)
  let cost := fun m => errorCost active w (p.record m) observed
  have hn : n ∈ F := mem_filter.mpr ⟨mem_univ _, eligible_of_feasible h⟩
  obtain ⟨a,ha,hmin⟩ := exists_min_image F cost ⟨n,hn⟩
  let D := F.filter (fun m => cost m = cost a)
  have hd : a ∈ D := mem_filter.mpr ⟨ha,rfl⟩
  obtain ⟨b,hb,hmax⟩ := exists_max_image D score ⟨a,hd⟩
  obtain ⟨hf,he⟩ := mem_filter.mp hb
  refine ⟨b, (mem_filter.mp hf).2, ?_⟩
  intro m hm
  have hmem : m ∈ F := mem_filter.mpr ⟨mem_univ _,hm⟩
  exact ⟨he.trans_le (hmin m hmem), fun hbm =>
    hmax m (mem_filter.mpr ⟨hmem,hbm.symm.trans he⟩)⟩

theorem retained_optimal {I A N G R : Type*} [DecidableEq I] [DecidableEq A]
    (p : Merger I A N G R) (active : Finset I) (w : I → ℝ) (score : N → ℝ)
    (observed : I → A) (g : G) (n : N) (nonnegative : ∀ i, 0 ≤ w i) :
    p.winner active w score observed g n ↔
      p.feasible active observed g n (kept active (p.record n) observed) ∧
      ∀ m C, p.feasible active observed g m C →
        weightOn w C ≤ weightOn w (kept active (p.record n) observed) ∧
          (weightOn w C = weightOn w (kept active (p.record n) observed) →
            score m ≤ score n) := by
  have hn := kept_add_cost active w (p.record n) observed
  constructor
  · rintro ⟨h,hopt⟩
    refine ⟨h, fun m C hm => ?_⟩
    have hsub := weights_mono nonnegative hm.2.1
    obtain ⟨hle,hscore⟩ := hopt m (eligible_of_feasible hm)
    have hcost := kept_add_cost active w (p.record m) observed
    exact ⟨by linarith, fun e => hscore (by linarith)⟩
  · rintro ⟨h,hopt⟩
    refine ⟨h, fun m hm => ?_⟩
    obtain ⟨hle,hscore⟩ := hopt m _ hm
    have hcost := kept_add_cost active w (p.record m) observed
    exact ⟨by linarith, fun e => hscore (by linarith)⟩

theorem reserve_criterion {I A N G R : Type*} [DecidableEq I] [DecidableEq A]
    (p : Merger I A N G R) (active : Finset I) (w : I → ℝ) (B : ℝ)
    (nonnegative : ∀ i, 0 ≤ w i) :
    p.reserves active w B ↔
      ∀ n observed, (∀ i, p.legal i (observed i)) →
        errorCost active w (p.record n) observed ≤ B →
          p.eligible active observed (p.guide n) n := by
  classical
  constructor
  · intro h n observed legal err
    refine ⟨rfl, Subset.rfl, fun r hr => ?_⟩
    rcases h n r hr with hs | ⟨i,hi,hf⟩
    · by_contra hn
      refine hs.not_ge (le_trans (weights_mono nonnegative ?_) err)
      intro i hi
      obtain ⟨hs',ha⟩ := mem_inter.mp hi
      exact mem_filter.mpr ⟨ha, fun he => hn ⟨i,mem_kept.mpr ⟨ha,he⟩,hs'⟩⟩
    · obtain ⟨hs,ha⟩ := mem_inter.mp hi
      exact ⟨i,mem_kept.mpr ⟨ha,(hf _ (legal i)).symm⟩,hs⟩
  · intro h n r hr
    by_cases expensive : B < weightOn w (p.support n r ∩ active)
    · exact Or.inl expensive
    right
    by_contra hn
    let S := p.support n r ∩ active
    have alter (i) : ∃ a, p.legal i a ∧ (i ∈ S → a ≠ p.record n i) := by
      by_cases hi : i ∈ S
      · by_contra bad
        refine hn ⟨i,hi,fun a ha => ?_⟩
        by_contra ne
        exact bad ⟨a,ha,fun _ => ne⟩
      · exact ⟨p.record n i,p.valid n i,fun his => (hi his).elim⟩
    let observed := fun i => if i ∈ S then (alter i).choose else p.record n i
    have legal : ∀ i, p.legal i (observed i) := by
      intro i
      unfold observed
      split
      · exact (alter i).choose_spec.1
      · exact p.valid n i
    have cost : errorCost active w (p.record n) observed ≤ B := by
      refine le_trans (weights_mono nonnegative ?_) (le_of_not_gt expensive)
      intro i hi
      by_contra hnot
      exact (mem_filter.mp hi).2 (ite_eq_right hnot).symm
    obtain ⟨i,hi,hs⟩ := (h n observed legal cost).2.2 r hr
    obtain ⟨ha,he⟩ := mem_kept.mp hi
    have his : i ∈ S := mem_inter.mpr ⟨hs,ha⟩
    exact (alter i).choose_spec.2 his ((ite_eq_left his).symm.trans he.symm)

theorem uniform_repair {I A N G R : Type*} [DecidableEq I] [DecidableEq A]
    (p : Merger I A N G R) (active : Finset I) (w : I → ℝ)
    (score : N → ℝ) (B : ℝ) (nonnegative : ∀ i, 0 ≤ w i) :
    p.uniform active w score B ↔ p.reserves active w B ∧ p.separated active w B := by
  rw [reserve_criterion p active w B nonnegative]
  constructor
  · intro h
    refine ⟨fun n observed hl he => ((h n observed hl he n).mpr rfl).1, ?_⟩
    rintro a b hab hg ⟨side,_,ha,hb⟩
    let obs := fun i => if i ∈ side then p.record b i else p.record a i
    have hl : ∀ i, p.legal i (obs i) := by
      intro i
      unfold obs
      split
      · exact p.valid _ _
      · exact p.valid _ _
    obtain ⟨ea,eb⟩ := mixed_cost nonnegative ha hb
    have hwin := (h a obs hl ea a).mpr rfl
    rw [hg] at hwin
    exact hab ((h b obs hl eb a).mp hwin)
  · rintro ⟨support,sep⟩ n obs hl he m
    have hn := support n obs hl he
    have far (k : N) (hk : p.eligible active obs (p.guide n) k) (hkn : k ≠ n) :
        B < errorCost active w (p.record k) obs := by
      refine lt_of_not_ge fun e => sep k n hkn hk.1 ?_
      exact split_of_conflict nonnegative Subset.rfl e he
    constructor
    · intro hw
      by_contra hmn
      exact (far m hw.1 hmn).not_ge ((hw.2 n hn).1.trans he)
    · rintro rfl
      refine ⟨hn,fun k hk => ?_⟩
      by_cases hkm : k = m
      · subst k
        exact ⟨le_rfl, fun _ => le_rfl⟩
      · have hlt := he.trans_lt (far k hk hkm)
        exact ⟨hlt.le, fun eq => (hlt.ne eq).elim⟩

end SubnetworkRepairProof
