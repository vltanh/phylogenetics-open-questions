module

public import VoteWeights.Cuts

public noncomputable section

namespace VoteWeights

open Finset
open scoped Classical

/-- At a split the eligible cuts form a nonempty finite set. Each recursive
call has a strictly smaller vertex set. -/
theorem wcc_exists {X : Type*} [DecidableEq X] (G : Finset (X × X)) (k : ℕ → ℝ)
    (S : Finset X) : ∃ P, WCC G k S P := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases stop : ∀ A, eligibleSide S A → k S.card < (cutWeight G S A : ℝ)
    · exact ⟨{S}, WCC.stop S stop⟩
    push Not at stop
    obtain ⟨B, hb, cheap⟩ := stop
    let F := S.powerset.filter (eligibleSide S)
    have mem (A : Finset X) (ha : eligibleSide S A) : A ∈ F :=
      mem_filter.mpr ⟨mem_powerset.mpr ha.2.1, ha⟩
    obtain ⟨A, ha, hmin⟩ := exists_min_image F (cutWeight G S) ⟨B, mem B hb⟩
    have side := (mem_filter.mp ha).2
    obtain ⟨L, hl⟩ := ih A side.2
    obtain ⟨R, hr⟩ := ih (S \ A) (sdiff_ssubset side.2.1 side.1)
    have h : (cutWeight G S A : ℝ) ≤ cutWeight G S B := by exact_mod_cast hmin B (mem B hb)
    exact ⟨L ∪ R, WCC.split S A L R side (h.trans cheap) (fun T ht => hmin T (mem T ht)) hl hr⟩

theorem WCC.output_of_stop {X : Type*} [DecidableEq X] {G : Finset (X × X)}
    {k : ℕ → ℝ} {S : Finset X} {P : Finset (Finset X)}
    (h : WCC G k S P) (stop : ∀ A, eligibleSide S A → k S.card < (cutWeight G S A : ℝ)) :
    P = {S} := by
  cases h with
  | stop => rfl
  | split _ A _ _ side cheap => exact ((stop A side).not_ge cheap).elim

theorem WCC.output_of_split {X : Type*} [DecidableEq X] {G : Finset (X × X)}
    {k : ℕ → ℝ} {S A : Finset X} {P : Finset (Finset X)}
    (h : WCC G k S P) (ha : eligibleSide S A) (hc : (cutWeight G S A : ℝ) ≤ k S.card) :
    ∃ B L R, eligibleSide S B ∧ (cutWeight G S B : ℝ) ≤ k S.card ∧
      WCC G k B L ∧ WCC G k (S \ B) R ∧ P = L ∪ R := by
  cases h with
  | stop _ stop => exact ((stop A ha).not_ge hc).elim
  | split _ B L R side cheap _ hl hr => exact ⟨B, L, R, side, cheap, hl, hr, rfl⟩

/-- When the interblock cut qualifies and both blocks clear the thresholds
at both levels, every run produces the planted blocks regardless of ties. -/
theorem wcc_unique_of_cuts {m : ℕ} {G : Finset (Link m)} {k : ℕ → ℝ} (hm : 0 < m)
    (cross : (cutWeight G univ (block m 0) : ℝ) ≤ k (2*m))
    (inner : ∀ (i : Fin 2) (A : Finset (Vert m)), A.Nonempty → A ⊆ block m i →
      A.card ≤ m / 2 → max (k (2*m)) (k m) < (cutWeight G (block m i) A : ℝ))
    {P : Finset (Finset (Vert m))} (h : WCC G k univ P) :
    P = univ.image (block m) := by
  have hall : ∀ i A, eligibleSide (block m i) A →
      max (k (2*m)) (k m) < (cutWeight G (block m i) A : ℝ) := by
    intro i
    apply all_cuts_of_small
    rw [card_block]
    exact inner i
  have stop (i : Fin 2) {L} (hL : WCC G k (block m i) L) : L = {block m i} := by
    apply hL.output_of_stop
    rw [card_block]
    exact fun A ha => (max_lt_iff.mp (hall i A ha)).2
  have hc : (univ : Finset (Vert m)).card = 2*m := by simp [Vert]
  have hs : eligibleSide univ (block m 0) := by
    refine ⟨card_pos.mp (by rwa [card_block]), subset_univ _, ?_⟩
    intro h'
    have hh := card_le_card h'
    rw [card_block, hc] at hh
    omega
  obtain ⟨A,L,R,side,cheap,hl,hr,rfl⟩ := h.output_of_split hs (by rwa [hc])
  rw [hc] at cheap
  have sep : A = block m 0 ∨ A = block m 1 := by
    apply side_is_block_of_no_split side
    rintro ⟨i, hi⟩
    have hle : (cutWeight G (block m i) (A ∩ block m i) : ℝ) ≤ cutWeight G univ A := by
      exact_mod_cast cutWeight_restrict G (subset_univ (block m i)) A
    exact ((max_lt_iff.mp (hall i _ hi)).1.not_ge (hle.trans cheap))
  have him : univ.image (block m) = {block m 0} ∪ {block m 1} := by
    ext B
    simp [Fin.exists_fin_two, eq_comm]
  rcases sep with rfl | rfl
  · rw [sdiff_block_zero] at hr
    rw [stop 0 hl, stop 1 hr, him]
  · rw [← sdiff_block_zero, Finset.sdiff_sdiff_eq_self (subset_univ _)] at hr
    rw [stop 1 hl, stop 0 hr, him, union_comm]

end VoteWeights
