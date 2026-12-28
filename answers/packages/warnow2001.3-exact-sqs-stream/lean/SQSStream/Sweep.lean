import SQSStream.Defs

namespace SQSStream

private theorem failure_le_of_conflict {Q : Type*} [Fintype Q] {p : ℕ}
    (level : Q → ℕ) (agree : Fin p → Q → Bool) (i : Fin p) (q : Q)
    (h : agree i q = false) : firstFailure level agree i ≤ (level q : WithTop ℕ) := by
  classical
  unfold firstFailure
  exact Finset.inf_le (f := fun q : Q => (level q : WithTop ℕ)) (by simp [h])

theorem before_batch {Q : Type*} [Fintype Q] {p : ℕ} (level : Q → ℕ)
    (agree : Fin p → Q → Bool) (i : Fin p) (w : ℕ) :
    (∀ q : Q, level q < w → agree i q = true) ↔
      (w : WithTop ℕ) ≤ firstFailure level agree i := by
  classical
  rw [firstFailure, Finset.le_inf_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h q hq
    by_contra hle
    simpa [hq] using h q (lt_of_not_ge (fun hh => hle (WithTop.coe_le_coe.mpr hh)))
  · intro h q hq
    cases ha : agree i q with
    | true => rfl
    | false => exact absurd (h q ha) (not_le_of_gt (WithTop.coe_lt_coe.mpr hq))

theorem after_batch {Q : Type*} [Fintype Q] {p : ℕ} (level : Q → ℕ)
    (agree : Fin p → Q → Bool) (i : Fin p) (w : ℕ) :
    (∀ q : Q, level q ≤ w → agree i q = true) ↔
      (w : WithTop ℕ) < firstFailure level agree i := by
  classical
  unfold firstFailure
  rw [Finset.lt_inf_iff (a := (w : WithTop ℕ)) (show (w : WithTop ℕ) < ⊤ from WithTop.coe_lt_top w)]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h q hq
    by_contra hlt
    simpa [hq] using h q (le_of_not_gt (fun hh => hlt (WithTop.coe_lt_coe.mpr hh)))
  · intro h q hq
    cases ha : agree i q with
    | true => rfl
    | false => exact absurd hq (not_le_of_gt (WithTop.coe_lt_coe.mp (h q ha)))

private theorem survivors_mem {Q : Type*} {p : ℕ} (agree : Fin p → Q → Bool)
    (active : List (Fin p)) (qs : List Q) (i : Fin p) :
    i ∈ survivors agree active qs ↔ i ∈ active ∧ ∀ q ∈ qs, agree i q = true := by
  simp [survivors, List.all_eq_true]

private theorem first_failure_top {Q : Type*} [Fintype Q] {p : ℕ}
    (level : Q → ℕ) (agree : Fin p → Q → Bool) (i : Fin p)
    (h : ∀ q : Q, agree i q ≠ false) : firstFailure level agree i = ⊤ := by
  classical
  unfold firstFailure
  have hempty : (Finset.univ.filter fun q => agree i q = false) = ∅ := by
    ext q
    simp [h q]
  rw [hempty, Finset.inf_empty]

/-- Each active candidate's remaining conflicts lie in the suffix of the ordered batch list. -/
private theorem sweep_suffix {Q : Type*} [Fintype Q] {p : ℕ} (level : Q → ℕ)
    (agree : Fin p → Q → Bool) (batches : List (Batch Q)) (active : List (Fin p))
    (ordered : batches.Pairwise (fun a b => a.1 < b.1))
    (labels : ∀ b ∈ batches, ∀ q ∈ b.2, level q = b.1)
    (sorted : active.Pairwise (· ≤ ·)) (hne : active ≠ [])
    (covers : ∀ i ∈ active, ∀ q, agree i q = false → ∃ b ∈ batches, q ∈ b.2) :
    ∃ i ∈ active, sweep agree batches active = some i ∧
      ∀ j ∈ active, firstFailure level agree j ≤ firstFailure level agree i ∧
        (firstFailure level agree j = firstFailure level agree i → i ≤ j) := by
  induction batches generalizing active with
  | nil =>
    obtain ⟨i,rest,rfl⟩ := List.exists_cons_of_ne_nil hne
    have top (j) (hj : j ∈ i :: rest) : firstFailure level agree j = ⊤ := by
      apply first_failure_top
      intro q hq
      obtain ⟨b,hb,_⟩ := covers j hj q hq
      simp at hb
    refine ⟨i, by simp, rfl, ?_⟩
    intro j hj
    rw [top j hj, top i (by simp)]
    refine ⟨le_rfl, fun _ => ?_⟩
    rcases List.mem_cons.mp hj with rfl | hj
    · exact le_rfl
    · exact (List.pairwise_cons.mp sorted).1 j hj
  | cons b bs ih =>
    obtain ⟨i,tail,rfl⟩ := List.exists_cons_of_ne_nil hne
    cases tail with
    | nil =>
      refine ⟨i,by simp,rfl,?_⟩
      intro j hj
      obtain rfl := List.mem_singleton.mp hj
      exact ⟨le_rfl, fun _ => le_rfl⟩
    | cons k rest =>
      let cur := i :: k :: rest
      let next := survivors agree cur b.2
      have hsorted := List.pairwise_cons.mp ordered
      have ht (q : Q) (hb : q ∈ b.2) : level q = b.1 := labels b (by simp) q hb
      have ht' (c : Batch Q) (hc : c ∈ bs) (q : Q) (hq : q ∈ c.2) : b.1 < level q := by
        rw [labels c (by simp [hc]) q hq]
        exact hsorted.1 c hc
      have lower (j) (hj : j ∈ cur) : (b.1 : WithTop ℕ) ≤ firstFailure level agree j := by
        apply (before_batch level agree j b.1).mp
        intro q hq
        cases h : agree j q with
        | true => rfl
        | false =>
          obtain ⟨c,hc,hqc⟩ := covers j hj q h
          rcases List.mem_cons.mp hc with rfl | hc
          · rw [ht _ hqc] at hq
            omega
          · exact False.elim ((not_lt_of_ge (ht' c hc q hqc).le) hq)
      have dropped (j) (hj : j ∈ cur) (hnj : j ∉ next) :
          firstFailure level agree j = (b.1 : WithTop ℕ) := by
        apply le_antisymm _ (lower j hj)
        have hf : ∃ q ∈ b.2, agree j q = false := by
          by_contra h
          apply hnj
          apply (survivors_mem agree cur b.2 j).mpr
          refine ⟨hj, fun q hq => ?_⟩
          cases hval : agree j q with
          | true => rfl
          | false => exact False.elim (h ⟨q,hq,hval⟩)
        obtain ⟨q,hq,hfail⟩ := hf
        rw [← ht q hq]
        exact failure_le_of_conflict level agree j q hfail
      have kept (j) (hj : j ∈ next) : (b.1 : WithTop ℕ) < firstFailure level agree j := by
        apply (after_batch level agree j b.1).mp
        intro q hq
        have ⟨hactive,hgood⟩ := (survivors_mem agree cur b.2 j).mp hj
        cases h : agree j q with
        | true => rfl
        | false =>
          obtain ⟨c,hc,hqc⟩ := covers j hactive q h
          rcases List.mem_cons.mp hc with rfl | hc
          · simpa [h] using hgood q hqc
          · exact False.elim ((not_lt_of_ge hq) (ht' c hc q hqc))
      by_cases hn : next = []
      · refine ⟨i,by simp,?_,?_⟩
        · rw [sweep]
          rw [show survivors agree (i :: k :: rest) b.2 = next from rfl, hn]
        · intro j hj
          have hi : i ∈ cur := by simp [cur]
          rw [dropped j hj (by simp [hn]), dropped i hi (by simp [hn])]
          refine ⟨le_rfl, fun _ => ?_⟩
          rcases List.mem_cons.mp hj with rfl | hj
          · exact le_rfl
          · exact (List.pairwise_cons.mp sorted).1 j hj
      · have hnext_sorted : next.Pairwise (· ≤ ·) := sorted.filter _
        have hnext_covers (j) (hj : j ∈ next) (q : Q) (hq : agree j q = false) :
            ∃ c ∈ bs, q ∈ c.2 := by
          obtain ⟨ha,hgood⟩ := (survivors_mem agree cur b.2 j).mp hj
          obtain ⟨c,hc,hqc⟩ := covers j ha q hq
          rcases List.mem_cons.mp hc with rfl | hc
          · simpa [hq] using hgood q hqc
          · exact ⟨c,hc,hqc⟩
        obtain ⟨winner,hwin,hresult,hbest⟩ := ih next hsorted.2
          (fun c hc => labels c (by simp [hc])) hnext_sorted hn hnext_covers
        refine ⟨winner,((survivors_mem agree cur b.2 winner).mp hwin).1, ?_, ?_⟩
        · rw [sweep]
          obtain ⟨v, vs, hcur⟩ := List.exists_cons_of_ne_nil hn
          rw [show survivors agree (i :: k :: rest) b.2 = next from rfl, hcur]
          simpa only [hcur] using hresult
        · intro j hj
          by_cases hj' : j ∈ next
          · exact hbest j hj'
          · rw [dropped j hj hj']
            exact ⟨(kept winner hwin).le, fun he => False.elim ((ne_of_lt (kept winner hwin)) he)⟩

theorem sweep_winner {Q : Type*} [Fintype Q] {p : ℕ} (hp : 0 < p)
    (level : Q → ℕ) (agree : Fin p → Q → Bool)
    (batches : List (Batch Q)) (hb : OrderedComplete level batches) :
    ∃ i : Fin p, sweep agree batches (List.finRange p) = some i ∧
      IsWinner level agree i := by
  have hs : (List.finRange p).Pairwise (· ≤ ·) := (List.sortedLT_finRange p).pairwise.imp (fun h => h.le)
  have hne : List.finRange p ≠ [] := by
    intro h
    have hl := congrArg List.length h
    simp at hl
    omega
  obtain ⟨i,_,hi,hwin⟩ := sweep_suffix level agree batches (List.finRange p) hb.1 hb.2.1 hs hne
    (fun _ _ q _ => hb.2.2.1 q)
  exact ⟨i, hi, fun j => hwin j (by simp)⟩

end SQSStream
