module

public import BlobAmplification.Masks
public import BlobAmplification.Cost

@[expose] public section

namespace BlobAmplification

variable {α : Type*} [DecidableEq α]

open Finset

variable {U q : Finset α} {T : Table α} {seeds blocks : Finset (Finset α)}
    {order : List (Finset α)} {r : Scan α}

theorem checked_step (h : Checked U T r) (hv : r.done ⊆ r.known)
    (hb : r.known ⊆ quartets (blocks.biUnion id)) (hq : q ∈ r.known) :
    Checked U T (advance T blocks r q) := by
  let r' := advance T blocks r q
  have hvalid : r'.done ⊆ r.known := insert_subset hq hv
  have hext : r.known ⊆ r'.known := subset_union_left
  intro F hu hf a ha b hbf hab hA hB hw
  obtain ⟨c,hc,hca,hcb,hw⟩ := hw
  have hw' := hw.imp_left (fun hh => hvalid hh)
  have ha' := hvalid hA
  have hb' := hvalid hB
  rcases mem_insert.mp hA with e | hA
  · rw [← e]
    apply advance_complete hb hf ha hbf hab.symm ha' hb'
    exact ⟨c,hc,hcb,hca,by rwa [pair_comm]⟩
  rcases mem_insert.mp hB with e | hB
  · rw [← e]
    exact advance_complete hb hf hbf ha hab hb' ha' ⟨c,hc,hca,hcb,hw'⟩
  by_cases e : F.erase c = q
  · rw [← e]
    exact advance_complete hb hf hc ha hca.symm (e.symm ▸ hq) ha'
      ⟨b,hbf,hab.symm,hcb.symm,Or.inl hb'⟩
  have hw₀ := hw.imp_left (fun hh => (mem_insert.mp hh).resolve_left e)
  exact (h F hu hf a ha b hbf hab hA hB ⟨c,hc,hca,hcb,hw₀⟩).trans hext

theorem initial_state (T : Table α) (blocks : Finset (Finset α))
    (hs : seeds ⊆ quartets U) :
    Invariant U T seeds blocks (start seeds) := by
  refine ⟨empty_subset _,Subset.refl _,seeds_subset_closure hs,?_,?_⟩
  · intro F hu hf a ha b hb hn hA
    exact (notMem_empty _ hA).elim
  · simp [start]

theorem Invariant.advance (h : Invariant U T seeds blocks r)
    (hs : seeds ⊆ quartets U) (hb : blocks.biUnion id = activeTaxa seeds)
    (hq : q ∈ r.known \ r.done) :
    Invariant U T seeds blocks (BlobAmplification.advance T blocks r q) := by
  obtain ⟨hk,hn⟩ := mem_sdiff.mp hq
  have hQ := (mem_closure_iff.mp (h.sound hk)).1
  have hsub : blocks.biUnion id ⊆ U := by
    rw [hb]
    intro y hy
    obtain ⟨p,hp,hy⟩ := mem_biUnion.mp hy
    exact (mem_powersetCard.mp (hs hp)).1 hy
  have hsound := fresh_sound (closure_closed U T seeds) h.sound hsub hQ hk
  have hb' : r.known ⊆ quartets (blocks.biUnion id) := by
    rw [hb]
    exact h.sound.trans (support_locality U T seeds hs)
  refine ⟨(insert_subset hk h.valid).trans subset_union_left,
    h.initial.trans subset_union_left,union_subset h.sound hsound,
    checked_step h.complete h.valid hb' hk,?_⟩
  simp only [BlobAmplification.advance,h.count, (mem_powersetCard.mp hQ).2, card_insert_of_notMem hn]
  rw [Nat.mul_add,Nat.mul_one]
theorem sweep_done (hs : seeds ⊆ quartets U) (hb : blocks.biUnion id = activeTaxa seeds)
    (ho : ∀ q ∈ quartets (activeTaxa seeds), q ∈ order)
    (h : Invariant U T seeds blocks r)
    (k : ℕ) (hk : (activeTaxa seeds).card.choose 4 ≤ r.done.card + k) :
    let s := sweep T blocks order r k
    Invariant U T seeds blocks s ∧ s.done = s.known := by
  induction k generalizing r with
  | zero =>
    refine ⟨h,eq_of_subset_of_card_le h.valid ?_⟩
    apply (card_le_card (h.sound.trans (support_locality _ _ _ hs))).trans
    rwa [quartets,card_powersetCard]
  | succ k ih =>
    simp only [sweep]
    cases hp : pending order r with
    | none =>
      refine ⟨h,Subset.antisymm h.valid ?_⟩
      intro q hq
      by_contra hn
      have hl := ho q (support_locality _ _ _ hs (h.sound hq))
      exact List.find?_eq_none.mp hp q hl (decide_eq_true (mem_sdiff.mpr ⟨hq,hn⟩))
    | some q =>
      unfold pending at hp
      have hq := List.find?_some hp
      simp only [decide_eq_true_eq] at hq
      apply ih (h.advance hs hb hq)
      simp only [advance, card_insert_of_notMem (mem_sdiff.mp hq).2]
      omega

/-- `thm:solve` The finite scheduler completes a scan of each output quartet. -/
theorem solve_spec (T : Table α) (hs : seeds ⊆ quartets U)
    (hb : blocks.biUnion id = activeTaxa seeds)
    (ho : ∀ q ∈ quartets (activeTaxa seeds), q ∈ order) :
    let r := solve T blocks order seeds
    r.known = closure U T seeds ∧ r.done = r.known ∧
      r.probes = 4 * blocks.card * (closure U T seeds).card := by
  let r := solve T blocks order seeds
  obtain ⟨h,hd⟩ : Invariant U T seeds blocks r ∧ r.done = r.known :=
    sweep_done hs hb ho (initial_state T blocks hs) _ (by simp [start])
  have hc : Closed U T r.known := by
    have h' := h.complete
    unfold Checked at h'
    rw [hd] at h'
    exact h'
  have he := Subset.antisymm h.sound (closure_least h.initial hc)
  exact ⟨he,hd, by rw [← he,← hd]; exact h.count⟩

/-- `thm:solve` The sharp output ceiling bounds block probes. -/
theorem solve_bounds (T : Table α) (hs : seeds ⊆ quartets U)
    (hb : blocks.biUnion id = activeTaxa seeds)
    (ho : ∀ q ∈ quartets (activeTaxa seeds), q ∈ order) :
    (solve T blocks order seeds).probes ≤ 4 * blocks.card *
      min (U.card.choose 4) ((seeds.card + 3).choose 4) := by
  rw [(solve_spec T hs hb ho).2.2]
  exact Nat.mul_le_mul_left _ (le_min (closure_card_universe_bound _ _ _)
    (closure_card_bound _ _ _ hs))

/-- `thm:solve` The executable scan with singleton blocks satisfies the sparse bound. -/
theorem singleton_bound (T : Table α) (hs : seeds ⊆ quartets U)
    (ho : ∀ q ∈ quartets (activeTaxa seeds), q ∈ order) :
    (solve T ((activeTaxa seeds).image fun y => {y}) order seeds).probes ≤
      16 * seeds.card * (seeds.card + 3).choose 4 := by
  let C := (activeTaxa seeds).image fun y => ({y} : Finset α)
  have hc : C.biUnion id = activeTaxa seeds := by ext; simp [C]
  rw [(solve_spec T hs hc ho).2.2]
  have h := sparse_scan_bound U T seeds (closure U T seeds) hs (Subset.refl _)
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 card_image_le)).trans h

end BlobAmplification
