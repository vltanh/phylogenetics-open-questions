module

public import BlobAmplification.Scanner
public import BlobAmplification.TraceDefs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace BlobAmplification

variable {α : Type*} [DecidableEq α]

open Finset

variable {U q : Finset α} {T : Table α} {seeds blocks : Finset (Finset α)}
    {l : List (Finset α)} {r : Scan α}

/-- `thm:trace` Each report is charged to a new quartet with bounded multiplicity. -/
theorem report_bound (T : Table α) (blocks : Finset (Finset α)) (r : Scan α)
    (hq : q.card = 4) : reportCost T blocks r.known q + 12 * r.known.card ≤
      12 * (advance T blocks r q).known.card := by
  let A := fresh T r.known blocks q
  have h : Disjoint r.known A := disjoint_left.mpr (fun _ hp h' => fresh_unseen h' hp)
  have hle : reportCost T blocks r.known q ≤ 12 * A.card := by
    calc
      _ ≤ ∑ _ ∈ q, 3 * A.card := by
        apply sum_le_sum
        intro x hx
        have he : 3 * A.card = ∑ _ ∈ q.erase x, A.card := by
          simp [card_erase_of_mem hx,hq]
        rw [he]
        apply sum_le_sum
        intro z hz
        apply card_le_card
        intro p hp
        obtain ⟨C,hC,hy⟩ := mem_biUnion.mp hp
        exact mem_biUnion.mpr ⟨C,hC,mem_biUnion.mpr ⟨x,hx,mem_biUnion.mpr ⟨z,hz,hy⟩⟩⟩
      _ = _ := by simp [hq]; omega
  change _ ≤ 12 * (r.known ∪ A).card
  rw [card_union_of_disjoint h]
  omega

theorem trace_finish (hs : seeds ⊆ quartets U) (hb : blocks.biUnion id = activeTaxa seeds)
    (h : Invariant U T seeds blocks r) (hl : Legal T blocks r l) :
    let s := finish T blocks r l
    Invariant U T seeds blocks s ∧ s.done = s.known ∧
      traceCost T blocks r l + 12 * r.known.card ≤ 12 * s.known.card := by
  induction l generalizing r with
  | nil => exact ⟨h,hl,by simp [finish,traceCost]⟩
  | cons q l ih =>
    rw [Legal] at hl
    obtain ⟨h₁,h₂,h₃⟩ := ih (h.advance hs hb hl.1) hl.2
    have hq := h.sound (mem_sdiff.mp hl.1).1
    have hc := (mem_powersetCard.mp (mem_closure_iff.mp hq).1).2
    have h₄ := report_bound T blocks r hc
    refine ⟨h₁,h₂,?_⟩
    simp only [traceCost,finish,List.foldl_cons] at h₃ ⊢
    omega

/-- `thm:trace` Every legal completed trace gives the closure with exact probe count and bounded reports. -/
theorem trace_spec (hs : seeds ⊆ quartets U) (hb : blocks.biUnion id = activeTaxa seeds)
    (hl : Legal T blocks (start seeds) l) :
    let s := finish T blocks (start seeds) l
    s.known = closure U T seeds ∧ s.done = s.known ∧
    s.probes = 4 * blocks.card * s.known.card ∧
    traceCost T blocks (start seeds) l ≤ 12 * (s.known.card - seeds.card) := by
  obtain ⟨h,hd,he⟩ := trace_finish hs hb (initial_state T blocks hs) hl
  have hc := h.complete
  unfold Checked at hc
  rw [hd] at hc
  have hfull := Subset.antisymm h.sound (closure_least h.initial hc)
  refine ⟨hfull,hd,by rw [← hd]; exact h.count,?_⟩
  change _ + 12 * seeds.card ≤ _ at he
  omega

end BlobAmplification
