module

public import AnchoredCycle.GirthDefs
public import Mathlib.Tactic.Push

@[expose] public section

namespace AnchoredCycle.Sparse

open Finset
variable {α : Type*} {d : ℕ} {s : Color → α → α}

theorem distinct_colors (hs : Safe (2 * d) s) (hd : 1 ≤ d) (a : α) :
    Function.Injective (fun i => s i a) := by
  intro i j e
  by_contra hij
  have h : Clean [i,j] := ⟨by simpa using Ne.symm hij, by simp [Clean]⟩
  apply hs.2 a [i,j] (by simp) h (by simp; omega)
  rw [walk, walk, walk, show s i a = s j a from e, hs.1 j a]

variable [DecidableEq α] {F : Finset α}

@[simp] theorem mem_block {a x : α} : x ∈ block s a ↔ ∃ i, s i a = x := by
  simp [block]

@[simp] theorem mem_taxa {x : α} : x ∈ taxa s F ↔ ∃ a ∈ F, x ∈ block s a :=
  mem_biUnion

theorem step_out (hs : Safe (2 * d) s)
    (hf : ∀ a ∈ F, ¬ Escape s F a) (a : α) (ha : a ∈ F) (i : Color) :
    ∃ b ∈ F, ∃ j k, j ≠ i ∧ k ≠ j ∧ s k (s j a) = b := by
  specialize hf a ha
  unfold Escape at hf
  push Not at hf
  obtain ⟨j,hj,h⟩ := hf i
  obtain ⟨b,hb,hm⟩ := mem_taxa.mp h
  obtain ⟨k,hk⟩ := mem_block.mp hm
  refine ⟨b, (mem_erase.mp hb).2, j, k, hj, ?_, ?_⟩
  · rintro rfl
    exact (mem_erase.mp hb).1 ((hs.1 _).injective hk)
  · rw [← hk, hs.1 k b]

theorem growth (hs : Safe (2 * d) s) (hf : ∀ a ∈ F, ¬ Escape s F a)
    (m : ℕ) (hm : m ≤ d) (a : α) (ha : a ∈ F) (i : Color) :
    ∃ B ⊆ F, m + 1 ≤ B.card ∧
      ∀ b ∈ B, ∃ w, Clean w ∧ w.head? ≠ some i ∧ w.length ≤ 2 * m ∧ walk s a w = b := by
  induction m generalizing a i with
  | zero =>
    refine ⟨{a}, singleton_subset_iff.mpr ha, by simp, ?_⟩
    intro b hb
    rw [mem_singleton] at hb
    exact ⟨[], by simp [Clean], by simp, by simp, hb.symm⟩
  | succ m ih =>
    obtain ⟨b,hb,j,k,hj,hk,h⟩ := step_out hs hf a ha i
    obtain ⟨B,hB,hn,hr⟩ := ih (by omega) b hb k
    have aux (c : α) (hc : c ∈ B) :
        ∃ w : List Color, w ≠ [] ∧ Clean w ∧ w.head? ≠ some i ∧
          w.length ≤ 2 * (m+1) ∧ walk s a w = c := by
      obtain ⟨w,hw,hf',hl,he⟩ := hr c hc
      refine ⟨j :: k :: w, by simp, ⟨by simpa using hk, hf', hw⟩, by simpa using hj,
        by simp only [List.length_cons]; omega, ?_⟩
      rw [walk, walk, h, he]
    have hnot : a ∉ B := by
      intro hA
      obtain ⟨w,hne,hc,_,hw,he⟩ := aux a hA
      exact hs.2 a w hne hc (by omega) he
    refine ⟨insert a B, insert_subset_iff.mpr ⟨ha,hB⟩, by rw [card_insert_of_notMem hnot]; omega, ?_⟩
    intro c hc
    rcases mem_insert.mp hc with rfl | h
    · exact ⟨[], by simp [Clean], by simp, by simp, rfl⟩
    · obtain ⟨w,_,hh⟩ := aux c h
      exact ⟨w,hh⟩

/-- `lem:escape` A small family has a row sharing at most one label. -/
theorem escape_exists (hs : Safe (2 * d) s) (hn : F.Nonempty) (hc : F.card ≤ d) :
    ∃ a ∈ F, Escape s F a := by
  by_contra! h
  obtain ⟨a,ha⟩ := hn
  obtain ⟨B,hB,hh,_⟩ := growth hs h F.card hc a ha 0
  have := card_le_card hB
  omega

end AnchoredCycle.Sparse
