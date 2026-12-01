import BreakpointCenter.Defs

namespace BreakpointCenter

theorem distance_identity {α : Type*} [DecidableEq α] (A I C : Finset α)
    (h : A.card = I.card) :
    distance I C + ((A \ C) ∩ (A \ I)).card + ((I \ A) ∩ (C \ A)).card =
      distance A I + distance A C := by
  have hp (U V : Finset α) : (U \ V).card + (U ∩ V).card = U.card := by
    have hd : Disjoint (U \ V) (U ∩ V) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mp hy).2
    rw [← Finset.card_union_of_disjoint hd]
    congr 1
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have h1 : (I \ C) ∩ A = (A \ C) \ (A \ I) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have h2 : (I \ C) \ A = (I \ A) \ (C \ A) := by
    ext x
    simp only [Finset.mem_sdiff]
    tauto
  have e0 := hp (I \ C) A
  rw [h1, h2] at e0
  have e1 := hp (A \ C) (A \ I)
  have e2 := hp (I \ A) (C \ A)
  have e3 := hp A I
  have e4 := hp I A
  rw [Finset.inter_comm I A] at e4
  unfold distance
  omega

theorem missing_edit {α : Type*} [DecidableEq α] (S W H : Finset α) (b : ℕ)
    (hS : (S ∩ H).card < b) (hW : b ≤ (W ∩ H).card) :
    ∃ x ∈ H, x ∈ W ∧ x ∉ S := by
  by_contra hn
  have sub : W ∩ H ⊆ S ∩ H := by
    intro x hx
    obtain ⟨hw, hh⟩ := Finset.mem_inter.mp hx
    refine Finset.mem_inter.mpr ⟨?_, hh⟩
    by_contra hs
    exact hn ⟨x, hh, hw, hs⟩
  have hc := Finset.card_le_card sub
  omega

theorem terminal_bound (b t u k d s w : ℕ)
    (hid : d + w = b + u) (hu : u ≤ t)
    (hs : b + t ≤ k + s) (hsub : s ≤ w) : d ≤ k := by omega

theorem search_sound {α : Type*} [DecidableEq α] (cs : List (Constraint α))
    (valid : Finset α → Prop) (fuel : ℕ) (S : Finset α)
    (h : Search cs valid fuel S) :
    ∃ W, S ⊆ W ∧ valid W ∧ Good cs W := by
  have mono {U V : Finset α} (hUV : U ⊆ V) (hU : Good cs U) : Good cs V := by
    intro c hc
    apply le_trans (hU c hc)
    apply Finset.card_le_card
    intro x hx
    exact Finset.mem_inter.mpr ⟨hUV (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2⟩
  induction fuel generalizing S with
  | zero =>
    change Good cs S ∧ Ext valid S at h
    obtain ⟨hg, W, hw, hv⟩ := h
    exact ⟨W, hw, hv, mono hw hg⟩
  | succ f ih =>
    change (Good cs S ∧ Ext valid S) ∨
      ∃ c ∈ cs, (S ∩ c.support).card < c.threshold ∧
        ∃ x ∈ c.support, x ∉ S ∧ Search cs valid f (insert x S) at h
    rcases h with ⟨hg, W, hw, hv⟩ | ⟨c, hc, hb, x, hx, hn, hnext⟩
    · exact ⟨W, hw, hv, mono hw hg⟩
    · obtain ⟨W, hw, hv, hg⟩ := ih (insert x S) hnext
      exact ⟨W, fun _ hy => hw (Finset.mem_insert_of_mem hy), hv, hg⟩

theorem search_complete {α : Type*} [DecidableEq α] (cs : List (Constraint α))
    (valid : Finset α → Prop) (fuel : ℕ) (S W : Finset α)
    (hsub : S ⊆ W) (hv : valid W) (hg : Good cs W)
    (hb : W.card ≤ S.card + fuel) : Search cs valid fuel S := by
  classical
  induction fuel generalizing S with
  | zero =>
    have he : S = W := Finset.eq_of_subset_of_card_le hsub (by omega)
    subst S
    exact ⟨hg, W, Finset.Subset.refl W, hv⟩
  | succ f ih =>
    change (Good cs S ∧ Ext valid S) ∨
      ∃ c ∈ cs, (S ∩ c.support).card < c.threshold ∧
        ∃ x ∈ c.support, x ∉ S ∧ Search cs valid f (insert x S)
    by_cases hs : Good cs S
    · exact Or.inl ⟨hs, W, hsub, hv⟩
    · have hbad : ∃ c ∈ cs, (S ∩ c.support).card < c.threshold := by
        unfold Good at hs
        push_neg at hs
        exact hs
      obtain ⟨c, hc, hlt⟩ := hbad
      obtain ⟨x, hx, hxW, hxS⟩ := missing_edit S W c.support c.threshold hlt (hg c hc)
      have hins : insert x S ⊆ W := by
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact hxW
        · exact hsub hy
      have hcard : (insert x S).card = S.card + 1 := Finset.card_insert_of_notMem hxS
      exact Or.inr ⟨c, hc, hlt, x, hx, hxS, ih (insert x S) hins (by omega)⟩

theorem canonical_layout {g : Type*} (count len : g → ℕ) (t : ℕ)
    (h : Layout count len) (bound : ∀ i, count i ≤ t) :
    ShortLayout count len t := by
  obtain ⟨f, hf⟩ := h
  have hle : ∀ i, count i ≤ len i := by
    intro i
    simpa using Fintype.card_le_of_injective (f i) (hf i).injective
  refine ⟨fun i j => ⟨j.val, lt_of_lt_of_le j.isLt (hle i)⟩, ?_, ?_⟩
  · intro i a b hab
    exact hab
  · intro i j
    exact lt_of_lt_of_le j.isLt (bound i)

theorem completion_iff {g Q : Type*} (len : g → ℕ) (validSig : (g → ℕ) → Q → Prop)
    (t : ℕ) : Completion len validSig t ↔ ShortCompletion len validSig t := by
  constructor
  · rintro ⟨c, q, hb, hq, hl⟩
    exact ⟨c, q, hb, hq, canonical_layout c len t hl hb⟩
  · rintro ⟨c, q, hb, hq, f, hf, ht⟩
    exact ⟨c, q, hb, hq, f, hf⟩

end BreakpointCenter
