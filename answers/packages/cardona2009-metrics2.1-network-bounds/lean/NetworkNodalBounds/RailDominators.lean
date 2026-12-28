module

public import NetworkNodalBounds.RailTravel

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace NetworkNodalBoundsChallenge

open Network
namespace Family
variable {n : ℕ} (p : Fin n ≃ Fin n) {x y z : FamilyVertex n} {i j : Fin n}


abbrev Dom (p : Fin n ≃ Fin n) (u v : FamilyVertex n) := (familyNetwork p).dominates u v

theorem root_dom (h : Dom p x (root n)) : x = root n := by
  have h' : x ∈ [root n] := h _ (simple_path _)
  simpa only [List.mem_singleton] using h'

theorem ordinary_dom (hne : y ≠ root n) (pa : ∀ a, R a y ↔ a = z) :
    Dom p x y ↔ x = y ∨ Dom p x z := by
  constructor
  · intro h
    by_cases e : x = y
    · exact Or.inl e
    exact Or.inr (dominates_back h ((pa z).mpr rfl) e)
  rintro (rfl|h)
  · exact dominates_self _
  refine dominates_step hne (fun a ha => ?_)
  rw [(pa a).mp ha]
  exact h

theorem dom_A (k : St n) :
    Dom p x (A k) ↔ x = root n ∨ ∃ l : St n, x = A l ∧ l.val ≤ k.val := by
  induction k using (measure (fun k : St n => k.val)).wf.induction with
  | h k ih =>
    rw [ordinary_dom p (show A k ≠ root n by simp [A,root]) (in_A k)]
    unfold predA
    split
    next hk =>
      have ep : (prev k hk).val = k.val-1 := rfl
      rw [ih _ (show (prev k hk).val < k.val by omega)]
      constructor
      · rintro (rfl|(h|⟨l,rfl,hl⟩))
        · exact Or.inr ⟨_,rfl,le_rfl⟩
        · exact Or.inl h
        exact Or.inr ⟨_,rfl,by omega⟩
      rintro (hr|⟨l,rfl,hl⟩)
      · exact Or.inr (Or.inl hr)
      by_cases he : l = k
      · exact Or.inl (congrArg A he)
      have e : l.val ≠ k.val := fun eq => he (Fin.ext eq)
      exact Or.inr (Or.inr ⟨l,rfl,by omega⟩)
    next hk =>
      constructor
      · rintro (rfl|h)
        · exact Or.inr ⟨_,rfl,le_rfl⟩
        exact Or.inl (root_dom p h)
      rintro (rfl|⟨l,rfl,hl⟩)
      · exact Or.inr (dominates_self _)
      exact Or.inl (congrArg A (Fin.ext (by omega)))

theorem dom_right (k : St n) :
    (∀ x, Dom p x (B k) →
      x = root n ∨ x = B k ∨ ∃ l : St n, x = H l ∧ l.val + 1 = k.val) ∧
    ∀ x, Dom p x (H k) → x = root n ∨ x = H k := by
  induction k using (measure (fun k : St n => k.val)).wf.induction with
  | h k ih =>
    have hb : ∀ x, Dom p x (B k) →
        x = root n ∨ x = B k ∨ ∃ l : St n, x = H l ∧ l.val + 1 = k.val := by
      intro x h
      rcases (ordinary_dom p (show B k ≠ root n by simp [B,root]) (in_B k)).mp h with rfl|ht
      · exact Or.inr (Or.inl rfl)
      unfold predB at ht
      split at ht
      next hk =>
        have ep : (prev k hk).val = k.val-1 := rfl
        rcases (ih _ (show (prev k hk).val < k.val by omega)).2 x ht with rfl|rfl
        · exact Or.inl rfl
        exact Or.inr (Or.inr ⟨_,rfl,by omega⟩)
      exact Or.inl (root_dom p ht)
    refine ⟨hb,fun x h => ?_⟩
    by_cases he : x = H k
    · exact Or.inr he
    have ha := (dom_A p k).mp (dominates_back h ((in_H k _).mpr (Or.inl rfl)) he)
    have hd := hb _ (dominates_back h ((in_H k _).mpr (Or.inr rfl)) he)
    rcases ha with rfl|⟨l,rfl,_⟩
    · exact Or.inl rfl
    simp [A,B,H,root] at hd

theorem dom_tip (hn : 3 ≤ n) (i : Fin n) : Dom p x (tip i) ↔
    x = tip i ∨ Dom p x (parentTip hn i) :=
  ordinary_dom p (by simp [tip,root]) (in_tip hn i)


end Family

end NetworkNodalBoundsChallenge
