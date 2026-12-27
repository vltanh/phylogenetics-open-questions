module
public import CrossingDeletion.Order
@[expose] public noncomputable section
namespace CrossingDeletion
open scoped Classical
open Finset
variable {s t : Word} {ka kb K i j u v : ℕ} {ps : List Pair} {p q : Pair}


theorem miss (h : Alignment s t ps (ka+1) kb) (hi : i ∈ s.pos)
    (hn : i ∉ ps.map Prod.fst) : Alignment (drop s i) t ps ka kb := by
  have sub := h.1.erase i
  rw [List.erase_of_not_mem hn] at sub
  refine ⟨sub,h.2.1,?_,h.2.2.2⟩
  change (s.pos.erase i).length ≤ _
  rw [List.length_erase_of_mem hi]
  have := h.2.2.1
  omega

theorem lift_drop (h : Alignment (drop s i) t ps ka kb) (hi : i ∈ s.pos) :
    Alignment s t ps (ka+1) kb := by
  refine ⟨h.1.trans List.erase_sublist,h.2.1,?_,h.2.2.2⟩
  have v := h.2.2.1
  change (s.pos.erase i).length ≤ _ at v
  rw [List.length_erase_of_mem hi] at v
  omega

theorem no_conflict (he : conflict? s = none) : Nested s := by
  intro h
  simp [conflict?,h] at he

theorem conflict {x : Conflict} (he : conflict? s = some x) : Crosses s x := by
  unfold conflict? at he
  split at he
  next h => rw [← Option.some.inj he]; exact h.choose_spec
  contradiction

theorem mixed_correct (oracle : Oracle)
    (base : ∀ a b k l, Valid a → Valid b → Nested a → Nested b →
      (oracle a b k l ↔ Feasible a b k l))
    (s t : Word) (ka kb : ℕ) (hs : Valid s) (ht : Valid t) (hn : Nested t) :
    mixed oracle t kb ka s ↔ Feasible s t ka kb := by
  induction ka generalizing s with
  | zero =>
    rw [mixed]
    cases h : conflict? s with
    | none => simpa using base s t 0 kb hs ht (no_conflict h) hn
    | some x =>
      have hx := conflict h
      suffices ¬Feasible s t 0 kb by simp [this]
      rintro ⟨ps,hp⟩
      obtain ⟨i,hi,hni⟩ := crossing_obstruction s t _ _ x ps hs ht hn hx hp
      exact hni ((hp.1.eq_of_length (le_antisymm hp.1.length_le
        (by simpa using hp.2.2.1))).symm ▸ hx.1 i hi)
  | succ k ih =>
    rw [mixed]
    cases h : conflict? s with
    | none => exact base s t _ _ hs ht (no_conflict h) hn
    | some x =>
      have hx := conflict h
      constructor
      · rintro ⟨i,hi,ha⟩
        obtain ⟨ps,hp⟩ := (ih _ (hs.drop i)).mp ha
        exact ⟨ps,lift_drop hp (hx.1 i hi)⟩
      rintro ⟨ps,hp⟩
      obtain ⟨i,hi,hni⟩ := crossing_obstruction s t _ _ x ps hs ht hn hx hp
      exact ⟨i,hi,(ih _ (hs.drop i)).mpr ⟨ps,miss hp (hx.1 i hi) hni⟩⟩

theorem nested_leaf_charge (s : Word) (ka kb : ℕ) :
    leafCharge kb ka s ≤ 4^ka * 3^kb := by
  induction ka generalizing s with
  | zero =>
    rw [leafCharge]
    split <;> simp
  | succ k ih =>
    rw [leafCharge]
    cases h : conflict? s with
    | none =>
      change 3^(k+1+kb) ≤ _
      rw [pow_add]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
    | some x =>
      simp only [Conflict.ends,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      rw [pow_succ',mul_assoc]
      have := ih (drop s x.a)
      have := ih (drop s x.b)
      have := ih (drop s x.c)
      have := ih (drop s x.d)
      omega

end CrossingDeletion
