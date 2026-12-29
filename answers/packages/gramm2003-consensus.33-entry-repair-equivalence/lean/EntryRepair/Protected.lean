module

public import EntryRepair.DeletionDefs

@[expose] public section

namespace EntryRepair

variable {U V : Type}

private theorem free_layer {k : Nat} (D : List (Copy U V k)) (bound : D.length ≤ k) :
    ∃ i : Fin (k + 1), ∀ u : U, Sum.inl (u,i) ∉ D := by
  classical
  let indices := D.map (fun v => match v with
    | .inl (_,i) => i
    | .inr _ => 0)
  apply Classical.byContradiction
  intro no
  have sub : List.finRange (k + 1) ⊆ indices := by
    intro i _
    apply Classical.byContradiction
    intro h
    apply no
    refine ⟨i, fun u hu => h ?_⟩
    exact List.mem_map.mpr ⟨.inl (u,i), hu, rfl⟩
  have tooMany := (List.nodup_finRange _).length_le_of_subset sub
  simp [indices] at tooMany
  omega

theorem protected_iff_oct (G : Sum U V → Sum U V → Prop) (items : List V)
    (distinct : items.Nodup) (cover : ∀ v, v ∈ items) (k : Nat) :
    Protected G items k ↔ OCT (copies G k) k := by
  classical
  constructor
  · rintro ⟨d, bound, f, proper⟩
    let D : List (Copy U V k) := (items.filter d).map Sum.inr
    have keepOf (z : Copy U V k) (h : z ∉ D) : keep d (forget k z) := by
      cases z with
      | inl x => exact True.intro
      | inr v =>
        change d v = false
        cases hd : d v with
        | false => rfl
        | true =>
          exact False.elim (h (List.mem_map.mpr
            ⟨v, List.mem_filter.mpr ⟨cover v, hd⟩, rfl⟩))
    exact ⟨D, by simpa [D] using bound, f ∘ forget k,
      fun x y e hx hy => proper _ _ e (keepOf x hx) (keepOf y hy)⟩
  · rintro ⟨D, bound, f, proper⟩
    obtain ⟨i, hi⟩ := free_layer D bound
    let d (v : V) : Bool := decide (Sum.inr v ∈ D)
    let lift : Sum U V → Copy U V k := fun x => match x with
      | .inl u => .inl (u,i)
      | .inr v => .inr v
    have hforget (x : Sum U V) : forget k (lift x) = x := by cases x <;> rfl
    have survives (x : Sum U V) (hx : keep d x) : lift x ∉ D := by
      cases x with
      | inl u => exact hi u
      | inr v => simpa [keep, d] using hx
    refine ⟨d, ?_, f ∘ lift, ?_⟩
    · let right : Copy U V k → Option V := fun x => match x with
        | .inl _ => none
        | .inr v => some v
      have sub : items.filter d ⊆ D.filterMap right := by
        intro v hv
        have h := (List.mem_filter.mp hv).2
        exact List.mem_filterMap.mpr ⟨.inr v, of_decide_eq_true h, rfl⟩
      exact Nat.le_trans ((List.Nodup.sublist List.filter_sublist distinct).length_le_of_subset sub)
        (Nat.le_trans (List.length_filterMap_le _ _) bound)
    · intro x y e hx hy
      exact proper _ _ (by simpa [copies, hforget] using e)
        (survives x hx) (survives y hy)

end EntryRepair
