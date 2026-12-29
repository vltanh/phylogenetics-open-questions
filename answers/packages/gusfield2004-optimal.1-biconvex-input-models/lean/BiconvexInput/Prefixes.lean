module

public import BiconvexInput.Ports

@[expose] public section
namespace BiconvexInput

theorem port_changes {k : ℕ} (i : Fin k) (s : Bool) (x y : ℕ) :
    (near (stairL k) (stairR k) s x y ∧
        ¬ near (shiftL k i.val) (shiftR k i.val) s x y ↔
      ∃ h, x = point i s h ∧ y = front i s h false none) ∧
    (near (shiftL k i.val) (shiftR k i.val) s x y ∧
        ¬ near (stairL k) (stairR k) s x y ↔
      ∃ h, x = point i s h ∧ y = front i s h true none) := by
  cases s with
  | false => exact switch_difference i x y
  | true =>
    change (near _ _ false y x ∧ ¬ near _ _ false y x ↔ _) ∧
      (near _ _ false y x ∧ ¬ near _ _ false y x ↔ _)
    rw [(switch_difference i y x).1,(switch_difference i y x).2]
    constructor
    · exact ⟨fun ⟨h,p,q⟩ => ⟨h,q,p⟩,fun ⟨h,p,q⟩ => ⟨h,q,p⟩⟩
    · have left : ∀ h : Fin 4, nextPoint true (h+1) = h := by decide
      have right : ∀ h : Fin 4, nextPoint true h + 1 = h := by decide
      constructor
      · rintro ⟨h,p,q⟩
        refine ⟨h+1,q,?_⟩
        change y = point i false (nextPoint true (h+1))
        rwa [left]
      · rintro ⟨h,p,q⟩
        refine ⟨nextPoint true h,q,?_⟩
        rwa [right]

theorem untouched {k : ℕ} (i : Fin k) (s : Bool) (x y : ℕ)
    (h : ∀ u, x ≠ point i s u) :
    near (stairL k) (stairR k) s x y ↔ near (shiftL k i.val) (shiftR k i.val) s x y := by
  obtain ⟨a,b⟩ := port_changes i s x y
  simp [h] at a b
  tauto

theorem port_neighbors {k : ℕ} (i : Fin k) (s : Bool) (h : Fin 4) (y : ℕ) :
    (near (stairL k) (stairR k) s (point i s h) y ∧
        ¬ near (shiftL k i.val) (shiftR k i.val) s (point i s h) y ↔
      y = front i s h false none) ∧
    (near (shiftL k i.val) (shiftR k i.val) s (point i s h) y ∧
        ¬ near (stairL k) (stairR k) s (point i s h) y ↔
      y = front i s h true none) := by
  obtain ⟨a,b⟩ := port_changes i s (point i s h) y
  have eq (u) : point i s h = point i s u ↔ h = u :=
    ⟨fun e => congrArg Prod.snd (ports_disjoint s (a₁ := (i,h)) (a₂ := (i,u)) e),
      fun e => e ▸ rfl⟩
  simp [a,b,eq]

theorem front_neighbors {k : ℕ} (i : Fin k) (s : Bool) (h : Fin 4) (j : Option (Fin k)) :
    near (stairL k) (stairR k) s (point i s h) (front i s h false j) ∧
    near (shiftL k i.val) (shiftR k i.val) s (point i s h) (front i s h true j) := by
  cases j with
  | none =>
    exact ⟨((port_neighbors i s h _).1.mpr rfl).1,((port_neighbors i s h _).2.mpr rfl).1⟩
  | some j =>
    have n := padding_near i j s h
    refine ⟨n,?_⟩
    by_contra ht
    have g := (port_neighbors i s h _).1.mp ⟨n,ht⟩
    exact padding_disjoint i j s (!s) h h g

theorem same_remainder {k : ℕ} (i : Fin k) (s : Bool) (h : Fin 4) (y : ℕ) :
    rest (stairL k) (stairR k) i s h false y ↔
      rest (shiftL k i.val) (shiftR k i.val) i s h true y := by
  obtain ⟨a,b⟩ := port_neighbors i s h y
  simp only [rest,Option.forall,show ∀ u,front i s h true (some u) =
      front i s h false (some u) from fun _ => rfl]
  rw [show front i s h false none ≠ y ↔ y ≠ front i s h false none from ne_comm,
      show front i s h true none ≠ y ↔ y ≠ front i s h true none from ne_comm]
  tauto

end BiconvexInput
