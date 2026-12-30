module

public import TripletPareto.Skeleton

set_option autoImplicit false

@[expose] public section

namespace TripletPareto
noncomputable section
open scoped Classical

variable {r : Nat} {H : Family (Label r)}

theorem witness_masks : ∀ M ∈ cladeList witness,
    M = 63 ∨ M = 53 ∨ M = 33 ∨ M = 20 ∨ M = 10 ∨ M = 32 ∨
    ∃ x : Fin 5, M = singleton (original x) := by
  decide +kernel

theorem no_single (x : Fin 5) : ¬ Proper (bundle r (singleton (original x))) := by
  have only (a : Label r) (h : bundle r (singleton (original x)) a) : a = .inl x := by
    cases a with
    | inr j =>
      have z : ∀ k : Fin 5, has (singleton (original k)) 5 = false := by decide +kernel
      exact (Bool.eq_false_iff.mp (z x) h).elim
    | inl y =>
      have m : ∀ u v : Fin 5, has (singleton (original u)) (original v) = true → v = u :=
        by decide +kernel
      exact congrArg Sum.inl (m x y h)
  rintro ⟨⟨a,b,ha,hb,d⟩,_⟩
  exact d ((only _ ha).trans (only _ hb).symm)

theorem no_full : ¬ Proper (bundle r 63) := by
  rintro ⟨_,x,h⟩
  exact h ((by decide +kernel : ∀ t : Taxon, has 63 t = true) _)

theorem all_copies (j : Fin r) (e : j.val = r-1) : bundle r 32 = cloneBlock j := by
  funext x
  apply propext
  cases x with
  | inl a =>
    exact (by decide +kernel : ∀ k : Fin 5, has 32 (original k) = true ↔ False) a
  | inr i =>
    exact ⟨fun _ => (show i ≤ j by omega),fun _ => (by decide +kernel : has 32 5 = true)⟩

theorem front_bundle : bundle r 53 = front r := by
  funext x
  apply propext
  cases x with
  | inl a =>
    exact (by decide +kernel : ∀ k : Fin 5,
      has 53 (original k) = true ↔ k = 0 ∨ k = 2 ∨ k = 4) a
  | inr i => exact ⟨fun _ => trivial,fun _ => (by decide +kernel : has 53 5 = true)⟩

theorem pocket_bundle : bundle r 33 = pocket r := by
  funext x
  apply propext
  cases x with
  | inl a =>
    exact (by decide +kernel : ∀ k : Fin 5, has 33 (original k) = true ↔ k = 0) a
  | inr i => exact ⟨fun _ => trivial,fun _ => (by decide +kernel : has 33 5 = true)⟩

theorem left_bundle : bundle r 20 = leftPair r := by
  funext x
  apply propext
  cases x with
  | inl a =>
    exact (by decide +kernel : ∀ k : Fin 5, has 20 (original k) = true ↔ k = 2 ∨ k = 4) a
  | inr i => exact (by decide +kernel : has 20 5 = true ↔ False)

theorem right_bundle : bundle r 10 = rightPair r := by
  funext x
  apply propext
  cases x with
  | inl a =>
    exact (by decide +kernel : ∀ k : Fin 5, has 10 (original k) = true ↔ k = 1 ∨ k = 3) a
  | inr i => exact (by decide +kernel : has 10 5 = true ↔ False)

/-- `lem:shape` The pinned resolutions force every proper cluster of the witness. -/
theorem force_shape (p : Pinned H) (i : Fin r)
    (C : Cluster (Label r)) (pr : Proper C) (w : grown r witness C) : H C := by
  rcases w with ⟨M,m,rfl⟩|⟨j,rfl⟩
  · rcases witness_masks _ m with rfl|rfl|rfl|rfl|rfl|rfl|⟨x,rfl⟩
    · exact (no_full pr).elim
    · rw [front_bundle]
      exact force_front p i
    · rw [pocket_bundle]
      exact force_pocket p i
    · rw [left_bundle]
      exact force_left p i
    · rw [right_bundle]
      exact force_right p i
    · have h := i.isLt
      let j : Fin r := ⟨r-1,by omega⟩
      rw [all_copies j rfl] at pr ⊢
      exact force_prefix p _ pr
    exact (no_single x pr).elim
  exact force_prefix p _ pr

/-- `thm:unique` Every optimum has exactly the proper clusters of the binary witness. -/
theorem unique_shape (h : 2 ≤ r) (i : Fin r) (m : Maximizes i H) :
    SameShape H (grown r witness) := by
  apply same_from_triples _ labels_complete m.1 (grown_binary witness_example r)
  rintro x y z d ⟨C,w,cx,cy,n⟩
  have pr : Proper C := ⟨⟨x,y,cx,cy,d⟩,z,n⟩
  exact ⟨C,force_shape (optimal_pinned h i m) i _ pr w,cx,cy,n⟩

end
end TripletPareto
