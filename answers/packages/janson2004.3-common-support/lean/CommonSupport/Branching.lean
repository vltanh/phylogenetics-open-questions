module

public import CommonSupport.Finite

@[expose] public section

namespace CommonSupport

variable {A B C : Type}

/-- Replicate branches along a surjection of child indices. -/
def replicateBoundary (f : C → B) : (n : ℕ) → Boundary A B n → Boundary A C n
  | 0, t => t
  | n + 1, t => fun c => replicateBoundary f n (t (f c))

theorem supports_replicate_iff (R : A → A → Prop) (f : C → B)
    (hf : Function.Surjective f) (n : ℕ) (a : A) (t : Boundary A B n) :
    Supports R n a (replicateBoundary f n t) ↔ Supports R n a t := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [replicateBoundary, Supports, ih]
    constructor
    · intro h b
      obtain ⟨c, rfl⟩ := hf b
      exact h c
    · intro h c
      exact h (f c)

variable [Fintype A] [DecidableEq A] [Fintype B] [Fintype C]

/-- More replicated children can only make common support harder to obtain. -/
theorem common_of_surjection (R : A → A → Prop) (f : C → B)
    (hf : Function.Surjective f) (n : ℕ) (h : CommonAt (B := C) R n) :
    CommonAt (B := B) R n := by
  intro a a' t
  have ht := h a a' (replicateBoundary f n t)
  simpa only [supports_replicate_iff R f hf] using ht

theorem supports_congr (R R' : A → A → Prop) (h : ∀ a b, R a b ↔ R' a b)
    (n : ℕ) (a : A) (t : Boundary A B n) : Supports R n a t ↔ Supports R' n a t := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp only [Supports, h, ih]

theorem common_congr (R R' : A → A → Prop) (h : ∀ a b, R a b ↔ R' a b)
    (n : ℕ) : CommonAt (B := B) R n ↔ CommonAt (B := B) R' n := by
  simp only [CommonAt, supports_congr R R' h]

theorem common_one_iff [Nonempty B] (R : A → A → Prop) :
    CommonAt (B := B) R 1 ↔ ∀ a a' c : A, R a c ↔ R a' c := by
  constructor
  · intro h a a' c
    have ht := h a a' (fun _ : B => c)
    simpa [Supports] using ht
  · intro h a a' t
    simp only [Supports]
    simp only [h a a']

end CommonSupport
