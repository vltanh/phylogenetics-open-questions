module

public import QuartetOracle.ProjectionDefs
public import QuartetOracle.Reach

@[expose] public section

namespace QuartetOracle

private theorem rim_symm (n : ℕ) : Symmetry (rim n) := by
  intro x y h
  unfold rim at *
  omega

private theorem walk_linear {n i j : ℕ} {P : ℕ → Prop} (ij : i ≤ j)
    (hj : j < n) (h : ∀ x, i ≤ x → x ≤ j → P x) :
    Reach (rim n) P i j := by
  induction j, ij using Nat.le_induction with
  | base => exact .refl (h _ le_rfl le_rfl)
  | succ j ij ih =>
    have r := ih (by omega) (fun x a b => h x a (by omega))
    exact r.tail (by unfold rim; omega) (h _ (by omega) le_rfl)

private theorem walk_wrap {n i j : ℕ} {P : ℕ → Prop}
    (hi : i < n) (hj : j < n)
    (h : ∀ x, x < n → (x ≤ j ∨ i ≤ x) → P x) :
    Reach (rim n) P i j := by
  have left : Reach (rim n) P i (n-1) :=
    walk_linear (by omega) (by omega) (fun x a b => h x (by omega) (.inr a))
  have right : Reach (rim n) P 0 j :=
    walk_linear (by omega) hj (fun x _ b => h x (by omega) (.inl b))
  have e : rim n (n-1) 0 := by unfold rim; omega
  exact (left.tail e right.start).trans right

private theorem walk_arc {n i j : ℕ} {P : ℕ → Prop} (hi : i < n) (hj : j < n)
    (h : (∀ x, straight i j x → P x) ∨ (∀ x, around i j x → P x)) :
    Reach (rim n) P i j := by
  rcases h with h | h
  · rcases le_total i j with hle | hle
    · exact walk_linear hle hj (fun x a b => h x (by unfold straight; omega))
    · exact (walk_linear hle hi (fun x a b => h x (by unfold straight; omega))).reverse
        (rim_symm n)
  · rcases le_total i j with hle | hle
    · exact (walk_wrap hj hi (fun x _ b => h x (by unfold around; omega))).reverse (rim_symm n)
    · exact walk_wrap hi hj (fun x _ b => h x (by unfold around; omega))

private theorem walking_gap {P : ℕ → Prop} {n a b c d : ℕ}
    (ha : a < n) (hb : b < n) (na : ¬P a) (nb : ¬P b)
    (h : Reach (rim n) P c d) :
    betweenPositions a b c ↔ betweenPositions a b d := by
  induction h with
  | refl => rfl
  | @tail y z h e hz ih =>
    have hy := h.finish
    have ay : a ≠ y := fun he => na (he.symm ▸ hy)
    have by' : b ≠ y := fun he => nb (he.symm ▸ hy)
    have az : a ≠ z := fun he => na (he.symm ▸ hz)
    have bz : b ≠ z := fun he => nb (he.symm ▸ hz)
    apply ih.trans
    unfold betweenPositions rim at *
    omega

theorem circle_test (n a b c d : ℕ) (ha : a < n) (hb : b < n)
    (hc : c < n) (hd : d < n) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) :
    Quartet (rim n) a b c d ↔ ¬ alternates a b c d := by
  constructor
  · rintro ⟨P, r, s⟩ neg
    exact neg (walking_gap ha hb (not_not_intro r.start) (not_not_intro r.finish) s)
  · intro h
    unfold alternates betweenPositions at h
    by_cases inside : straight a b c
    · unfold straight at inside
      refine ⟨around a b, walk_arc ha hb (.inr (fun _ hv => hv)), walk_arc hc hd (.inl ?_)⟩
      intro x hx
      unfold straight around at *
      omega
    · unfold straight at inside
      refine ⟨straight a b, walk_arc ha hb (.inl (fun _ hv => hv)), walk_arc hc hd ?_⟩
      by_cases both : (c < min a b ∧ d < min a b) ∨ (max a b < c ∧ max a b < d)
      · left
        intro x hx
        unfold straight at *
        omega
      · right
        intro x hx
        unfold straight around at *
        omega

end QuartetOracle
