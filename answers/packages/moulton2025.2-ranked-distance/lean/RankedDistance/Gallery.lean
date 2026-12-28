module
public import RankedDistance.Layers
public import RankedDistance.Zigzag
@[expose] public noncomputable section
namespace RankedDistance
open scoped Classical
open Finset
variable {n : ℕ} {X Y Z : Chain n} {i j k l : ℕ}
  {allowed : Chain n → Prop}

theorem Walk.append (p : Walk allowed X k Y) (q : Walk allowed Y l Z) :
    Walk allowed X (k+l) Z := by
  induction q with
  | nil _ => exact p
  | snoc _ h d ih => exact .snoc ih h d

theorem Walk.first (p : Walk allowed X k Y) : allowed X := by
  induction p with
  | nil h => exact h
  | snoc _ _ _ ih => exact ih

theorem Walk.last (p : Walk allowed X k Y) : allowed Y := by
  cases p with
  | nil h => exact h
  | snoc _ h _ => exact h

theorem hamming_symm (X Y : Chain n) : hamming X Y = hamming Y X := by
  simp only [hamming,ne_comm]

theorem Walk.reverse (p : Walk allowed X k Y) : Walk allowed Y k X := by
  induction p with
  | nil h => exact .nil h
  | @snoc k Y Z q h d ih =>
    have t : Walk allowed Z 1 Y := .snoc (.nil h) q.last ((hamming_symm Z Y).trans d)
    rw [Nat.add_comm]
    exact t.append ih

theorem Walk.ambient (p : Walk tree X k Y) : Walk valid X k Y := by
  induction p with
  | nil h => exact .nil h.1
  | snoc _ h d ih => exact .snoc ih h.1 d

theorem hamming_one (X Y : Chain n) : hamming X Y = 1 ↔
    ∃ j : Fin n, X j ≠ Y j ∧ ∀ i, i ≠ j → X i = Y i := by
  rw [hamming,card_eq_one]
  constructor
  · rintro ⟨j,p⟩
    have t (i : Fin n) : X i ≠ Y i ↔ i = j := by
      simpa using Finset.ext_iff.mp p i
    exact ⟨j,(t j).mpr rfl,fun i h => by by_contra e;exact h ((t i).mp e)⟩
  rintro ⟨j,p,q⟩
  refine ⟨j,?_⟩
  ext i
  by_cases e : i = j
  · simp [e,p]
  simp [e,q i e]

theorem interior (v : valid X) (u : valid Y) (p : hamming X Y = 1) :
    ∃ r : ℕ, r+2 < n ∧ ∀ j < n, j ≠ r+1 → levelAt X j = levelAt Y j := by
  obtain ⟨a,e,t⟩ := (hamming_one X Y).mp p
  have z : a.val ≠ 0 := fun h => e ((v.1 a h).trans (u.1 a h).symm)
  have f : a.val+1 ≠ n := fun h => e ((v.2.1 a h).trans (u.2.1 a h).symm)
  refine ⟨a.val-1,by omega,?_⟩
  intro j h m
  simp only [levelAt,dite_eq_left h]
  exact t _ (by intro d;have := congrArg Fin.val d;dsimp at this;omega)

theorem valid.liftCert {P : Cover n} (v : valid X) (h : i ≤ j) (m : j < n)
    (z : cert P (levelAt X i) k) : cert P (levelAt X j) (k+(j-i)) := by
  induction j, h using Nat.le_induction with
  | base => simpa using z
  | succ j l ih =>
    rw [show k + (j.succ-i) = k+(j-i)+1 by omega]
    exact (ih (by omega)).up (v.info (by omega)).1 (v.move m)

theorem valid.fallCert {P : Cover n} (v : valid X) (h : i ≤ j) (m : j < n)
    (z : cert P (levelAt X j) k) : cert P (levelAt X i) k := by
  induction j, h using Nat.le_induction with
  | base => exact z
  | succ j _ ih => exact ih (by omega) (z.down (v.move m))

theorem tree.canonical (v : tree X) (h : i < n) (g : j < n) :
    cert (levelAt X i) (levelAt X j) (max i j) := by
  have z := v.1.liftCert (Nat.zero_le _) h
    (show cert (start n) (levelAt X 0) 0 by rw [v.1.base (by omega)];exact start_cert n)
  have t : cert (levelAt X i) (levelAt X i) i := by
    simpa using z.anchor (v.proper h).1.1
  rcases le_total i j with e|e
  · exact (v.1.liftCert e g t).mono (by omega)
  exact (v.1.fallCert e h t).mono (by omega)

end RankedDistance
