module
public import DirectRF.Compare
@[expose] public noncomputable section
namespace DirectRF
open Finset

theorem discard {L : Type} (x : L → ℕ) (r : ℕ → L) (f g : L → Bool)
    (i j k : ℕ) (di : Diff x r f i) (dj : Diff x r f j) (ne : i ≠ j)
    (other : Split x r g k) : f ≠ g := by
  rintro rfl
  exact ne (((other i).mp di).1.trans ((other j).mp dj).1.symm)

theorem refine {V : Type} (c word id : V → ℕ)
    (joint : ∀ a b, id a = id b ↔ (c a, word a) = (c b, word b))
    (a b : V) : id a = id b ↔ c a = c b ∧ word a = word b := by
  rw [joint, Prod.mk.injEq]

theorem multiplicity {V W K C : Type} [DecidableEq K] [DecidableEq C]
    (x : V → C) (y : W → C) (a : V → K) (b : W → K)
    (exactKey : ∀ i j, a i = b j ↔ x i = y j)
    (s : Finset V) (t : Finset W) (v : V) (w : W) (shared : a v = b w) :
    min (s.filter fun i => a i = a v).card (t.filter fun j => b j = b w).card =
    min (s.filter fun i => x i = x v).card (t.filter fun j => y j = y w).card := by
  have eq := (exactKey _ _).mp shared
  have h : (fun i => a i = a v) = (fun i => x i = x v) := by
    funext i
    apply propext
    rw [shared, exactKey, eq]
  have k : (fun j => b j = b w) = (fun j => y j = y w) := by
    funext j
    apply propext
    rw [← shared, eq_comm, exactKey, eq]
    exact eq_comm
  simp only [h,k]

theorem distance {C : Type} (s : Finset C) (x y : C → ℕ) :
    (∑ z ∈ s, (x z - y z + (y z - x z))) + 2 * (∑ z ∈ s, min (x z) (y z)) =
    (∑ z ∈ s, x z) + ∑ z ∈ s, y z := by
  rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl (fun z _ => by omega)

theorem orthogonal {A B D : Type} (left : A → D → Bool) (right : B → D → Bool)
    (full : A → Prop)
    (paths : ∀ i, full i ↔ ∀ j, ∃ k, left i k = true ∧ right j k = true) :
    (∃ i j, ∀ k, left i k = false ∨ right j k = false) ↔ ¬ ∀ i, full i := by
  simp only [paths]
  push Not
  simp only [Bool.not_eq_true]
  exact exists_congr fun i => exists_congr fun j => forall_congr' fun k => by
    cases left i k <;> cases right j k <;> simp

end DirectRF
