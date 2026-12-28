module

public import SparseHomoplasy.Paths

set_option autoImplicit false

@[expose] public section

namespace SparseHomoplasy
open Finset Relation

variable {m n k s e : ℕ} {N : Network m n} {H : History n s} {t : Fin n → ℕ}
    {u v w x y z p q : Fin n} {i j : Fin s}


namespace Cycle

def ring (shift : Bool) : Network 13 15 where
  rootName := 0
  name := ⟨fun i => ⟨i.val, by omega⟩, fun i j h => Fin.ext (congrArg (@Fin.val 15) h)⟩
  arcs := {(0, 13), (0, 14), (1, 7), (2, 8), (3, 9), (4, 10), (5, 11), (6, 12)} ∪
    if shift then {(13, 3), (13, 4), (14, 6), (14, 1), (1, 2), (3, 2), (4, 5), (6, 5)}
    else {(13, 2), (13, 3), (14, 5), (14, 6), (2, 1), (6, 1), (3, 4), (5, 4)}

def time (shift : Bool) (x : Fin 15) : ℕ :=
  if x = 0 then 0 else if 13 ≤ x.val then 1 else if 7 ≤ x.val then 4
  else if (x.val % 3 == if shift then 2 else 1) then 3 else 2

def data (shift : Bool) : History 15 12 where
  origin i := some (if shift then ![1, 3, 13, 4, 6, 14, 7, 8, 9, 10, 11, 12] i
    else ![2, 13, 3, 5, 14, 6, 7, 8, 9, 10, 11, 12] i)
  bit i x :=
    if x = 0 then false
    else if x = 13 then i.val == (if shift then 2 else 1)
    else if x = 14 then i.val == (if shift then 5 else 4)
    else (i.val == (x.val + 5) % 6 || i.val == (x.val + 4) % 6 ||
      (x.val > 6 && i.val == x.val - 1))

set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 16384

lemma clock (s : Bool) : Clock (ring s) (time s) := by
  cases s <;> constructor <;> decide +kernel

lemma forks (s : Bool) :
    ∀ v ∉ (ring s).samples, 2 ≤ (normalChildren (ring s) v).card := by
  cases s <;> decide +kernel

lemma sibling (s : Bool) : SampledSiblings (ring s) := by
  unfold SampledSiblings
  cases s <;> decide +kernel

lemma markers (s : Bool) : Witnesses (ring s) (data s) univ 1 := by
  unfold Witnesses
  cases s <;> decide +kernel

lemma clean (s : Bool) : ∀ i, Clean (ring s) (data s) i := by
  unfold Clean
  cases s <;> decide +kernel

lemma same : ∀ i, Observation (ring false) (data false) i =
    Observation (ring true) (data true) i := by
  have h : ∀ (i : Fin 12) (a : Fin 13),
      (data false).bit i ((ring false).name a) = (data true).bit i ((ring true).name a) := by
    decide +kernel
  exact fun i => funext (h i)

lemma distinct : ¬ ∃ f : Fin 15 ≃ Fin 15, ArcIso (ring false) (ring true) f := by
  rintro ⟨f, h⟩
  have a : ((ring false).name 2, (ring false).name 1) ∈ (ring false).arcs := by decide
  have b := (h.2.2 _ _).mp a
  rw [h.2.1, h.2.1] at b
  exact (by decide : ((ring true).name 2, (ring true).name 1) ∉ (ring true).arcs) b

end Cycle

namespace Proof

/-- Theorem `thm:cycle`. A clean ambiguity with sampled siblings and tied parental times. -/
theorem clean_ambiguity :
    ∃ (N M : Network 13 15) (t r : Fin 15 → ℕ) (H J : History 15 12),
      Clock N t ∧ Clock M r ∧
      (∀ v ∉ N.samples, 2 ≤ (normalChildren N v).card) ∧
      (∀ v ∉ M.samples, 2 ≤ (normalChildren M v).card) ∧
      SampledSiblings N ∧ SampledSiblings M ∧
      (∀ i, Clean N H i ∧ Clean M J i ∧ Observation N H i = Observation M J i) ∧
      Witnesses N H univ 1 ∧ Witnesses M J univ 1 ∧
      ¬ (∃ f : Fin 15 ≃ Fin 15, ArcIso N M f) := by
  exact ⟨Cycle.ring false, Cycle.ring true, Cycle.time false, Cycle.time true,
    Cycle.data false, Cycle.data true, Cycle.clock _, Cycle.clock _, Cycle.forks _, Cycle.forks _,
    Cycle.sibling _, Cycle.sibling _, fun i => ⟨Cycle.clean _ i, Cycle.clean _ i, Cycle.same i⟩,
    Cycle.markers _, Cycle.markers _, Cycle.distinct⟩

end Proof

end SparseHomoplasy
