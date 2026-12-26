module

public import HybridCutoff.TripletDefs

@[expose] public noncomputable section

namespace HybridCutoff

/-- A component for every ordinary vertex and the hybrid, plus an
optional root-side component. Either path may be a direct arc. -/
def attachments {d : ℕ} (C : Cycle d) : Prop :=
  4 ≤ d ∧ (cycleOrder C).Nodup ∧ (cycleOrder C).toFinset = Finset.univ

/-- Route information for a single cycle. With the hybrid and two ordinary
labels, the earlier parental histories exclude either the two ordinary
labels (equal final scores) or the older ordinary label and the hybrid. -/
def Routes.onCycle {d : ℕ} (R : Routes) (C : Cycle d) (n : Fin 3 → Fin d) : Prop :=
  0 < R.a ∧ 0 < R.b ∧
  ((R.i ≠ R.j) ↔ (C.hybrid ∈ Set.range n ∧ ∀ k, C.rootSide ≠ some (n k))) ∧
  (R.i ≠ R.j →
    (R.u = R.v ∧ n R.i ≠ C.hybrid ∧ n R.j ≠ C.hybrid) ∨
    (R.u < R.v ∧ n R.j = C.hybrid))

def Routes.separation (R : Routes) (η : ℝ) : Prop :=
  R.margin η ∧ (R.i ≠ R.j → 4 * η < R.a ∧ 4 * η < R.b)

def scan {d : ℕ} {J : Type*} (names : J → Fin 3 → Fin d) (X : J → Triple) (η : ℝ)
    (j : J) (s : Fin 3) : Option (Fin d) :=
  report (names j ∘ Equiv.swap s 0) (fun w => X j w ∘ Equiv.swap s 0) η

/-- Possible hybrids and components excluded from all informative triples. -/
def orient {d : ℕ} {J : Type*} (names : J → Fin 3 → Fin d) (X : J → Triple) (η : ℝ) :
    Set (Fin d) × Set (Fin d) :=
  ({x | ∃ j s, scan names X η j s = some x},
   {x | ¬ ∃ j s, scan names X η j s ≠ none ∧ x ∈ Set.range (names j)})

def coversDown {d : ℕ} {J : Type*} (C : Cycle d) (names : J → Fin 3 → Fin d) : Prop :=
  (∀ j, Function.Injective (names j)) ∧
  (∀ x y z, x ≠ y → y ≠ z → x ≠ z → C.rootSide ≠ some x →
    C.rootSide ≠ some y → C.rootSide ≠ some z → ∃ j, Set.range (names j) = {x,y,z})

end HybridCutoff
