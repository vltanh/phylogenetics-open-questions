module

public import HybridCutoff.ScanDefs

@[expose] public noncomputable section

namespace HybridCutoff

def sameSide {d : ℕ} (C : Cycle d) (x y : Fin d) : Prop :=
  (x ∈ C.left ∧ y ∈ C.left) ∨ (x ∈ C.right ∧ y ∈ C.right)

def precedes {d : ℕ} (C : Cycle d) (x y : Fin d) : Prop :=
  sameSide C x y ∧ C.age y < C.age x

/-- For distinct early cherries at a common joining time the excluded labels
are on opposite paths. For unequal joining times, the first excluded label
is the older ordinary vertex on the common path. -/
def Routes.pathTimes {d : ℕ} (R : Routes) (C : Cycle d) (n : Fin 3 → Fin d) : Prop :=
  R.i ≠ R.j →
    (R.u = R.v → ¬ sameSide C (n R.i) (n R.j)) ∧
    (R.u < R.v → ∀ s, R.i ≠ s → R.j ≠ s → precedes C (n R.i) (n s))

/-- A strict report with the younger baseline y, older ordinary x and hybrid h. -/
def orderScan {d : ℕ} {J : Type*} (names : J → Fin 3 → Fin d) (X : J → Triple)
    (η : ℝ) (x y : Fin d) : Prop :=
  ∃ j s h, scan names X η j s = some h ∧ names j s = y ∧ x ∈ Set.range (names j) ∧
    x ≠ y ∧ x ≠ h ∧ y ≠ h

end HybridCutoff
