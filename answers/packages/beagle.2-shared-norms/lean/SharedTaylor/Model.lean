module

public import Mathlib

open scoped BigOperators

@[expose] public section

namespace SharedTaylor

abbrev Kernel (n : ℕ) := Fin (n + 1) → Fin (n + 1) → ℝ
abbrev Column (n : ℕ) := Fin (n + 1) → ℝ

noncomputable def applyKernel {n : ℕ} (A : Kernel n) (v : Column n) : Column n :=
  fun i => ∑ j, A i j * v j

noncomputable def absTranspose {n : ℕ} (A : Kernel n) : Kernel n :=
  fun i j => |A j i|

noncomputable def basis {n : ℕ} (j : Fin (n + 1)) : Column n :=
  fun i => if i = j then 1 else 0

noncomputable def applyPrefix {n : ℕ} (A : Kernel n) (v : Column n) : ℕ → Column n
  | 0 => v
  | q + 1 => applyKernel A (applyPrefix A v q)

noncomputable def columnNorm {n : ℕ} (A : Kernel n) (q : ℕ)
    (j : Fin (n + 1)) : ℝ :=
  ∑ i, |applyPrefix A (basis j) q i|

noncomputable def envelope {n : ℕ} (A : Kernel n) (q : ℕ) : Column n :=
  applyPrefix (absTranspose A) (fun _ => 1) q

noncomputable def maxColumn {n : ℕ} (v : Column n) : ℝ :=
  Finset.univ.sup' (by simp) v

noncomputable def normPower {n : ℕ} (A : Kernel n) (q : ℕ) : ℝ :=
  maxColumn (columnNorm A q)

noncomputable def lower {n : ℕ} (A : Kernel n) (seen : Finset (Fin (n + 1)))
    (q : ℕ) : ℝ :=
  if q = 1 then normPower A q
  else maxColumn (fun j => if j ∈ seen then columnNorm A q j else 0)

noncomputable def upper {n : ℕ} (A : Kernel n) (seen : Finset (Fin (n + 1)))
    (q : ℕ) : ℝ :=
  if q = 1 then normPower A q
  else max (lower A seen q) (maxColumn (fun j => if j ∈ seen then 0 else envelope A q j))

structure Plan where
  degree : ℕ
  scaling : ℕ
  passIndex : ℕ

def Plan.work (plan : Plan) : ℕ := plan.degree * plan.scaling

def planLE (a b : Plan) : Prop :=
  a.work < b.work ∨ (a.work = b.work ∧
    (a.passIndex < b.passIndex ∨ (a.passIndex = b.passIndex ∧
      (a.degree < b.degree ∨ (a.degree = b.degree ∧ a.scaling ≤ b.scaling)))))

def requiredPowers (passIndex : ℕ) : Finset ℕ :=
  if passIndex = 0 then {1} else {passIndex, passIndex + 1}

def admissible (available : Finset ℕ) (maxPass : ℕ) (plan : Plan) : Prop :=
  plan.degree ∈ available ∧ 1 ≤ plan.degree ∧ 1 ≤ plan.scaling ∧
  (plan.passIndex = 0 ∨
    (2 ≤ plan.passIndex ∧ plan.passIndex ≤ maxPass ∧
      plan.passIndex * (plan.passIndex - 1) - 1 ≤ plan.degree))

def feasible (available : Finset ℕ) (maxPass : ℕ) (theta : ℕ → ℝ)
    (time : ℝ) (norm : ℕ → ℝ) (plan : Plan) : Prop :=
  admissible available maxPass plan ∧
    ∀ q ∈ requiredPowers plan.passIndex,
      time ^ q * norm q ≤ ((plan.scaling : ℝ) * theta plan.degree) ^ q

def optimal (available : Finset ℕ) (maxPass : ℕ) (theta : ℕ → ℝ)
    (time : ℝ) (norm : ℕ → ℝ) (plan : Plan) : Prop :=
  feasible available maxPass theta time norm plan ∧
    ∀ other, feasible available maxPass theta time norm other → planLE plan other

end SharedTaylor
