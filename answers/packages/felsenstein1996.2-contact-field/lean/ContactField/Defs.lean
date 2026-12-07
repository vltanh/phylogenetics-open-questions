module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace ContactField

-- BEGIN SHARED DEFINITIONS

variable {V H : Type} [DecidableEq V]

structure Factor (V H : Type) where
  scope : Finset V
  value : (V → H) → ℝ

def Factor.respectsScope (f : Factor V H) : Prop :=
  ∀ x y, (∀ i ∈ f.scope, x i = y i) → f.value x = f.value y

noncomputable def factorProduct (factors : List (Factor V H)) (z : V → H) : ℝ :=
  (factors.map fun f => f.value z).prod

noncomputable def partition [Fintype V] [Fintype H]
    (factors : List (Factor V H)) : ℝ :=
  ∑ z : V → H, factorProduct factors z

def bucket (i : V) (factors : List (Factor V H)) : List (Factor V H) :=
  factors.filter (fun f => decide (i ∈ f.scope))

def jointScope (i : V) (factors : List (Factor V H)) : Finset V :=
  (bucket i factors).foldl (fun scope f => scope ∪ f.scope) {i}

noncomputable def replacement [Fintype H] (i : V)
    (factors : List (Factor V H)) : Factor V H :=
  ⟨(jointScope i factors).erase i,
    fun z => ∑ h : H, factorProduct (bucket i factors) (Function.update z i h)⟩

noncomputable def eliminate [Fintype H] (i : V)
    (factors : List (Factor V H)) : List (Factor V H) :=
  replacement i factors :: factors.filter (fun f => decide (i ∉ f.scope))

noncomputable def eliminationTrace [Fintype H] :
    List V → List (Factor V H) → List (ℕ × ℕ)
  | [], _ => []
  | i :: rest, factors =>
      ((bucket i factors).length, (jointScope i factors).card) ::
        eliminationTrace rest (eliminate i factors)

noncomputable def finish [Fintype H] :
    List V → List (Factor V H) → List (Factor V H)
  | [], factors => factors
  | i :: rest, factors => finish rest (eliminate i factors)

def completeOrder [Fintype V] (order : List V) : Prop :=
  order.Nodup ∧ order.toFinset = Finset.univ

def replacementCost (stateCount : ℕ) (trace : List (ℕ × ℕ)) : ℕ :=
  (trace.map fun step => (step.1 + 1) * stateCount ^ step.2).sum

structure Model (n : ℕ) (H : Type) where
  initial : H → ℝ
  transition : Fin n → H → H → ℝ
  contacts : Finset (Fin (n + 1) × Fin (n + 1))
  potential : (Fin (n + 1) × Fin (n + 1)) → H → H → ℝ
  emission : Fin (n + 1) → H → ℝ

def Model.valid [Fintype H] {n : ℕ} (m : Model n H) : Prop :=
  (∀ h, 0 ≤ m.initial h) ∧ (∑ h : H, m.initial h) = 1 ∧
  (∀ i h h', 0 ≤ m.transition i h h') ∧
  (∀ i h, (∑ h' : H, m.transition i h h') = 1) ∧
  (∀ e ∈ m.contacts, e.1 < e.2 ∧ ∀ h h', 0 < m.potential e h h') ∧
  (∀ i h, 0 ≤ m.emission i h ∧ m.emission i h ≤ 1)

noncomputable def Model.chainWeight {n : ℕ} (m : Model n H)
    (z : Fin (n + 1) → H) : ℝ :=
  m.initial (z 0) * ∏ i : Fin n, m.transition i (z i.castSucc) (z i.succ)

noncomputable def Model.weight {n : ℕ} (m : Model n H)
    (z : Fin (n + 1) → H) : ℝ :=
  m.chainWeight z * ∏ e ∈ m.contacts, m.potential e (z e.1) (z e.2)

noncomputable def Model.normalizer [Fintype H] {n : ℕ} (m : Model n H) : ℝ :=
  ∑ z : Fin (n + 1) → H, m.weight z

noncomputable def Model.evidence [Fintype H] {n : ℕ} (m : Model n H) : ℝ :=
  ∑ z : Fin (n + 1) → H, m.weight z * ∏ i, m.emission i (z i)

noncomputable def Model.forwardEntry [Fintype H] {n : ℕ}
    (m : Model n H) : ℕ → H → ℝ
  | 0, h => m.initial h * m.emission 0 h
  | i + 1, h => if hi : i < n then
      m.emission (⟨i, hi⟩ : Fin n).succ h *
        ∑ x : H, Model.forwardEntry m i x * m.transition ⟨i, hi⟩ x h
    else 0

noncomputable def Model.forwardLikelihood [Fintype H] {n : ℕ} (m : Model n H) : ℝ :=
  ∑ h : H, m.forwardEntry n h

noncomputable def Model.hiddenPrior [Fintype H] {n : ℕ} (m : Model n H)
    (z : Fin (n + 1) → H) : ℝ :=
  m.weight z / m.normalizer

noncomputable def Model.likelihood [Fintype H] {n : ℕ} (m : Model n H) : ℝ :=
  ∑ z : Fin (n + 1) → H, m.hiddenPrior z * ∏ i, m.emission i (z i)

noncomputable def Model.priorFactors {n : ℕ} (m : Model n H) :
    List (Factor (Fin (n + 1)) H) :=
  ⟨{0}, fun z => m.initial (z 0)⟩ ::
    (List.ofFn (fun i : Fin n => (⟨{i.castSucc, i.succ},
      fun z => m.transition i (z i.castSucc) (z i.succ)⟩ :
        Factor (Fin (n + 1)) H))) ++
    m.contacts.toList.map (fun e => ⟨{e.1, e.2},
      fun z => m.potential e (z e.1) (z e.2)⟩)

noncomputable def Model.dataFactors {n : ℕ} (m : Model n H) :
    List (Factor (Fin (n + 1)) H) :=
  m.priorFactors ++ List.ofFn (fun i : Fin (n + 1) =>
    ⟨{i}, fun z => m.emission i (z i)⟩)

def orderedContacts {n : ℕ} (contacts : Finset (Fin n × Fin n)) : Prop :=
  ∀ e ∈ contacts, e.1 < e.2

def noncrossing {n : ℕ} (contacts : Finset (Fin n × Fin n)) : Prop :=
  ∀ i j k l : Fin n, i < j → j < k → k < l →
    (i, k) ∈ contacts → (j, l) ∉ contacts

def interactionGraph {n : ℕ} (contacts : Finset (Fin n × Fin n)) :
    Fin n → Fin n → Bool :=
  fun i j => decide
    (i.val + 1 = j.val ∨ j.val + 1 = i.val ∨ (i, j) ∈ contacts ∨ (j, i) ∈ contacts)

def fillAndDelete (adjacent : V → V → Bool) (i : V) : V → V → Bool :=
  fun j k => if j = i ∨ k = i ∨ j = k then false
    else adjacent j k || (adjacent j i && adjacent i k)

def inducedWidth [Fintype V] (adjacent : V → V → Bool) : List V → ℕ
  | [] => 0
  | i :: rest =>
      max (Finset.univ.filter (fun j => adjacent i j = true)).card
        (inducedWidth (fillAndDelete adjacent i) rest)

noncomputable def equalInputKernel (u : ℝ) (i j : Fin 20) : ℝ :=
  (if i = j then u else 0) + (1 - u) / 20

noncomputable def pairTipEmission (u : ℝ) (i j : Fin 20) : ℝ :=
  ∑ a : Fin 20, (1 / 20 : ℝ) * equalInputKernel u a i * equalInputKernel u a j

noncomputable def contactPenalty (siteCount : ℕ) : ℝ :=
  1 / (2 : ℝ) ^ (siteCount + 3)

noncomputable def slowKernelGap (siteCount : ℕ) : ℝ :=
  1 / (2 : ℝ) ^ (12 * siteCount + 3)

noncomputable def reductionModel {n : ℕ}
    (contacts : Finset (Fin (n + 1) × Fin (n + 1))) : Model n Bool where
  initial := fun _ => 1 / 2
  transition := fun _ _ _ => 1 / 2
  contacts := contacts
  potential := fun _ left right => if left && right then contactPenalty (n + 1) else 1
  emission := fun _ slow => pairTipEmission (if slow then 1 - slowKernelGap (n + 1)
    else 1 / 2) 0 1

noncomputable def independentSetCount {n : ℕ} (contacts : Finset (Fin n × Fin n)) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin n → Bool)).filter
    (fun z => ∀ e ∈ contacts, ¬ (z e.1 = true ∧ z e.2 = true))).card

noncomputable def decodeValue {n : ℕ}
    (contacts : Finset (Fin (n + 1) × Fin (n + 1))) : ℝ :=
  (3 / 1600 : ℝ) ^ (n + 1) / (reductionModel contacts).likelihood

def likelihoodBitBound (siteCount contactCount : ℕ) : ℕ :=
  24 * siteCount ^ 2 + 27 * siteCount + (siteCount + 3) * contactCount + 1

-- END SHARED DEFINITIONS

end ContactField
