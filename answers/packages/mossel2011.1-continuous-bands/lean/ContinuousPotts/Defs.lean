import Mathlib

open scoped BigOperators

noncomputable section

namespace ContinuousPotts

def channel (q : ℕ) (fidelity : ℝ) (i j : Fin q) : ℝ :=
  (if i = j then fidelity else 0) + (1 - fidelity) / (q : ℝ)

def stochastic {X Y : Type} [Fintype Y] (K : X → Y → ℝ) : Prop :=
  (∀ x y, 0 ≤ K x y) ∧ ∀ x, ∑ y, K x y = 1

def jointPMF {q : ℕ} {Y : Type} [Fintype Y] (P : Fin q → Y → ℝ) : Prop :=
  (∀ i y, 0 ≤ P i y) ∧ ∑ i, ∑ y, P i y = 1

def callSuccess {q : ℕ} {Y : Type} [Fintype Y]
    (P : Fin q → Y → ℝ) (D : Y → Fin q → ℝ) : ℝ :=
  ∑ i, ∑ y, P i y * D y i

def jointTV {q : ℕ} {Y : Type} [Fintype Y] (P Q : Fin q → Y → ℝ) : ℝ :=
  (∑ i, ∑ y, |P i y-Q i y|) / 2

def centered (q : ℕ) (u : ℝ) : ℝ := ((q : ℝ)*u-1)/((q : ℝ)-1)

def matchMean (q : ℕ) (eta d : ℝ) : ℝ :=
  (1 + ((q : ℝ)-1) * eta^2 * Real.exp (-d))/(q : ℝ)

abbrev Address (b h : ℕ) := (ℓ : Fin (h+1)) × (Fin ℓ → Fin b)
abbrev Leaf (b h : ℕ) := Fin h → Fin b
abbrev Pattern (b h q : ℕ) := Leaf b h → Fin q

def root (b h : ℕ) : Address b h :=
  ⟨⟨0, Nat.zero_lt_succ h⟩, fun a => Fin.elim0 a⟩

def parentPrefix {b h : ℕ} (v : Address b h) : Address b h :=
  ⟨⟨v.1.val - 1, by omega⟩, fun a => v.2 ⟨a.val, lt_of_lt_of_le a.isLt (Nat.sub_le _ _)⟩⟩

def leafAddress {b h : ℕ} (a : Leaf b h) : Address b h :=
  ⟨⟨h, Nat.lt_succ_self h⟩, a⟩

def «prefix» {b h : ℕ} (j : Fin h) (a : Leaf b h) : Address b h :=
  ⟨⟨j.val+1, by omega⟩, fun i => a ⟨i.val, by omega⟩⟩

def conditionalLeafLaw {b h q : ℕ} (fidelity : Address b h → ℝ)
    (labels : Equiv.Perm (Leaf b h)) (i : Fin q) (y : Pattern b h q) : ℝ := by
  classical
  exact ∑ x : Address b h → Fin q,
    if x (root b h) = i ∧ (∀ a, x (leafAddress (labels a)) = y a) then
      ∏ v ∈ Finset.univ.erase (root b h),
        channel q (fidelity v) (x (parentPrefix v)) (x v)
    else 0

def homogeneousSuccess (b h q : ℕ) (g : ℝ) : ℝ :=
  (∑ y : Pattern b h q,
    sSup (Set.range fun i =>
      conditionalLeafLaw (fun _ => Real.exp (-g)) (Equiv.refl _) i y))/(q : ℝ)

structure Profile (h B : ℕ) where
  band : Fin h → Fin B
  coeff : Fin h → ℝ
  ordered : Monotone band
  usesEveryBand : Function.Surjective band

def deepestIndex {h B : ℕ} (p : Profile h B) (j : Fin B) : ℕ :=
  (Finset.univ.filter fun d => p.band d = j).sup Fin.val

def depthFidelity {b h B : ℕ} (p : Profile h B) (s : Fin B → ℝ)
    (v : Address b h) : ℝ :=
  if hv : 0 < v.1.val then
    let d : Fin h := ⟨v.1.val-1, by omega⟩
    Real.exp (-p.coeff d * s (p.band d))
  else 1

def rootLeafJoint {b h q B : ℕ} (p : Profile h B) (s : Fin B → ℝ)
    (labels : Equiv.Perm (Leaf b h)) (i : Fin q) (y : Pattern b h q) : ℝ :=
  conditionalLeafLaw (depthFidelity p s) labels i y / (q : ℝ)

def patternLaw {b h q B : ℕ} (p : Profile h B) (s : Fin B → ℝ)
    (labels : Equiv.Perm (Leaf b h)) (y : Pattern b h q) : ℝ :=
  ∑ i : Fin q, rootLeafJoint p s labels i y

def unitLeafMetric {b h : ℕ} (labels : Equiv.Perm (Leaf b h))
    (i j : Leaf b h) : ℕ := by
  classical
  exact ∑ d : Fin h, if «prefix» d (labels i) = «prefix» d (labels j) then 0 else 2

def profileCost {h B : ℕ} (b : ℕ) (p : Profile h B)
    (s u : Fin B → ℝ) : ℝ :=
  ∑ d : Fin h, (b : ℝ)^(d.val+1) * (s (p.band d)-u (p.band d))^2

end ContinuousPotts
