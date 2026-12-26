module

public import Mathlib

open scoped Classical

@[expose] public section

namespace SplitRecall

open scoped BigOperators

/-- Core tips followed by two named blocks per pair, each with a fixed tip order. -/
abbrev Leaf (r p h : ℕ) := Fin (p + 4) ⊕ ((Bool × Fin r) × Fin (2 ^ h))

abbrev Address (h : ℕ) := Σ d : Fin (h + 1), Fin (2 ^ d.val)

inductive Vertex (r p h : ℕ) where
  | spine : Fin (p + 2 * r + 2) → Vertex r p h
  | tip : Fin (p + 4) → Vertex r p h
  | marker : Bool × Fin r → Address h → Vertex r p h
  deriving DecidableEq, Fintype

def attachment {r p : ℕ} (j : Fin (p + 4)) : ℕ :=
  if j.val < 2 then 0 else if p + 2 ≤ j.val then p + 2 * r + 1
  else r + j.val - 1

def slotIndex {r p : ℕ} (slot : Bool × Fin r) : ℕ :=
  slot.2.val + 1 + if slot.1 then r + p else 0

/-- Edges are oriented away from the left endpoint. -/
def parentChild {r p h : ℕ} : Vertex r p h → Vertex r p h → Prop
  | .spine i, .spine j => i.val + 1 = j.val
  | .spine i, .tip j => i.val = attachment (r := r) j
  | .spine i, .marker slot addr => i.val = slotIndex (p := p) slot ∧ addr.1.val = 0
  | .marker slot addr, .marker next child =>
      slot = next ∧ addr.1.val + 1 = child.1.val ∧ addr.2.val = child.2.val / 2
  | _, _ => False

noncomputable def edges (r p h : ℕ) : Finset (Vertex r p h × Vertex r p h) := by
  classical
  exact Finset.univ.filter fun e => parentChild e.1 e.2

def root {r p h : ℕ} : Vertex r p h :=
  .spine ⟨0, by omega⟩

def namedVertex {r p h : ℕ} (bits : Fin r → Bool) : Leaf r p h → Vertex r p h
  | .inl tip => .tip tip
  | .inr ((name, pair), address) =>
      .marker (name != bits pair, pair) ⟨⟨h, by omega⟩, address⟩

noncomputable def awaySide {r p h : ℕ} (bits : Fin r → Bool)
    (e : Vertex r p h × Vertex r p h) : Finset (Leaf r p h) := by
  classical
  exact Finset.univ.filter fun a =>
    Relation.ReflTransGen (fun u v => parentChild u v ∧ (u, v) ≠ e)
      (root : Vertex r p h) (namedVertex bits a)

noncomputable def fullSplits {r p h : ℕ} (bits : Fin r → Bool) :
    Finset (Finset (Leaf r p h)) := by
  classical
  exact ((edges r p h).image (awaySide (p := p) (h := h) bits)).filter fun S =>
    2 ≤ S.card ∧ S.card + 2 ≤ Fintype.card (Leaf r p h)

noncomputable def centralSplit {r p h : ℕ} (bits : Fin r → Bool)
    (cut : Fin (p + 1)) : Finset (Leaf r p h) := by
  classical
  exact Finset.univ.filter fun a =>
    match a with
    | .inl tip => tip.val ≤ cut.val + 1
    | .inr ((name, pair), _) => name = bits pair

noncomputable def centralSplits {r p h : ℕ} (bits : Fin r → Bool) :
    Finset (Finset (Leaf r p h)) :=
  Finset.univ.image (centralSplit (h := h) bits)

def splitBudget (r p h : ℕ) : ℕ := 1 + p + 2 * r * 2 ^ h

def validLaw {A : Type*} [Fintype A] (w : A → ℝ) : Prop :=
  (∀ a, 0 ≤ w a) ∧ ∑ a, w a = 1

noncomputable def entropy {A : Type*} [Fintype A] (w : A → ℝ) : ℝ :=
  -∑ a, w a * Real.log (w a)

noncomputable def relEntropy {A : Type*} [Fintype A] (w v : A → ℝ) : ℝ :=
  ∑ a, w a * Real.log (w a / v a)

def supportedBy {A : Type*} (w v : A → ℝ) : Prop :=
  ∀ a, 0 < w a → 0 < v a

def stationary {A : Type*} [Fintype A] (pi : A → ℝ) (P : A → A → ℝ) : Prop :=
  (∀ x, validLaw (P x)) ∧ validLaw pi ∧ (∀ y, 0 < pi y) ∧
    (∀ y, ∑ x, pi x * P x y = pi y)

noncomputable def reversal {A : Type*} (pi : A → ℝ) (P : A → A → ℝ)
    (x y : A) : ℝ :=
  pi y * P y x / pi x

def contractsEntropy {A : Type*} [Fintype A] (pi : A → ℝ)
    (P : A → A → ℝ) (eta : ℝ) : Prop :=
  ∀ w : A → ℝ, validLaw w →
    relEntropy (fun y => ∑ x, w x * reversal pi P x y) pi ≤
      eta * relEntropy w pi

/-- Conditional composition of finite kernels. -/
noncomputable def mix {I A : Type*} [Fintype I] (u : I → ℝ) (K : I → A → ℝ)
    (a : A) : ℝ := ∑ i, u i * K i a

noncomputable def pairLaw {A B : Type*} (u : A → ℝ) (v : B → ℝ) (z : A × B) : ℝ :=
  u z.1 * v z.2

noncomputable def productLaw {I A : Type*} [Fintype I] (K : I → A → ℝ) (z : I → A) : ℝ :=
  ∏ i, K i (z i)

abbrev Block (A : Type*) (h : ℕ) := Fin (2 ^ h) → A
abbrev Slot (r : ℕ) := Bool × Fin r

def halves (A : Type*) (h : ℕ) : Block A (h+1) ≃ Block A h × Block A h :=
  let e : Fin (2^h) ⊕ Fin (2^h) ≃ Fin (2^(h+1)) :=
    finSumFinEquiv.trans (finCongr (by rw [pow_succ,mul_two]))
  (Equiv.arrowCongr e.symm (Equiv.refl A)).trans (Equiv.sumArrowEquivProdArrow _ _ _)

/-- Leaf law of a complete binary block conditional on its root. -/
noncomputable def blockLaw {A : Type*} [Fintype A] (P : A → A → ℝ) :
    (h : ℕ) → A → Block A h → ℝ
  | 0, x, y => if y = (fun _ => x) then 1 else 0
  | h+1, x, y =>
    let child := mix (P x) (blockLaw P h)
    pairLaw child child (halves A h y)

noncomputable def spineLaw {A : Type*} (pi : A → ℝ) (P : A → A → ℝ)
    (n : ℕ) (x : Fin (n+1) → A) : ℝ :=
  pi (x 0) * ∏ i : Fin n, P (x i.castSucc) (x i.succ)

def slot {r : ℕ} (p : ℕ) (bits : Fin r → Bool) (b : Slot r) :
    Fin (p + 2*r + 1 + 1) :=
  ⟨slotIndex (p := p) (b.1 != bits b.2,b.2), by
    simp only [slotIndex]; split <;> omega⟩

def anchor {p : ℕ} (r : ℕ) (a : Fin (p+4)) : Fin (p + 2*r + 1 + 1) :=
  ⟨attachment (r := r) a, by unfold attachment; split_ifs <;> omega⟩

def observed (A : Type*) (r p h : ℕ) :
    (Leaf r p h → A) ≃ (Fin (p+4) → A) × (Slot r → Block A h) :=
  (Equiv.sumArrowEquivProdArrow _ _ _).trans
    (Equiv.prodCongr (Equiv.refl _) (Equiv.curry _ _ _))

/-- Conditional on the spine, pendant leaves take one step, and each block
takes a stem step followed by the complete binary broadcast. -/
noncomputable def leafLaw {A : Type*} [Fintype A] {r p h : ℕ} (pi : A → ℝ)
    (P : A → A → ℝ) (bits : Fin r → Bool) (y : Leaf r p h → A) : ℝ :=
  mix (spineLaw pi P (p + 2*r + 1)) (fun c =>
    pairLaw (productLaw (fun a => P (c (anchor r a))))
      (productLaw (fun b => mix (P (c (slot p bits b))) (blockLaw P h)))) (observed A r p h y)

abbrev Alignment (A : Type*) (r p h length : ℕ) :=
  Fin length → Leaf r p h → A

noncomputable def alignmentLaw {A : Type*} [Fintype A] {r p h length : ℕ}
    (pi : A → ℝ) (P : A → A → ℝ) (bits : Fin r → Bool)
    (x : Alignment A r p h length) : ℝ :=
  ∏ i, leafLaw pi P bits (x i)

structure Estimator (A : Type*) [Fintype A] (r p h length : ℕ)
    (O : Type*) [Fintype O] where
  law : Alignment A r p h length → O → ℝ
  law_valid : ∀ x, validLaw (law x)
  report : O → Finset (Finset (Leaf r p h))
  budget : ∀ o, (report o).card ≤ splitBudget r p h

noncomputable def success {A O : Type*} [Fintype A] [Fintype O] {r p h length : ℕ}
    (pi : A → ℝ) (P : A → A → ℝ) (rho : ℝ)
    (E : Estimator A r p h length O) (bits : Fin r → Bool) : ℝ := by
  classical
  exact ∑ x, alignmentLaw pi P bits x *
    ∑ o, if rho * splitBudget r p h ≤ (E.report o ∩ fullSplits bits).card
      then E.law x o else 0

noncomputable def uniformBit (_ : Bool) : ℝ := 1 / 2

noncomputable def cfn (theta : ℝ) (x y : Bool) : ℝ :=
  if x = y then (1 + theta) / 2 else (1 - theta) / 2

noncomputable def equalInput {A : Type*} [DecidableEq A]
    (pi : A → ℝ) (theta : ℝ) (x y : A) : ℝ :=
  (if x = y then theta else 0) + (1 - theta) * pi y

noncomputable def sign (bit : Bool) : ℝ := if bit then 1 else -1

noncomputable def markerScore {r p h : ℕ} (j : Fin r)
    (y : Leaf r p h → Bool) : ℝ :=
  sign (y (.inl ⟨0, by omega⟩)) *
    ∑ address : Fin (2 ^ h), sign (y (.inr ((false, j), address)))

/-- Full binary unrooted topologies as their oriented compatible internal splits. -/
def binarySplitEncoding (n : ℕ) (anchor : Fin n)
    (splits : Finset (Finset (Fin n))) : Prop :=
  splits.card = n - 3 ∧
    (∀ A ∈ splits, anchor ∈ A ∧ 2 ≤ A.card ∧ A.card + 2 ≤ n) ∧
    (∀ A ∈ splits, ∀ B ∈ splits, A ⊆ B ∨ B ⊆ A ∨ A ∪ B = Finset.univ)

def oddProduct (m : ℕ) : ℕ :=
  ∏ j ∈ Finset.range (m + 1), (2 * j + 1)

end SplitRecall
