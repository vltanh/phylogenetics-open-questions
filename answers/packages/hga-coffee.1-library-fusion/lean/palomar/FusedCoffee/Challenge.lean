import Mathlib

set_option autoImplicit false

namespace FusedCoffeeChallenge

open scoped BigOperators

structure Atom (α : Type*) where
  mass : ℚ
  matches : Finset α

def Mass {α : Type*} (A : List (Atom α)) : ℚ :=
  (A.map Atom.mass).sum

def Marginal {α : Type*} [DecidableEq α] (A : List (Atom α)) (p : α) : ℚ :=
  (A.map (fun s => if p ∈ s.matches then s.mass else 0)).sum / Mass A

structure Triple where
  g : ℚ
  l : ℚ
  d : ℚ

def Triple.add (x y : Triple) : Triple := ⟨x.g + y.g, x.l + y.l, x.d + y.d⟩

def Triple.save (x y : Triple) : Triple := ⟨x.g + y.g, x.l + y.l, x.d - y.d⟩

def Triple.mix (θ : ℚ) (x : Triple) : ℚ := (1 - θ) * x.g + θ * x.l

def Triple.ratio (θ : ℚ) (x : Triple) : ℚ := x.mix θ / x.d

def Triple.dominates (x y : Triple) : Prop := y.g ≤ x.g ∧ y.l ≤ x.l ∧ y.d ≤ x.d

abbrev Column (n : ℕ) := Fin n → ℕ
abbrev PairWeight (n : ℕ) := Fin n → Fin n → ℚ
abbrev Library (n : ℕ) := Fin n → ℕ → Fin n → ℕ → ℚ

def mergeColumn {n : ℕ} (a b : Column n) : Column n :=
  fun i => if a i = 0 then b i else a i

def DisjointColumns {n : ℕ} (a b : Column n) : Prop :=
  ∀ i, a i = 0 ∨ b i = 0

def Support {n : ℕ} (w : PairWeight n) (p : Library n) (c : Column n) : ℚ :=
  ∑ i, ∑ j, if i < j ∧ c i ≠ 0 ∧ c j ≠ 0 then w i j * p i (c i) j (c j) else 0

def Length {n : ℕ} (w : PairWeight n) (c : Column n) : ℚ :=
  ∑ i, ∑ j, if i < j ∧ (c i ≠ 0 ∨ c j ≠ 0) then w i j else 0

abbrev Cross {n : ℕ} (a b : Column n) (i j : Fin n) : Prop :=
  (a i ≠ 0 ∧ b j ≠ 0) ∨ (b i ≠ 0 ∧ a j ≠ 0)

def CrossSupport {n : ℕ} (w : PairWeight n) (p : Library n) (a b : Column n) : ℚ :=
  ∑ i, ∑ j, if i < j ∧ Cross a b i j then
    w i j * p i (mergeColumn a b i) j (mergeColumn a b j) else 0

def Saving {n : ℕ} (w : PairWeight n) (a b : Column n) : ℚ :=
  ∑ i, ∑ j, if i < j ∧ Cross a b i j then w i j else 0

def MatchGain {n : ℕ} (w : PairWeight n) (p q : Library n) (a b : Column n) : Triple :=
  ⟨CrossSupport w p a b, CrossSupport w q a b, Saving w a b⟩

def ColumnScore {n : ℕ} (w : PairWeight n) (p q : Library n) (a : Column n) : Triple :=
  ⟨Support w p a, Support w q a, Length w a⟩

def Total {α : Type*} (score : α → Triple) (xs : List α) : Triple :=
  xs.foldl (fun t a => t.add (score a)) ⟨0, 0, 0⟩

def Slack (θ r : ℚ) (base delta : Triple) : ℚ :=
  base.mix θ - r * base.d + delta.mix θ + r * delta.d

abbrev Cell := ℕ × ℕ

def Increasing (C : Finset Cell) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y →
    (x.1 < y.1 ∧ x.2 < y.2) ∨ (y.1 < x.1 ∧ y.2 < x.2)

def InGrid (n m : ℕ) (C : Finset Cell) : Prop :=
  ∀ p ∈ C, 1 ≤ p.1 ∧ p.1 ≤ n ∧ 1 ≤ p.2 ∧ p.2 ≤ m

def Slot (i : ℕ) (right : Bool) : Cell :=
  (i, 2 * i - 1 + if right then 1 else 0)

def Selected (n : ℕ) (C : Finset Cell) (right : Bool) : Finset ℕ :=
  (Finset.Icc 1 n).filter fun i => Slot i right ∈ C

def PartitionScore (n Cmax : ℕ) (weights : ℕ → ℕ) (C : Finset Cell) (right : Bool) : ℚ :=
  (∑ i ∈ Selected n C right, (weights i : ℚ)) / ((Cmax : ℚ) * (3 * (n : ℚ) - C.card))


open scoped BigOperators

theorem normalization_mass_split {α : Type*} [DecidableEq α] (A B : List (Atom α))
    (atom : Atom α) (a b : ℚ) (split : a + b = atom.mass) (p : α) :
    Marginal (A ++ [atom] ++ B) p =
      Marginal (A ++ [⟨a, atom.matches⟩, ⟨b, atom.matches⟩] ++ B) p := by
  sorry

theorem competing_support {α : Type*} [DecidableEq α] (A : List (Atom α))
    (mass : 0 < Mass A) (nonnegative : ∀ a ∈ A, 0 ≤ a.mass)
    (p q : α) (exclusion : ∀ a ∈ A, ¬(p ∈ a.matches ∧ q ∈ a.matches)) :
    Marginal A p + Marginal A q ≤ 1 := by
  sorry

theorem merge_score {n : ℕ} (w : PairWeight n) (p q : Library n)
    (a b : Column n) (h : DisjointColumns a b) :
    ColumnScore w p q (mergeColumn a b) =
      ((ColumnScore w p q a).add (ColumnScore w p q b)).save (MatchGain w p q a b) := by
  sorry

theorem window_components {n : ℕ} (w : PairWeight n) (p q : Library n)
    (unchanged : List (Column n)) (matched : List (Column n × Column n))
    (disj : ∀ xy ∈ matched, DisjointColumns xy.1 xy.2) :
    Total (ColumnScore w p q) (unchanged ++ matched.map (fun s => mergeColumn s.1 s.2)) =
      (Total (ColumnScore w p q) (unchanged ++ matched.flatMap (fun s => [s.1, s.2]))).save
        (Total (fun s : Column n × Column n => MatchGain w p q s.1 s.2) matched) := by
  sorry

theorem parametric_slack (base delta : Triple) (θ r : ℚ)
    (positive : 0 < base.d - delta.d) :
    r ≤ (base.save delta).ratio θ ↔ 0 ≤ Slack θ r base delta := by
  sorry

theorem rational_separation (a b d e B : ℕ)
    (hd : 0 < d) (he : 0 < e) (dB : d ≤ B) (eB : e ≤ B)
    (lt : (a : ℚ) / d < (b : ℚ) / e) :
    1 / ((B : ℚ) ^ 2) ≤ (b : ℚ) / e - (a : ℚ) / d := by
  sorry

theorem interval_certificate (x y : Triple) (l r : ℚ) (hle : l ≤ r) :
    ((∀ θ, l ≤ θ → θ ≤ r → y.ratio θ ≤ x.ratio θ) ↔
      (y.ratio l ≤ x.ratio l ∧ y.ratio r ≤ x.ratio r)) ∧
    (∀ θ, l ≤ θ → θ ≤ r → min (x.ratio l) (x.ratio r) ≤ x.ratio θ) := by
  sorry

theorem pareto_completion (base x y z : Triple) (θ : ℚ)
    (lo : 0 ≤ θ) (hi : θ ≤ 1) (dom : x.dominates y)
    (gp : 0 ≤ (base.save (y.add z)).mix θ) (pos : 0 < base.d - x.d - z.d) :
    (base.save (y.add z)).ratio θ ≤ (base.save (x.add z)).ratio θ := by
  sorry

theorem partition_equivalence (n Cmax : ℕ) (weights : ℕ → ℕ) (nn : 0 < n)
    (bounds : ∀ i ∈ Finset.Icc 1 n, 0 < weights i ∧ weights i ≤ Cmax) :
    let T := ∑ i ∈ Finset.Icc 1 n, weights i
    let threshold := (T : ℚ) / (4 * (n : ℚ) * Cmax)
    (∃ C, Increasing C ∧ InGrid n (2 * n) C ∧
      threshold ≤ min (PartitionScore n Cmax weights C false) (PartitionScore n Cmax weights C true)) ↔
      ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 n ∧ 2 * (∑ i ∈ S, weights i) = T := by
  sorry

end FusedCoffeeChallenge
