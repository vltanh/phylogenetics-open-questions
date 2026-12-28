module

public import DSelection.Defs

@[expose] public section
noncomputable section
namespace DSelection

def Law {S : Type*} [Fintype S] (p : S → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

def avg {S : Type*} [Fintype S] (p f : S → ℝ) : ℝ := ∑ x, p x * f x

def covar {S : Type*} [Fintype S] (p f g : S → ℝ) : ℝ :=
  avg p (fun x => f x * g x) - avg p f * avg p g

def reweight {S : Type*} [Fintype S] (p w : S → ℝ) (x : S) : ℝ :=
  p x * w x / avg p w

structure Stage (S : Type*) where
  base : S → S → ℝ
  fitness : S → S → ℝ

def Stage.valid {S : Type*} [Fintype S] (s : Stage S) : Prop :=
  ∀ x, Law (s.base x) ∧ (∀ y, 0 ≤ s.fitness x y) ∧ 0 < avg (s.base x) (s.fitness x)

def Stage.row {S : Type*} [Fintype S] (s : Stage S) (on : Bool) (x : S) : S → ℝ :=
  if on then reweight (s.base x) (s.fitness x) else s.base x

def value {S : Type*} [Fintype S] (on : Bool) : List (Stage S) → (S → ℝ) → S → ℝ
  | [], f, x => f x
  | s :: ss, f, x => avg (s.row on x) (value on ss f)

def response {S : Type*} [Fintype S] : List (Stage S) → (S → ℝ) → S → ℝ
  | [], _, _ => 0
  | s :: ss, f, x =>
      covar (s.base x) (s.fitness x) (value false ss f) / avg (s.base x) (s.fitness x) +
      avg (s.row true x) (response ss f)

def ratio {S : Type*} [Fintype S] (on : Bool) (ss : List (Stage S))
    (u v : S → ℝ) (x : S) : ℝ :=
  value on ss u x / value on ss v x

def observed (c : PatternCounts) : ℝ := if c.1 + c.2 = 0 then 0 else 1

def report (f : ℝ → ℝ) (c : PatternCounts) : ℝ := observed c * f (ratioPayoff c)

def conditional {S : Type*} [Fintype S] (p : S → ℝ) (C : S → PatternCounts)
    (f : ℝ → ℝ) : ℝ := avg p (report f ∘ C) / avg p (observed ∘ C)

def tally {I : Type*} [Fintype I] (x y z : I → Bool) : ℕ :=
  ∑ i, if x i = false ∧ y i = true ∧ z i = true then 1 else 0

def patterns {I : Type*} [Fintype I] (x y z : I → Bool) : PatternCounts :=
  (tally x y z, tally y x z)

def alleleOrder {I : Type*} (x y : I → Bool) : Prop := ∀ i, x i = true → y i = true

def paired {H : Type*} [Fintype H] (p q : H → ℝ) (f : H → H → ℝ) : ℝ :=
  avg p fun x => avg q (f x)

def diploidMarginal {H : Type*} [Fintype H] (p : H → ℝ) (W : H → H → ℝ) (y : H) : ℝ :=
  (∑ t, p y * p t * W y t) / paired p p W

def Increasing {S : Type*} (R : S → S → Prop) (w : S → ℝ) : Prop :=
  ∀ x y, R x y → w x ≤ w y

def CutPolicy {S : Type*} (R : S → S → S → Prop) (s : Stage S) : Prop :=
  ∀ x, Increasing (R x) (s.fitness x) ∧ ∀ y, s.fitness x y = 0 ∨ s.fitness x y = 1

def upgrades {S : Type*} [Fintype S] (R : S → S → S → Prop) (s : Stage S) : Prop :=
  s.valid ∧ ∀ x, Increasing (R x) (s.fitness x)

def cutVersion {S : Type*} [Fintype S] (R : S → S → S → Prop)
    (original : List (Stage S)) (candidate : List (Stage S)) : Prop :=
  candidate.map Stage.base = original.map Stage.base ∧
    ∀ s ∈ candidate, s.valid ∧ CutPolicy R s

end DSelection
