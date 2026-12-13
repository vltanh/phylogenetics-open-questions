module

public import Mathlib

noncomputable section

@[expose] public section

namespace MixtureRegions

/-- Both cherries are sorted, and the cherry with least first leaf is first. -/
structure Topology where
  a : Fin 5
  b : Fin 5
  c : Fin 5
  d : Fin 5
  ab : a < b
  cd : c < d
  ac : a < c
  bc : b ≠ c
  bd : b ≠ d

def A : Topology where
  a := 0
  b := 1
  c := 3
  d := 4
  ab := by decide
  cd := by decide
  ac := by decide
  bc := by decide
  bd := by decide

def B : Topology where
  a := 0
  b := 4
  c := 1
  d := 3
  ab := by decide
  cd := by decide
  ac := by decide
  bc := by decide
  bd := by decide

def C : Topology where
  a := 0
  b := 3
  c := 1
  d := 4
  ab := by decide
  cd := by decide
  ac := by decide
  bc := by decide
  bd := by decide

abbrev Pattern := Finset (Fin 4)
abbrev Rates := Fin 7 → ℝ
abbrev Distribution := Pattern → ℝ

def edgeSide (T : Topology) (e : Fin 7) : Finset (Fin 5) :=
  if h : e.val < 5 then {⟨e.val, h⟩}
  else if e.val = 5 then {T.a, T.b}
  else {T.c, T.d}

def relativeMask (S : Finset (Fin 5)) : Pattern :=
  Finset.univ.filter fun i : Fin 4 => (⟨i.val, lt_trans i.isLt (by decide : (4 : ℕ) < 5)⟩ : Fin 5) ∈ S ↔ (4 : Fin 5) ∉ S

noncomputable def classOfFlips (T : Topology) (flipped : Finset (Fin 7)) : Pattern := by
  classical
  exact Finset.univ.filter fun i : Fin 4 =>
    Odd ((flipped.filter fun e => i ∈ relativeMask (edgeSide T e)).card)

noncomputable def probability (T : Topology) (q : Rates) : Distribution := by
  classical
  exact fun s => ∑ E : Finset (Fin 7),
    if classOfFlips T E = s then ∏ e : Fin 7, if e ∈ E then q e else 1 - q e
    else 0

noncomputable def fourier (T : Topology) (q : Rates) (s : Pattern) : ℝ := by
  classical
  exact (1/16 : ℝ) * ∑ j : Pattern, (-1 : ℝ) ^ (s ∩ j).card *
    ∏ e : Fin 7, if Odd ((j ∩ relativeMask (edgeSide T e)).card) then 1 - 2*q e else 1

noncomputable def mixingLaw (a b : Rates) : Distribution :=
  fun s => (probability A a s + probability B b s) / 2

def FullSupport (D : Distribution) : Prop := ∀ s, 0 < D s

def Cube (q : Rates) : Prop := ∀ e, 0 ≤ q e ∧ q e ≤ 1/2

def SumsToOne (D : Distribution) : Prop := ∑ s, D s = 1

/-- Called only at positive class probabilities. Zero makes an off-tree
likelihood negative infinity, represented by excluding it from the score comparison. -/
noncomputable def ell (D : Distribution) (T : Topology) (q : Rates) : ℝ :=
  ∑ s, D s * Real.log (probability T q s)

def High (D : Distribution) (T : Topology) (lo : ℝ) : Prop :=
  ∃ q : Rates, Cube q ∧ FullSupport (probability T q) ∧ lo < ell D T q

def Upper (D : Distribution) (T : Topology) (hi : ℝ) : Prop :=
  ∀ q : Rates, Cube q → FullSupport (probability T q) → ell D T q ≤ hi

def BothBeat (D : Distribution) : Prop :=
  ∃ k : ℝ, High D A k ∧ High D B k ∧
    ∀ T : Topology, T ≠ A → T ≠ B → Upper D T k

def ThirdBeats (D : Distribution) : Prop :=
  ∃ k : ℝ, High D C k ∧ Upper D A k ∧ Upper D B k

def Near (ε : ℝ) (reference target : Rates) : Prop :=
  ∀ e, |target e - reference e| < ε * reference e

def peakCenter : Rates := ![1/100, 1/100, 1/100, 1/100, 1/100, 1/10, 1/10]
def excludedA : Rates := ![25/1000, 475/1000, 49/100, 25/1000, 475/1000, 5/1000, 5/1000]
def excludedB : Rates := ![475/1000, 25/1000, 49/100, 475/1000, 25/1000, 5/1000, 5/1000]

noncomputable def ScoreProduct (k : Pattern → ℕ) (T : Topology) (q : Rates) : ℝ :=
  ∏ s, probability T q s ^ k s

def PolynomialSeparator (k : Pattern → ℕ) : Prop :=
  ∃ z : ℝ, (∃ q : Rates, Cube q ∧ z < ScoreProduct k A q) ∧
    (∃ q : Rates, Cube q ∧ z < ScoreProduct k B q) ∧
    ∀ (T : Topology), T ≠ A → T ≠ B →
      ∀ q : Rates, Cube q → ScoreProduct k T q < z

end MixtureRegions
