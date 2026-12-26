import Mathlib

-- BEGIN SHARED DEFINITIONS
noncomputable section

namespace EqualInputContractions

@[ext] structure Mass where
  A : ℝ
  B : ℝ
  C : ℝ
  D : ℝ
  E : ℝ

def Good (m : Mass) : Prop :=
  0 < m.A ∧ 0 < m.B ∧ 0 < m.C ∧ 0 < m.D ∧ 0 < m.E ∧
  m.A + m.B + m.C + m.D + m.E = 1 ∧ m.A * (m.B + m.C) < m.E * m.D

def starMass (a b c : ℝ) : Mass :=
  ⟨a*b*(1-c), a*c*(1-b), b*c*(1-a), a*b*c,
    1-a*b-a*c-b*c+2*a*b*c⟩

def law {S : Type*} [DecidableEq S] (π : S → ℝ) (m : Mass) (i j k : S) : ℝ :=
  m.A * (if i = j then π i * π k else 0) +
  m.B * (if i = k then π i * π j else 0) +
  m.C * (if j = k then π i * π j else 0) +
  m.D * (if i = j ∧ j = k then π i else 0) +
  m.E * (π i * π j * π k)

def starLaw {S : Type*} [DecidableEq S] (π : S → ℝ) (a b c : ℝ) : S → S → S → ℝ :=
  law π (starMass a b c)

@[ext] structure Mix where
  wt : ℝ
  x : ℝ
  y : ℝ
  z : ℝ
  w : ℝ

def Interior (p : Mix) : Prop :=
  p.wt ∈ Set.Ioo 0 1 ∧ p.x ∈ Set.Ioo 0 1 ∧ p.y ∈ Set.Ioo 0 1 ∧
    p.z ∈ Set.Ioo 0 1 ∧ p.w ∈ Set.Ioo 0 1

def mixMass (p : Mix) : Mass :=
  ⟨p.wt*p.x*(1-p.y)+(1-p.wt)*p.z*(1-p.w),
   p.wt*(1-p.x)*p.y, (1-p.wt)*(1-p.z)*p.w,
   p.wt*p.x*p.y+(1-p.wt)*p.z*p.w,
   p.wt*(1-p.x)*(1-p.y)+(1-p.wt)*(1-p.z)*(1-p.w)⟩

def mixLaw {S : Type*} [DecidableEq S] (π : S → ℝ) (p : Mix) (i j k : S) : ℝ :=
  p.wt * starLaw π 1 p.x p.y i j k +
    (1-p.wt) * starLaw π p.z 1 p.w i j k

def extractU (p : Mix) : ℝ := p.wt*p.x*p.y
def extractAlpha (p : Mix) : ℝ := p.wt*p.x*(1-p.y)

def Split (m : Mass) (u α : ℝ) : Prop :=
  0 < u ∧ u < m.D ∧ 0 < α ∧ α < m.A ∧
    m.E = α*m.B/u + (m.A-α)*m.C/(m.D-u)

def Admissible (m : Mass) (u : ℝ) : Prop :=
  (0 < u ∧ u < m.A*m.B/m.E) ∨
    (m.D-m.A*m.C/m.E < u ∧ u < m.D)

def splitAlpha (m : Mass) (u : ℝ) : ℝ :=
  u*(m.E*(m.D-u)-m.A*m.C)/(m.B*(m.D-u)-m.C*u)

def reconstruct (m : Mass) (u α : ℝ) : Mix :=
  ⟨(u+α)*(u+m.B)/u,
   u/(u+m.B), u/(u+α),
   (m.D-u)/(m.D-u+m.C), (m.D-u)/(m.D-u+(m.A-α))⟩

def canonical (m : Mass) (u : ℝ) : Mix := reconstruct m u (splitAlpha m u)

def EmissionInjective {S : Type*} [DecidableEq S] (π : S → ℝ) : Prop :=
  Function.Injective (fun m : Mass => law π m)

def attach {S Ω : Type*} [Fintype S] (K : S → S → S → Ω → ℝ)
    (P : S → S → S → ℝ) (ω : Ω) : ℝ :=
  ∑ i, ∑ j, ∑ k, P i j k * K i j k ω

end EqualInputContractions
-- END SHARED DEFINITIONS

namespace EqualInputContractionsChallenge
open EqualInputContractions

-- Lemma 1: gap identity
theorem star_gap (a b c : ℝ) :
    (starMass a b c).E * (starMass a b c).D -
      (starMass a b c).A * ((starMass a b c).B + (starMass a b c).C) =
      a*b*c*(1-a)*(1-b) := by
  sorry

-- Lemma 1: positivity and normalization
theorem star_positive {a b c : ℝ} (ha : a ∈ Set.Ioo 0 1)
    (hb : b ∈ Set.Ioo 0 1) (hc : c ∈ Set.Ioo 0 1) : Good (starMass a b c) := by
  sorry

-- Lemma 1: three-state emission independence
theorem law_injective {S : Type*} [DecidableEq S] (π : S → ℝ)
    (i j k : S) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : 0 < π i) (hj : 0 < π j) (hk : 0 < π k) : EmissionInjective π := by
  sorry

-- Lemma 1: unequal-frequency emission independence
theorem law_injective_unequal {S : Type*} [DecidableEq S] (π : S → ℝ)
    (i j : S) (hij : i ≠ j) (hi : 0 < π i) (hj : 0 < π j)
    (hne : π i ≠ π j) : EmissionInjective π := by
  sorry

-- Theorem 2: disjoint nonempty intervals
theorem admissible_intervals {m : Mass} (hm : Good m) :
    0 < m.A*m.B/m.E ∧ m.A*m.B/m.E < m.D-m.A*m.C/m.E ∧
      m.D-m.A*m.C/m.E < m.D := by
  sorry

-- Theorem 2: exact admissibility and unique scalar split
theorem split_iff_admissible {m : Mass} (hm : Good m) (u α : ℝ) :
    Split m u α ↔ Admissible m u ∧ α = splitAlpha m u := by
  sorry

-- Theorem 2: positive reconstruction and exact inverse coordinates
theorem reconstruction_correct {m : Mass} (hm : Good m) {u α : ℝ} (hs : Split m u α) :
    Interior (reconstruct m u α) ∧ mixMass (reconstruct m u α) = m ∧
      extractU (reconstruct m u α) = u ∧ extractAlpha (reconstruct m u α) = α := by
  sorry

-- Theorem 2: all original parameters recovered
theorem reconstruction_inverse (p : Mix) (hp : Interior p) :
    reconstruct (mixMass p) (extractU p) (extractAlpha p) = p := by
  sorry

-- Theorem 2: complete positive fibre bijection
theorem mass_fibre {m : Mass} (hm : Good m) (p : Mix) :
    (Interior p ∧ mixMass p = m) ↔
      ∃! u : ℝ, Admissible m u ∧ canonical m u = p := by
  sorry

-- Theorem 3: every equal-input star is mimicked
theorem equal_input_mimicking {S : Type*} [DecidableEq S] (π : S → ℝ)
    {a b c : ℝ} (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1)
    (hc : c ∈ Set.Ioo 0 1) :
    ∃ p : Mix, Interior p ∧ starLaw π a b c = mixLaw π p := by
  sorry

-- Theorem 3: complete observable fibre
theorem observable_fibre {S : Type*} [DecidableEq S] (π : S → ℝ)
    (hπ : EmissionInjective π) {m : Mass} (hm : Good m) (p : Mix) :
    (Interior p ∧ mixLaw π p = law π m) ↔
      ∃! u : ℝ, Admissible m u ∧ canonical m u = p := by
  sorry

-- Theorem 3: two components are necessary
theorem single_contraction_impossible {S : Type*} [DecidableEq S] (π : S → ℝ)
    (hπ : EmissionInjective π) {a b c : ℝ}
    (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1) (hc : c ∈ Set.Ioo 0 1)
    (x y z w : ℝ) :
    starLaw π a b c ≠ starLaw π 1 x y ∧
      starLaw π a b c ≠ starLaw π z 1 w := by
  sorry

-- Theorem 4: common finite attachments preserve the identity
theorem attach_mixture {S Ω : Type*} [Fintype S]
    (K : S → S → S → Ω → ℝ) (P Q : S → S → S → ℝ) (t : ℝ) :
    attach K (fun i j k => t * P i j k + (1-t) * Q i j k) =
      fun ω => t * attach K P ω + (1-t) * attach K Q ω := by
  sorry

end EqualInputContractionsChallenge
