import Mathlib

noncomputable section

/-! Finite marker and convolution model. No stochastic-process equivalence is
assumed as an axiom. The manuscript derives that interpretation separately. -/
namespace NNISearch

def Compatible (a b : Finset ℕ) : Prop :=
  a ⊆ b ∨ b ⊆ a ∨ Disjoint a b

def CompatibleFamily (f : Finset (Finset ℕ)) : Prop :=
  ∀ a ∈ f, ∀ b ∈ f, Compatible a b

def marker (b : Bool) : Finset ℕ := if b then {2, 3} else {0, 1}

def witness (i : Fin 8) : Finset ℕ :=
  ![{0, 2}, {0, 3}, {1, 2}, {1, 3},
    {0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}] i

def destroyed (i : Fin 8) : Finset Bool :=
  if i.val < 4 then {false, true}
  else if i.val < 6 then {true} else {false}

def OneReplace {α : Type*} [DecidableEq α] (a b : Finset α) : Prop :=
  ∃ old new, b = insert new (a.erase old)

inductive EditPath {α : Type*} [DecidableEq α] : ℕ → Finset α → Finset α → Prop
  | nil (a) : EditPath 0 a a
  | snoc {k a b c} : EditPath k a b → OneReplace b c → EditPath (k + 1) a c

def missing {α : Type*} [DecidableEq α] (markers state : Finset α) : ℕ :=
  (markers \ state).card

structure Block where
  zero : ℝ
  one : ℝ
  two : ℝ

def Block.Valid (b : Block) : Prop :=
  0 ≤ b.zero ∧ 0 ≤ b.one ∧ 0 ≤ b.two ∧ b.zero + b.one + b.two = 1

def block (x y : ℝ) : Block :=
  let q₁ := 2 * x ^ 2 * (1 - y) ^ 2 / 9
  let q₂ := 2 * x ^ 2 * (1 - y ^ 2) / 3
  ⟨1 - q₁ - q₂, q₁, q₂⟩

def factor (b : Block) (z : ℝ) : ℝ := b.zero + b.one * z + b.two * z ^ 2

abbrev Law := List (ℕ × ℝ)

def Nonnegative (p : Law) : Prop := ∀ a ∈ p, 0 ≤ a.2

def pgf (p : Law) (z : ℝ) : ℝ :=
  match p with
  | [] => 0
  | (j, w) :: ps => w * z ^ j + pgf ps z

def cdf (p : Law) (k : ℕ) : ℝ :=
  match p with
  | [] => 0
  | (j, w) :: ps => (if j ≤ k then w else 0) + cdf ps k

def push (j : ℕ) (w : ℝ) (p : Law) : Law :=
  p.map fun a => (a.1 + j, w * a.2)

def distribution : List Block → Law
  | [] => [(0, 1)]
  | b :: bs =>
      push 0 b.zero (distribution bs) ++
      push 1 b.one (distribution bs) ++
      push 2 b.two (distribution bs)

def productFactor (bs : List Block) (z : ℝ) : ℝ :=
  (bs.map fun b => factor b z).prod

/-- Polynomial-time coefficient recurrence. In the `k=0` case negative-index
coefficients are omitted rather than interpreted using natural subtraction. -/
def coefficient : List Block → ℕ → ℝ
  | [], k => if k = 0 then 1 else 0
  | b :: bs, 0 => b.zero * coefficient bs 0
  | b :: bs, 1 => b.zero * coefficient bs 1 + b.one * coefficient bs 0
  | b :: bs, k + 2 => b.zero * coefficient bs (k + 2) +
      b.one * coefficient bs (k + 1) + b.two * coefficient bs k

def massAt (p : Law) (k : ℕ) : ℝ :=
  match p with
  | [] => 0
  | (j, w) :: ps => (if j = k then w else 0) + massAt ps k

def explicitBlock : Block := block (999 / 1000) (1 / 1000)
def beta : ℝ := 16 * (factor explicitBlock (1 / 2)) ^ 3

end NNISearch

namespace NNISearchChallenge
open NNISearch
open scoped BigOperators

theorem witness_incompatibility :
    ∀ i : Fin 8, ∀ b : Bool, b ∈ destroyed i →
      ¬ Compatible (marker b) (witness i) := by
  sorry

theorem compatible_image_iff (f : ℕ → ℕ) (hf : Function.Injective f)
    (a b : Finset ℕ) :
    Compatible (a.image f) (b.image f) ↔ Compatible a b := by
  sorry

theorem witnessed_marker_absent (f : ℕ → ℕ) (hf : Function.Injective f)
    (family : Finset (Finset ℕ)) (hfamily : CompatibleFamily family)
    (i : Fin 8) (hw : (witness i).image f ∈ family)
    (b : Bool) (hb : b ∈ destroyed i) : (marker b).image f ∉ family := by
  sorry

theorem missing_one_step {α : Type*} [DecidableEq α]
    (m a b : Finset α) (h : OneReplace a b) : missing m b ≤ missing m a + 1 := by
  sorry

theorem missing_path_bound {α : Type*} [DecidableEq α]
    {k : ℕ} {a b : Finset α} (h : EditPath k a b) (m : Finset α) :
    missing m b ≤ missing m a + k := by
  sorry

theorem marker_path_bound {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (mark : ι → α) (hinj : Function.Injective mark) (lost : Finset ι)
    {k : ℕ} {a b : Finset α} (hp : EditPath k a b)
    (hin : ∀ i ∈ lost, mark i ∈ a) (hout : ∀ i ∈ lost, mark i ∉ b) :
    lost.card ≤ k := by
  sorry

theorem block_valid {x y : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) :
    (block x y).Valid := by
  sorry

theorem block_first_event_identity (x y : ℝ) :
    (block x y).one = 4 * (x ^ 2 * (1 - y) ^ 2 / 18) ∧
    (block x y).two = 4 * (x ^ 2 * (1 - y ^ 2) / 6) := by
  sorry

theorem distribution_pgf (bs : List Block) (z : ℝ) :
    pgf (distribution bs) z = productFactor bs z := by
  sorry

theorem coefficient_correct (bs : List Block) (k : ℕ) :
    coefficient bs k = massAt (distribution bs) k := by
  sorry

theorem cdf_coefficients (bs : List Block) (k : ℕ) :
    cdf (distribution bs) k = ∑ j ∈ Finset.range (k + 1), coefficient bs j := by
  sorry

theorem distribution_nonnegative (bs : List Block)
    (h : ∀ b ∈ bs, b.Valid) : Nonnegative (distribution bs) := by
  sorry

theorem distribution_normalized (bs : List Block)
    (h : ∀ b ∈ bs, b.Valid) : pgf (distribution bs) 1 = 1 := by
  sorry

theorem cdf_pgf_bound (p : Law) (hp : Nonnegative p) (k : ℕ)
    {z : ℝ} (hz : 0 < z ∧ z ≤ 1) : z ^ k * cdf p k ≤ pgf p z := by
  sorry

theorem half_tail_bound (bs : List Block) (h : ∀ b ∈ bs, b.Valid) (k : ℕ) :
    cdf (distribution bs) k ≤ 2 ^ k * productFactor bs (1 / 2) := by
  sorry

theorem explicit_constants :
    factor explicitBlock (1 / 2) = 780665332223 / 2000000000000 ∧
    beta = 475767400508642888542421866752173567 /
      500000000000000000000000000000000000 ∧ 0 < beta ∧ beta < 1 := by
  sorry

theorem linear_radius_bound (r : ℕ) :
    cdf (distribution (List.replicate (3 * r) explicitBlock)) (4 * r) ≤ beta ^ r := by
  sorry

theorem finite_union_bound {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (w : Ω → ℝ) (hw : ∀ a, 0 ≤ w a) (event : ι → Ω → Prop)
    [DecidablePred (fun a => ∃ i, event i a)] [∀ i, DecidablePred (event i)]
    (c : ℝ) (hc : ∀ i, (∑ a, if event i a then w a else 0) ≤ c) :
    (∑ a, if ∃ i, event i a then w a else 0) ≤ Fintype.card ι * c := by
  sorry

theorem lower_score_bound {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (hw : ∀ a, 0 ≤ w a) (lower distance : Ω → ℕ)
    (h : ∀ a, lower a ≤ distance a) (k : ℕ) :
    (∑ a, if distance a ≤ k then w a else 0) ≤
      ∑ a, if lower a ≤ k then w a else 0 := by
  sorry

theorem mode_persists (p q g ε : ℝ)
    (hgap : g ≤ p - q) (hε : 0 ≤ ε) (hsmall : 4 * ε ≤ g)
    (p' q' : ℝ) (hp : |p' - p| ≤ ε) (hq : |q' - q| ≤ ε) :
    g / 2 ≤ p' - q' := by
  sorry

end NNISearchChallenge
