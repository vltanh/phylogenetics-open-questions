module
public import Mathlib

/-! Partial result for qmc.2.
Exact-ratio optimization is the explicit scope. The definitions below are copied
verbatim from Defs.lean and import no project code. -/
@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace RatioObstruction

structure Quartet (α : Type*) where
  a : α
  b : α
  c : α
  d : α

def cross (x y : Bool) : ℝ := if x = y then 0 else 1

def good4 (a b c d : Bool) : ℝ :=
  cross a c + cross a d + cross b c + cross b d

def bad4 (a b c d : Bool) : ℝ := cross a b + cross c d

def Satisfies {α : Type*} (c : α → Bool) (q : Quartet α) : Prop :=
  c q.a = c q.b ∧ c q.c = c q.d ∧ c q.a ≠ c q.c

def Violates {α : Type*} (c : α → Bool) (q : Quartet α) : Prop :=
  c q.a ≠ c q.b ∧ c q.c ≠ c q.d

def Compatible {α : Type*} (c d : α → Bool) : Prop :=
  ∃ u v : Bool, ∀ x, ¬(c x = u ∧ d x = v)

def CompatibleSystem {α E : Type*} (S : E → α → Bool) : Prop :=
  ∀ e f, Compatible (S e) (S f)

def Displays {α E : Type*} (S : E → α → Bool) (q : Quartet α) : Prop :=
  ∃ e, Satisfies (S e) q

def Nontrivial {α : Type*} (c : α → Bool) : Prop := ∃ x y, c x ≠ c y

def seedGood (p q : ℝ) (c : Fin 6 → Bool) : ℝ :=
  p * good4 (c 0) (c 2) (c 1) (c 4) +
  q * good4 (c 0) (c 1) (c 2) (c 5) +
  p * good4 (c 0) (c 3) (c 1) (c 5)

def seedBad (p q : ℝ) (c : Fin 6 → Bool) : ℝ :=
  p * bad4 (c 0) (c 2) (c 1) (c 4) +
  q * bad4 (c 0) (c 1) (c 2) (c 5) +
  p * bad4 (c 0) (c 3) (c 1) (c 5)

def seedDeficit (p q : ℝ) (c : Fin 6 → Bool) : ℝ :=
  (4*p+q)*seedBad p q c - q*seedGood p q c

def CoreSpecial (c : Fin 6 → Bool) : Prop :=
  c 0 = c 2 ∧ c 2 = c 3 ∧ c 1 = c 4 ∧ c 4 = c 5

def seedTarget : Fin 6 → Bool := ![false,true,false,false,true,true]
def seedRival : Fin 6 → Bool := ![false,false,true,false,false,true]

abbrev Taxon (t a b : ℕ) :=
  Fin t ⊕ (Unit ⊕ (Fin a ⊕ (Fin b ⊕ (Fin b ⊕ Fin a))))

def x0 {t a b : ℕ} (i : Fin t) : Taxon t a b := .inl i
def x1 {t a b : ℕ} : Taxon t a b := .inr (.inl ())
def x2 {t a b : ℕ} (i : Fin a) : Taxon t a b := .inr (.inr (.inl i))
def x3 {t a b : ℕ} (i : Fin b) : Taxon t a b := .inr (.inr (.inr (.inl i)))
def x4 {t a b : ℕ} (i : Fin b) : Taxon t a b := .inr (.inr (.inr (.inr (.inl i))))
def x5 {t a b : ℕ} (i : Fin a) : Taxon t a b := .inr (.inr (.inr (.inr (.inr i))))

def target {t a b : ℕ} : Taxon t a b → Bool
  | .inl _ => false
  | .inr (.inl _) => true
  | .inr (.inr (.inl _)) => false
  | .inr (.inr (.inr (.inl _))) => false
  | .inr (.inr (.inr (.inr (.inl _)))) => true
  | .inr (.inr (.inr (.inr (.inr _)))) => true

def IsTarget {t a b : ℕ} (c : Taxon t a b → Bool) : Prop :=
  c = target ∨ c = fun x => !(target x)

def Coherent {t a b : ℕ} (c : Taxon t a b → Bool) : Prop :=
  ∃ l r : Bool, ∀ x, c x = if target x then r else l

def project {t a b : ℕ} (c : Taxon t a b → Bool)
    (i : Fin t) (u : Fin a) (v w : Fin b) (z : Fin a) : Fin 6 → Bool :=
  ![c (x0 i), c x1, c (x2 u), c (x3 v), c (x4 w), c (x5 z)]

def sum5 {t a b : ℕ} (f : Fin t → Fin a → Fin b → Fin b → Fin a → ℝ) : ℝ :=
  ∑ i, ∑ u, ∑ v, ∑ w, ∑ z, f i u v w z

def expanded {t a b : ℕ} (f : Bool → Bool → Bool → Bool → ℝ)
    (c : Taxon t a b → Bool) : ℝ :=
  (∑ i : Fin t, ∑ u : Fin a, ∑ w : Fin b, f (c (x0 i)) (c (x2 u)) (c x1) (c (x4 w))) +
  (∑ i : Fin t, ∑ u : Fin a, ∑ z : Fin a, f (c (x0 i)) (c x1) (c (x2 u)) (c (x5 z))) +
  (∑ i : Fin t, ∑ v : Fin b, ∑ z : Fin a, f (c (x0 i)) (c (x3 v)) (c x1) (c (x5 z)))

abbrev actualGood {t a b : ℕ} := @expanded t a b good4
abbrev actualBad {t a b : ℕ} := @expanded t a b bad4

def liftedDeficit {t a b : ℕ} (c : Taxon t a b → Bool) : ℝ :=
  (4*(a:ℝ)*b+(a:ℝ)^2)*actualBad c - (a:ℝ)^2*actualGood c

abbrev Record (t a b : ℕ) :=
  (Fin t × Fin a × Fin b) ⊕ ((Fin t × Fin a × Fin a) ⊕ (Fin t × Fin b × Fin a))

def input {t a b : ℕ} : Record t a b → Quartet (Taxon t a b)
  | .inl (i,u,w) => ⟨x0 i,x2 u,x1,x4 w⟩
  | .inr (.inl (i,u,z)) => ⟨x0 i,x1,x2 u,x5 z⟩
  | .inr (.inr (i,v,z)) => ⟨x0 i,x3 v,x1,x5 z⟩

def support {α : Type*} [DecidableEq α] (q : Quartet α) : Finset α :=
  {q.a,q.b,q.c,q.d}

def Thin {t a b : ℕ} : Prop :=
  ∀ r s : Record t a b, support (input r) = support (input s) → r = s

def AllActive {t a b : ℕ} : Prop :=
  ∀ x : Taxon t a b, ∃ r : Record t a b, x ∈ support (input r)

def sourceGroup {t a b : ℕ} : Taxon t a b → Fin 3
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr (.inl _)) => 2
  | .inr (.inr (.inr (.inl _))) => 0
  | .inr (.inr (.inr (.inr (.inl _)))) => 1
  | .inr (.inr (.inr (.inr (.inr _)))) => 2

def sourceSplit {t a b : ℕ} (j : Fin 3) (x : Taxon t a b) : Bool :=
  decide (sourceGroup x = j)

noncomputable def agreement {t a b : ℕ} {E : Type*}
    (S : E → Taxon t a b → Bool) : ℕ := by
  classical
  exact ∑ r : Record t a b, if Displays S (input r) then 1 else 0

def pell : ℕ → ℕ × ℕ
  | 0 => (1,1)
  | k+1 => let s := pell k; (19*s.1+32*s.2,16*s.1+27*s.2)

def width (k : ℕ) : ℕ := (pell k).1 + 2*(pell k).2
noncomputable def limitingConstant : ℝ := (7-Real.sqrt 33)/2
noncomputable def pellRatio (k : ℕ) : ℝ := 2*((pell k).2:ℝ)/(width k:ℝ)

end RatioObstruction
-- END SHARED DEFINITIONS

namespace RatioObstructionChallenge
open RatioObstruction

theorem seed_deficit_nonneg (p q : ℝ) (hp : 0 < p) (hq : 0 < q)
    (hH : 0 ≤ 4*p^2-p*q-2*q^2) (c : Fin 6 → Bool) :
    0 ≤ seedDeficit p q c := by
  sorry

theorem seed_deficit_zero (p q : ℝ) (hp : 0 < p) (hq : 0 < q)
    (hH : 0 < 4*p^2-p*q-2*q^2) (c : Fin 6 → Bool) :
    seedDeficit p q c = 0 ↔ CoreSpecial c := by
  sorry

theorem sharp_threshold (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    seedGood p q seedRival / seedBad p q seedRival ≤
      seedGood p q seedTarget / seedBad p q seedTarget ↔
      0 ≤ 4*p^2-p*q-2*q^2 := by
  sorry

theorem unique_ratio {t a b : ℕ} (ht : 0 < t) (ha : 0 < a) (hb : 0 < b)
    (h : 0 < 4*(b:ℝ)^2-(a:ℝ)*b-2*(a:ℝ)^2) (c : Taxon t a b → Bool)
    (hc : Nontrivial c) :
    actualGood c / actualBad c ≤ (4*(a:ℝ)*b+(a:ℝ)^2)/(a:ℝ)^2 ∧
    (actualGood c / actualBad c = (4*(a:ℝ)*b+(a:ℝ)^2)/(a:ℝ)^2 ↔ IsTarget c) := by
  sorry

theorem compatible_family (t a b : ℕ) :
    CompatibleSystem (@sourceSplit t a b) ∧
    ∀ r : Record t a b, Displays sourceSplit (input r) := by
  sorry

theorem thin_family (t a b : ℕ) : @Thin t a b := by
  sorry

theorem active_family {t a b : ℕ} (ht : 0 < t) (ha : 0 < a) (hb : 0 < b) :
    @AllActive t a b := by
  sorry

theorem forced_agreement {t a b : ℕ} {E : Type*} (S : E → Taxon t a b → Bool)
    (hS : CompatibleSystem S) (he : ∃ e, S e = target) : agreement S = 2*t*a*b := by
  sorry

theorem every_order (n : ℕ) (hn : 6 ≤ n) :
    Fintype.card (Taxon (n-5) 1 1) = n ∧
    Fintype.card (Record (n-5) 1 1) = 3*(n-5) ∧
    @Thin (n-5) 1 1 ∧ @AllActive (n-5) 1 1 ∧
    agreement (@sourceSplit (n-5) 1 1) = 3*(n-5) ∧
    (∀ c : Taxon (n-5) 1 1 → Bool, Nontrivial c →
      actualGood c / actualBad c ≤ 5 ∧
      (actualGood c / actualBad c = 5 ↔ IsTarget c)) ∧
    (∀ (E : Type) (S : E → Taxon (n-5) 1 1 → Bool),
      CompatibleSystem S → (∃ e, S e = target) → agreement S = 2*(n-5)) := by
  sorry

theorem pell_invariant (k : ℕ) :
    4 * (pell k).2 ^ 2 =
      (pell k).1 * (pell k).2 + 2 * (pell k).1 ^ 2 + 1 := by
  sorry

theorem pell_growth (k : ℕ) : k + 3 ≤ width k := by
  sorry

theorem ratio_error (k : ℕ) :
    0 < pellRatio k - limitingConstant ∧
      pellRatio k - limitingConstant < 2 / (5 * (width k : ℝ) ^ 2) := by
  sorry

theorem ratios_approach (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℕ, pellRatio k < limitingConstant + ε := by
  sorry

theorem forced_fraction (t a b : ℕ) (ht : 0 < t) (ha : 0 < a) (hb : 0 < b) :
    ((2*t*a*b:ℕ):ℝ) / ((t*a*(a+2*b):ℕ):ℝ) = 2*(b:ℝ)/((a:ℝ)+2*b) := by
  sorry

theorem pell_instances (k : ℕ) :
    @Thin 1 (pell k).1 (pell k).2 ∧
    @AllActive 1 (pell k).1 (pell k).2 ∧
    CompatibleSystem (@sourceSplit 1 (pell k).1 (pell k).2) ∧
    (∀ r : Record 1 (pell k).1 (pell k).2, Displays sourceSplit (input r)) ∧
    (0 < 4*((pell k).2:ℝ)^2-((pell k).1:ℝ)*(pell k).2-2*((pell k).1:ℝ)^2) ∧
    (((2*1*(pell k).1*(pell k).2:ℕ):ℝ) /
      ((1*(pell k).1*((pell k).1+2*(pell k).2):ℕ):ℝ) = pellRatio k) := by
  sorry

theorem decision_share (S V D : ℝ) (h : 2 * V + D = 0 ∨
    2 * (2 * V + D) ≤ 4 * S + 2 * V + 2 * D)
    (hD : 0 ≤ D) (hS : 0 ≤ S) : S + V ≤ 3 * S := by
  sorry

theorem color_energy (r s t gu bu gv bv : ℝ) (hs : s * (r + 1) = r - 1) :
    gu + 2*t + s*(2*t-gv) - r*(bu + t - (2*s-1)*(t-bv)) =
      (gu-2*bu) - (r-2)*bu - s*(gv-2*bv) - (r-2)*bv := by
  sorry

theorem sibling_energy (a b z A B c : ℝ) :
    ((2*(A+B+(a-b)^2) + 2*(A+(a-z)^2) - 2*(2*A*(1+c)+B+(b-z)^2)) +
     (2*(B+A+(b-a)^2) + 2*(B+(b-z)^2) - 2*(2*B*(1+c)+A+(a-z)^2))) / 2 =
       2*(a-b)^2 - 2*c*(A+B) := by
  sorry

theorem variance_budget (d : ℕ) (V e : ℕ → ℝ)
    (h : ∀ i < d, e i = 8 * (V i - V (i+1))) (hv : 0 ≤ V d) :
    ∑ i ∈ Finset.range d, e i ≤ 8 * V 0 := by
  sorry

theorem sharp_certificate (r s a b gu bu gv bv t : ℝ)
    (hs : s*(r+1) = r-1) (hp : 0 < s) (ha : a < r-2) (hb : s*b < r-2)
    (hu : gu-2*bu ≤ a*bu) (hv : -(b*bv) ≤ gv-2*bv)
    (pu : 0 ≤ bu) (pv : 0 ≤ bv)
    (hcut : 0 ≤ gu + 2*t + s*(2*t-gv) - r*(bu + t - (2*s-1)*(t-bv))) :
    bu = 0 ∧ bv = 0 := by
  sorry

theorem third_limit (k : ℕ) (hk : 0 < k) :
    let r := 2 + 1/(k:ℝ)
    let s := ((k:ℝ)+1)/(3*k+1)
    s*(r+1) = r-1 ∧ 1/3 < s ∧ s < 1/3 + 1/(k:ℝ) ∧
    8/(9*(k:ℝ)) < r-2 ∧ s*(4/(9*(k:ℝ))) < r-2 := by
  sorry

end RatioObstructionChallenge
