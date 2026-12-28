module
public import Mathlib

/-! Explicit finite split model for the exact good/bad-ratio obstruction.
No tree optimality or cut optimality is assumed by a definition. -/
@[expose] public section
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
