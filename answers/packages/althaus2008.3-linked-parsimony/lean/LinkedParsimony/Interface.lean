module

public import Mathlib.Tactic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.BigOperators.Group.List.Lemmas

set_option autoImplicit false

@[expose] public section

/-! Finite, rational semantics for site-linked parsimony. -/
namespace LinkedParsimonyChallenge

open scoped BigOperators

noncomputable instance (priority := low) functionFintype {I A : Type*}
    [Fintype I] [Fintype A] : Fintype (I → A) := by
  classical
  exact Pi.instFintype

noncomputable def minimum {A : Type*} [Fintype A] [Nonempty A]
    (f : A → ℚ) : ℚ := by
  classical
  exact (Finset.univ.image f).min' (Finset.univ_nonempty.image f)

def Cube : ℕ → Type
  | 0 => Unit
  | n + 1 => Bool × Cube n

instance cubeFintype (n : ℕ) : Fintype (Cube n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ n ih =>
      letI : Fintype (Cube n) := ih
      exact inferInstanceAs (Fintype (Bool × Cube n))

instance cubeNonempty (n : ℕ) : Nonempty (Cube n) := by
  induction n with
  | zero => exact inferInstanceAs (Nonempty Unit)
  | succ n ih =>
      let _ : Nonempty (Cube n) := ih
      exact inferInstanceAs (Nonempty (Bool × Cube n))

abbrev CoordinateCost := Bool → Bool → ℚ

def kernel : (cs : List CoordinateCost) → Cube cs.length → Cube cs.length → ℚ
  | [], _, _ => 0
  | c :: cs, (a, x), (b, y) => c a b + kernel cs x y

def transform : (cs : List CoordinateCost) →
    (Cube cs.length → ℚ) → Cube cs.length → ℚ
  | [], f, _ => f ()
  | c :: cs, f, (b, y) =>
      min (c false b + transform cs (fun x => f (false, x)) y)
          (c true b + transform cs (fun x => f (true, x)) y)

def transformWork : ℕ → ℕ
  | 0 => 0
  | n + 1 => 2 * transformWork n + 2 ^ (n + 1)

structure Step (S : Type*) where
  transition : S → S → ℚ
  emission : S → ℚ

noncomputable def forward {S : Type*} [Fintype S] [Nonempty S]
    (initial : S → ℚ) : List (Step S) → S → ℚ
  | [], x => initial x
  | t :: ts, x =>
      minimum (fun y => forward initial ts y + t.transition y x) + t.emission x

/-- Steps occur in reverse chronological order. -/
def HasTrace {S : Type*} (initial : S → ℚ) : List (Step S) → S → ℚ → Prop
  | [], x, z => z = initial x
  | t :: ts, x, z =>
      ∃ y w, HasTrace initial ts y w ∧
        z = w + t.transition y x + t.emission x

def emissionBound {S : Type*} (initialBound : ℚ) (b : Step S → ℚ) :
    List (Step S) → ℚ
  | [] => initialBound
  | t :: ts => emissionBound initialBound b ts + b t

def Triangle {A : Type*} (c : A → A → ℚ) : Prop :=
  ∀ a b d, c a d ≤ c a b + c b d

def walkCost {A : Type*} (c : A → A → ℚ) : A → List A → ℚ
  | _, [] => 0
  | a, b :: bs => c a b + walkCost c b bs

def parentEdge (p : ℕ → ℕ) (a b : ℕ) : Prop := 0 < a ∧ p a = b

def badCost (a b : Fin 3) : ℚ :=
  if a = b then 0 else if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) then 3 else 1

/- A literal rooted subtree after selecting one parent per reticulation.
   `free` retains an unobserved sink. Edges carry their directed cost matrix. -/
inductive Tree (A : Type*) where
  | fixed : A → Tree A
  | free : Tree A
  | unary : (A → A → ℚ) → Tree A → Tree A
  | fork : (A → A → ℚ) → Tree A → (A → A → ℚ) → Tree A → Tree A

noncomputable def message {A : Type*} [Fintype A] [Nonempty A] :
    Tree A → (A → A → ℚ) → A → ℚ
  | .fixed b, incoming, a => incoming a b
  | .free, incoming, a => minimum (incoming a)
  | .unary c t, incoming, a =>
      minimum (fun b => incoming a b + message t c b)
  | .fork c₁ t₁ c₂ t₂, incoming, a =>
      minimum (fun b => incoming a b + message t₁ c₁ b + message t₂ c₂ b)

def HasTreeCost {A : Type*} : Tree A → (A → A → ℚ) → A → ℚ → Prop
  | .fixed b, incoming, a, z => z = incoming a b
  | .free, incoming, a, z => ∃ b, z = incoming a b
  | .unary c t, incoming, a, z =>
      ∃ b w, HasTreeCost t c b w ∧ z = incoming a b + w
  | .fork c₁ t₁ c₂ t₂, incoming, a, z =>
      ∃ b w₁ w₂, HasTreeCost t₁ c₁ b w₁ ∧ HasTreeCost t₂ c₂ b w₂ ∧
        z = incoming a b + w₁ + w₂

def endpoint {A : Type*} : A → List A → A
  | a, [] => a
  | _, b :: bs => endpoint b bs

/-- The states in the list label the unary vertices. Only the final arc can be absent. -/
def chainCharge {A : Type*} (c : A → A → ℚ) (a b : A) (active : Bool) (xs : List A) : ℚ :=
  walkCost c a xs + if active then c (endpoint a xs) b else 0

def blockCount (q P : ℕ) := 1 + ∑ d ∈ Finset.Icc 1 q, (P / d - 1)

def chainBound (q P : ℕ) := q * blockCount q P

def compatibleChains {E I A : Type*} (len : E → ℕ) (xs : E → I → List A) :=
  ∀ e i, (xs e i).length = len e

def historyCost {E I A H : Type*} [Fintype E] [Fintype I]
    (c : H → E → I → A → A → ℚ) (a b : H → E → I → A)
    (active : H → E → I → Bool) (fee : H → ℚ) (h : H)
    (xs : E → I → List A) :=
  fee h + ∑ e, ∑ i, chainCharge (c h e i) (a h e i) (b h e i) (active h e i) (xs e i)

def cycleCharge {q : ℕ} (d : ℕ) (a b : Fin q) : ℚ :=
  if b.val = (a.val+1) % d then 0 else 1

structure LinkedSite (A : Type*) (r : ℕ) where
  costs : List CoordinateCost
  arity : costs.length = r
  trees : Cube r → Tree A

def bitFee {r : ℕ} (cs : List CoordinateCost) (h : cs.length = r) : Cube r → Cube r → ℚ :=
  h ▸ kernel cs

def bitStep {r : ℕ} (cs : List CoordinateCost) (h : cs.length = r) :
    (Cube r → ℚ) → Cube r → ℚ := h ▸ transform cs

noncomputable def linkedValue {A : Type*} [Fintype A] [Nonempty A] {r : ℕ} (a : A)
    (first : Cube r → Tree A) : List (LinkedSite A r) → Cube r → ℚ
  | [], x => message (first x) (fun _ _ => 0) a
  | u :: us, x =>
    bitStep u.costs u.arity (linkedValue a first us) x + message (u.trees x) (fun _ _ => 0) a

def realized {A : Type*} {r : ℕ} (a : A) (first : Cube r → Tree A) :
    List (LinkedSite A r) → Cube r → ℚ → Prop
  | [], x, z => HasTreeCost (first x) (fun _ _ => 0) a z
  | u :: us, x, z =>
    ∃ y p w, realized a first us y p ∧ HasTreeCost (u.trees x) (fun _ _ => 0) a w ∧
      z = p + bitFee u.costs u.arity y x + w

def dominatesLength {A I : Type*} (c : I → A → A → ℚ) (s t : ℕ) : Prop :=
  ∀ i a b on (xs : List A), xs.length = t → ∃ ys : List A, ys.length = s ∧
    chainCharge (c i) a b on ys ≤ chainCharge (c i) a b on xs

end LinkedParsimonyChallenge
