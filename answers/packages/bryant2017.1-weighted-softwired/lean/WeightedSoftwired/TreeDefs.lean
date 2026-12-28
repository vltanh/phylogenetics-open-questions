module

public import WeightedSoftwired.Defs

@[expose] public section

namespace WeightedSoftwired

noncomputable section

/-- A rooted tree grown by attaching one child at a time. The root can
be unobserved or carry a letter. An edge records the network arcs in its path. -/
inductive Display (A E : Type*) where
  | blank : Display A E
  | tip (letter : A) : Display A E
  | attach (stem : Display A E) (path : Finset E) (child : Display A E) : Display A E

variable {A E : Type*}

def observed : Display A E → Prop
  | .blank => False
  | .tip _ => True
  | .attach t _ u => observed t ∨ observed u

def arcs [DecidableEq E] : Display A E → Finset E
  | .blank | .tip _ => ∅
  | .attach t P u => arcs t ∪ P ∪ arcs u

/-- Tree edges lift to nonempty, pairwise disjoint paths. -/
def embedded [DecidableEq E] : Display A E → Prop
  | .blank | .tip _ => True
  | .attach t P u => embedded t ∧ embedded u ∧ P.Nonempty ∧
    Disjoint P (arcs t) ∧ Disjoint P (arcs u) ∧ Disjoint (arcs t) (arcs u)

def validRates (θ : E → ℝ) : Prop := ∀ e, 0 ≤ θ e ∧ θ e ≤ 1

def alphabet (A : Type*) [Fintype A] : ℝ := Fintype.card A

def unitMass (A : Type*) [Fintype A] : ℝ := (alphabet A)⁻¹

def average [Fintype A] (f : A → ℝ) : ℝ := (∑ s, f s) * unitMass A

def branch [Fintype A] (z : ℝ) (f : A → ℝ) (s : A) : ℝ :=
  z * f s + (1-z) * average f

variable [DecidableEq A]

def delta (s t : A) : ℕ := if s = t then 0 else 1

/-- There is a realization with root state s using at most the specified changes. -/
def feasible : Display A E → A → ℕ → Prop
  | .blank, _, _ => True
  | .tip a, s, _ => s = a
  | .attach t _ u, s, n => ∃ k j v, feasible t s k ∧ feasible u v j ∧ k+j+delta s v ≤ n

def pars (T : Display A E) (p : ℕ) : Prop :=
  (∃ s, feasible T s p) ∧ ∀ s n, feasible T s n → p ≤ n

variable [Fintype A]

/-- Conditional likelihood for the symmetric model in fidelity coordinates. -/
def conditional (θ : E → ℝ) : Display A E → A → ℝ
  | .blank, _ => 1
  | .tip t, s => if s = t then 1 else 0
  | .attach t P u, s =>
      conditional θ t s * branch (∏ e ∈ P, θ e) (conditional θ u) s

def probability (T : Display A E) (θ : E → ℝ) : ℝ := average (conditional θ T)

def spike (a : A) (k : ℕ) (s : A) : ℝ := if s = a then unitMass A ^ k else 0

/-- Conditional endpoint vectors with parsimony budgets. A free root can save
one change if its subtree contains an observation. -/
inductive Cover (T : Display A E) : (A → ℝ) → Prop where
  | zero : Cover T (fun _ => 0)
  | fixed (s : A) (k : ℕ) (h : feasible T s k) : Cover T (spike s k)
  | free (k : ℕ) (h : ∀ s, feasible T s k)
      (save : observed T → ∃ s j, feasible T s j ∧ j < k) :
      Cover T (fun _ => unitMass A ^ k)

end

/-- A label has at least one embedding. Its site parsimony is the same on
all encodings of that displayed, letter-decorated tree. -/
def represents {B A E : Type*} [DecidableEq A] [DecidableEq E]
    (S : Finset B) (trees : B → Set (Display A E)) (p : B → ℕ) : Prop :=
  ∀ b ∈ S, (trees b).Nonempty ∧
    ∀ T ∈ trees b, embedded T ∧ observed T ∧ pars T (p b)

/-- Empirical distribution of the selected display labels across sites. -/
noncomputable def frequencies {ι B : Type*} [DecidableEq B] (I : Finset ι)
    (a : ι → B) (b : B) : ℝ :=
  ((fibre I a b).card : ℝ) / I.card

noncomputable def sharedCost {ι B : Type*} [DecidableEq B]
    (I : Finset ι) (r : ℝ) (a : ι → B) (p : ι → ℕ) : ℝ :=
  sequenceCost I r (fun i => frequencies I a (a i)) p

/-- The witness on a larger alphabet via any pair of distinct letters. -/
def codedExtension {A : Type*} (code : Bool → A) (χ : Fin 4 → Bool)
    (x : Fin 3 → A) (v : Fin 7) : A :=
  if h : v.val < 3 then x ⟨v.val,h⟩ else code (χ ⟨v.val-3,by omega⟩)

def codedChanges {A : Type*} [DecidableEq A] (b : Bool) (x : Fin 7 → A) : ℕ :=
  ∑ e ∈ reducedEdges b, if x e.1 = x e.2 then 0 else 1

noncomputable def codedScore {A : Type*} [DecidableEq A] [Fintype A] [Nonempty A]
    (code : Bool → A) (b : Bool) (χ : Fin 4 → Bool) : ℕ :=
  natMin fun x : Fin 3 → A => codedChanges b (codedExtension code χ x)

noncomputable def pairedProfile (r u v : ℝ) : ℝ :=
  max (atom r u 1) (atom r v 2) * max (atom r u 2) (atom r v 1)

/-- Forget the route data while preserving the order of recursive attachments. -/
def shape {A E : Type*} : Display A E → Display A Unit
  | .blank => .blank
  | .tip s => .tip s
  | .attach t _ u => .attach (shape t) ∅ (shape u)

def fork {A E : Type*} (P Q : Finset E) (t u : Display A E) : Display A E :=
  .attach (.attach .blank P t) Q u

/-- Tree routes in the two switchings of the quartet network. -/
def routed {A : Type*} (b : Bool) (x : Fin 4 → A) : Display A (Fin 9 × Fin 9) :=
  if b then
    fork {(0,1),(1,5)} {(0,2)} (.tip (x 0))
      (fork {(2,7)} {(2,3)} (.tip (x 2))
        (fork {(3,6)} {(3,4),(4,8)} (.tip (x 1)) (.tip (x 3))))
  else
    fork {(0,1)} {(0,2)}
      (fork {(1,5)} {(1,4),(4,8)} (.tip (x 0)) (.tip (x 3)))
      (fork {(2,3),(3,6)} {(2,7)} (.tip (x 1)) (.tip (x 2)))

def routedCost {A : Type*} [DecidableEq A] (b : Bool) (x : Fin 4 → A) (s t u : A) : ℕ :=
  if b then
    delta s (x 0) + delta s t + delta t (x 2) + delta t u + delta u (x 1) + delta u (x 3)
  else
    delta s t + delta s u + delta t (x 0) + delta t (x 3) + delta u (x 1) + delta u (x 2)

end WeightedSoftwired
