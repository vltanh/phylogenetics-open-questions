import Mathlib

set_option autoImplicit false

namespace PolymerBarrierChallenge

open scoped BigOperators

inductive Letter where
  | ala
  | trp
  deriving DecidableEq, BEq

inductive Step where
  | first
  | second
  | pair
  deriving DecidableEq, Fintype

abbrev Alignment := List Step
abbrev Column := Option Letter × Option Letter

def leftAdvance : Step → ℕ
  | .first | .pair => 1
  | .second => 0

def rightAdvance : Step → ℕ
  | .second | .pair => 1
  | .first => 0

def fits (n : ℕ) (A : Alignment) : Prop :=
  (A.map leftAdvance).sum = 3*n ∧ (A.map rightAdvance).sum = 3*n

def leftLetter (n i : ℕ) : Letter := if i < n then .trp else .ala
def rightLetter (n i : ℕ) : Letter := if i < 2*n then .ala else .trp

def traceFrom (n : ℕ) : Alignment → ℕ → ℕ → List Column
  | [], _, _ => []
  | .first :: rest, i, j => (some (leftLetter n i), none) :: traceFrom n rest (i+1) j
  | .second :: rest, i, j => (none, some (rightLetter n j)) :: traceFrom n rest i (j+1)
  | .pair :: rest, i, j =>
      (some (leftLetter n i), some (rightLetter n j)) :: traceFrom n rest (i+1) (j+1)

def columns (n : ℕ) (A : Alignment) : List Column := traceFrom n A 0 0

def alanine (n : ℕ) (A : Alignment) : ℕ :=
  (columns n A).countP (fun c => c == (some .ala, some .ala))

def tryptophan (n : ℕ) (A : Alignment) : ℕ :=
  (columns n A).countP (fun c => c == (some .trp, some .trp))

noncomputable def columnCost (γ : ℝ) : Column → ℝ
  | (some .ala, some .ala) => -2
  | (some .trp, some .trp) => -17
  | (some _, some _) => 6
  | (none, none) => 0
  | _ => γ

noncomputable def cost (γ : ℝ) (n : ℕ) (A : Alignment) : ℝ :=
  ((columns n A).map (columnCost γ)).sum

noncomputable def energy (n : ℕ) (A : Alignment) : ℝ := cost 3 n A

def initial (n : ℕ) : Alignment := List.replicate (3*n) .pair
def good (n : ℕ) : Alignment :=
  List.replicate (2*n) .second ++ List.replicate n .pair ++ List.replicate (2*n) .first
def bad (n : ℕ) : Alignment :=
  List.replicate n .first ++ List.replicate (2*n) .pair ++ List.replicate n .second

inductive Primitive : Alignment → Alignment → Prop where
  | splitXY : Primitive [.pair] [.first, .second]
  | splitYX : Primitive [.pair] [.second, .first]
  | swapX : Primitive [.first, .pair] [.pair, .first]
  | swapY : Primitive [.second, .pair] [.pair, .second]

def Neighbor (A B : Alignment) : Prop :=
  ∃ «prefix» middle₁ middle₂ suffix,
    A = «prefix» ++ middle₁ ++ suffix ∧ B = «prefix» ++ middle₂ ++ suffix ∧
    (Primitive middle₁ middle₂ ∨ Primitive middle₂ middle₁)

def Route (n : ℕ) (A B : Alignment) (states : List Alignment) : Prop :=
  states.head? = some A ∧ states.getLast? = some B ∧
    (∀ C ∈ states, fits n C) ∧
    ∀ i : ℕ, i+1 < states.length →
      Neighbor (states.getD i []) (states.getD (i+1) [])

def Reach (γ : ℝ) (n : ℕ) (A B : Alignment) (height : ℝ) : Prop :=
  ∃ states, Route n A B states ∧ ∀ C ∈ states, cost γ n C ≤ height

noncomputable def depth (n : ℕ) (A : Alignment) : ℝ :=
  sInf {d | 0 ≤ d ∧ ∃ B, energy n B < energy n A ∧ Reach 3 n A B (energy n A + d)}

def boundedWords : ℕ → Finset Alignment
  | 0 => {[]}
  | k+1 => insert [] ((Finset.univ.product (boundedWords k)).image (fun p => p.1 :: p.2))

noncomputable def grid (n : ℕ) : Finset Alignment := by
  classical
  exact (boundedWords (6*n)).filter (fits n)

abbrev Row := List (Option Letter)

def row₁ (n : ℕ) (A : Alignment) : Row := (columns n A).map Prod.fst
def row₂ (n : ℕ) (A : Alignment) : Row := (columns n A).map Prod.snd

noncomputable def editFrom (r : ℝ) (u v : Row) : Alignment → ℕ → ℕ → ℝ
  | [], _, _ => 0
  | .first :: rest, i, j => r + editFrom r u v rest (i+1) j
  | .second :: rest, i, j => r + editFrom r u v rest i (j+1)
  | .pair :: rest, i, j =>
    (if u.getD i none = v.getD j none then 0 else 1) + editFrom r u v rest (i+1) (j+1)

noncomputable def editDistance (r : ℝ) (u v : Row) : ℝ :=
  sInf {c | ∃ script : Alignment, (script.map leftAdvance).sum = u.length ∧
    (script.map rightAdvance).sum = v.length ∧ c = editFrom r u v script 0 0}

noncomputable def historyDistance (n : ℕ) (r : ℝ) (A B : Alignment) : ℝ :=
  (editDistance r (row₁ n A) (row₁ n B) + editDistance r (row₂ n A) (row₂ n B)) / 2

structure CoolingLaw (S : Type) [Fintype S] where
  energy : S → ℝ
  β : ℕ → ℝ
  nonnegativeBeta : ∀ i, 0 ≤ β i
  monotoneBeta : Monotone β
  transit : ℕ → S → S → ℝ
  nonnegative : ∀ i x y, 0 ≤ transit i x y
  normalized : ∀ i x, ∑ y, transit i x y = 1
  reversal : ∀ i x y, transit i x y =
    Real.exp (-(β i * (energy y - energy x))) * transit i y x

noncomputable def higherStates {S : Type} [Fintype S] (K : CoolingLaw S) (u : ℝ) : ℝ := by
  classical
  exact ∑ y : S, if u ≤ K.energy y then (1 : ℝ) else 0

noncomputable def hitProb {S : Type} [Fintype S] (K : CoolingLaw S)
    (x : S) (u : ℝ) (t : ℕ) : ℝ := by
  classical
  exact ∑ z : Fin (t+1) → S, if z 0 = x ∧ (∃ j, u ≤ K.energy (z j)) then
    (∏ j : Fin t, K.transit j.val (z j.castSucc) (z j.succ)) else 0

abbrev MultiAlignment (D : ℕ) := List (Fin D → Option Letter)

def associatedWord (n : ℕ) (fromFirst : Bool) : List Letter :=
  if fromFirst then List.replicate n .trp ++ List.replicate (2*n) .ala
  else List.replicate (2*n) .ala ++ List.replicate n .trp

def replicateRows (a n : ℕ) {D : ℕ} (A : MultiAlignment D) : Prop :=
  ∀ i, A.filterMap (fun c => c i) = associatedWord n (decide (i.val < a))

def merged (a b n : ℕ) : MultiAlignment (a+b) :=
  List.replicate (2*n) (fun i => if i.val < a then none else some .ala) ++
  List.replicate n (fun _ => some .trp) ++
  List.replicate (2*n) (fun i => if i.val < a then some .ala else none)

noncomputable def sumPairs {D : ℕ} (A : MultiAlignment D) : ℝ := by
  classical
  exact ∑ i : Fin D, ∑ j : Fin D, if i < j then
    (A.map (fun c => columnCost 3 (c i, c j))).sum else 0

structure SequenceLaw (A : Type) [Fintype A] where
  weight : A → ℝ
  nonnegative : ∀ x, 0 ≤ weight x
  normalized : ∑ x, weight x = 1
  cost : A → A → ℝ
  symmetric : ∀ x y, cost x y = cost y x

noncomputable def mean {A : Type} [Fintype A] (P : SequenceLaw A) : ℝ :=
  ∑ x, ∑ y, P.weight x * P.weight y * P.cost x y

noncomputable def mainTerm {A : Type} [Fintype A] (P : SequenceLaw A) (x : A) : ℝ :=
  (∑ y, P.weight y * P.cost x y) - mean P

noncomputable def interaction {A : Type} [Fintype A] (P : SequenceLaw A) (x y : A) : ℝ :=
  P.cost x y - mean P - mainTerm P x - mainTerm P y

noncomputable def variance₁ {A : Type} [Fintype A] (P : SequenceLaw A) : ℝ :=
  ∑ x, P.weight x * mainTerm P x ^ 2

noncomputable def variance₂ {A : Type} [Fintype A] (P : SequenceLaw A) : ℝ :=
  ∑ x, ∑ y, P.weight x * P.weight y * interaction P x y ^ 2

def degree {n : ℕ} (edges : Finset (Fin n × Fin n)) (x : Fin n) : ℕ :=
  (edges.filter (fun e => e.1 = x ∨ e.2 = x)).card

noncomputable def average {A : Type} [Fintype A] {n : ℕ} (P : SequenceLaw A)
    (f : (Fin n → A) → ℝ) : ℝ := ∑ x : Fin n → A, (∏ i, P.weight (x i)) * f x

noncomputable def pathScore {A : Type} [Fintype A] {n : ℕ} (P : SequenceLaw A)
    (edges : Finset (Fin n × Fin n)) (obs : Fin n → A) : ℝ :=
  ∑ e ∈ edges, P.cost (obs e.1) (obs e.2)

noncomputable def cov {A : Type} [Fintype A] {n : ℕ} (P : SequenceLaw A)
    (f g : (Fin n → A) → ℝ) : ℝ :=
  average P (fun x => (f x - average P f) * (g x - average P g))


open scoped BigOperators

theorem exact_energies (n : ℕ) (hn : 0 < n) :
    energy n (initial n) = 10*n ∧ energy n (bad n) = 2*n ∧
    energy n (good n) = -5*(n : ℝ) ∧
    (∀ A, fits n A → energy n (good n) ≤ energy n A ∧
      (energy n A = energy n (good n) → A = good n)) := by
  sorry

theorem crossing (n : ℕ) {A B : Alignment} (ha : 0 < alanine n A)
    (hb : 0 < tryptophan n B) {states : List Alignment} (path : Route n A B states) :
    ∃ C ∈ states, alanine n C = 0 ∧ tryptophan n C = 0 ∧ energy n C = 18*n := by
  sorry

theorem every_route_height (n : ℕ) {A B : Alignment} (ha : fits n A) (hb : fits n B) :
    Reach 3 n A B (18*n) := by
  sorry

theorem exact_depth (n : ℕ) (hn : 0 < n) :
    depth n (bad n) = 16*n ∧
    sSup {d | ∃ A, fits n A ∧ A ≠ good n ∧ d = depth n A} = 16*n := by
  sorry

theorem gap_interval (n : ℕ) (hn : 0 < n) {γ : ℝ} (g₀ : 5/3 < γ) (g₁ : γ < 25/6) :
    (∀ A, fits n A → cost γ n (good n) ≤ cost γ n A ∧
      (cost γ n A = cost γ n (good n) → A = good n)) ∧
    (∀ A states, 0 < tryptophan n A → Route n (initial n) A states →
      ∃ C ∈ states, cost γ n C ≥ 6*γ*n - 2*n*max 0 (2*γ-6)) := by
  sorry

theorem finite_cooling {S : Type} [Fintype S] (K : CoolingLaw S)
    (x : S) {u : ℝ} (above : K.energy x < u) (t : ℕ) :
    hitProb K x u t ≤ min 1
      (t * higherStates K u *
        Real.exp (-(K.β 0 * (u - K.energy x)))) := by
  sorry

theorem path_count (n : ℕ) : ((grid n).card : ℝ) ≤ (1 + Real.sqrt 2)^(6*n) := by
  sorry

theorem move_budget (n : ℕ) {states : List Alignment}
    (path : Route n (initial n) (good n) states) :
    n ≤ states.length - 1 := by
  sorry

theorem edit_loss (n : ℕ) (r : ℝ) (hr : 1 ≤ r) {A : Alignment}
    (fitsA : fits n A) (noWW : tryptophan n A = 0) :
    n / (2 + 4/r) ≤ historyDistance n r A (good n) := by
  sorry

theorem optimal_replication (a b n : ℕ) (hn : 0 < n) :
    replicateRows a n (merged a b n) ∧
    ∀ A : MultiAlignment (a+b), replicateRows a n A →
      sumPairs (merged a b n) ≤ sumPairs A := by
  sorry

theorem shared_residue_covariance {A : Type} [Fintype A] {n : ℕ} (P : SequenceLaw A)
    (E F : Finset (Fin n × Fin n))
    (hE : ∀ e ∈ E, e.1 < e.2) (hF : ∀ e ∈ F, e.1 < e.2) :
    cov P (pathScore P E) (pathScore P F) =
      variance₁ P * (∑ i : Fin n, (degree E i : ℝ) * degree F i) +
      variance₂ P * ((E ∩ F).card : ℝ) := by
  sorry

end PolymerBarrierChallenge
