import Mathlib

open scoped BigOperators
open MeasureTheory

namespace TrajectoryMCMC

inductive Event where
  | insert (position length : ℕ)
  | delete (position length : ℕ)
  deriving DecidableEq

abbrev Path := List Event

def nextLength (n : ℕ) : Event → Option ℕ
  | .insert j k => if 0 < k ∧ j ≤ n then some (n + k) else none
  | .delete j k => if 0 < k ∧ j + k ≤ n then some (n - k) else none

def inverse : Event → Event
  | .insert j k => .delete j k
  | .delete j k => .insert j k

def endLength (n : ℕ) : Path → Option ℕ
  | [] => some n
  | e :: es => (nextLength n e).bind (fun a => endLength a es)

def ownerStep (owners : List (Option ℕ)) : Event → Option (List (Option ℕ))
  | .insert j k =>
      if 0 < k ∧ j ≤ owners.length then
        some (owners.take j ++ List.replicate k none ++ owners.drop j)
      else none
  | .delete j k =>
      if 0 < k ∧ j + k ≤ owners.length then
        some (owners.take j ++ owners.drop (j + k))
      else none

def ownerPath (owners : List (Option ℕ)) : Path → Option (List (Option ℕ))
  | [] => some owners
  | e :: es => (ownerStep owners e).bind (fun row => ownerPath row es)

def owners (n : ℕ) (path : Path) : Option (List (Option ℕ)) :=
  ownerPath ((List.range n).map some) path

structure RateLaw where
  eventRate : ℕ → Event → ℝ
  exitRate : ℕ → ℝ
  validRate : ∀ {n e m}, nextLength n e = some m → 0 < eventRate n e
  invalidRate : ∀ {n e}, nextLength n e = none → eventRate n e = 0
  total : ∀ n, HasSum (eventRate n) (exitRate n)
  exitPos : ∀ n, 0 < exitRate n

noncomputable def lengthPrior (γ : ℝ) (n : ℕ) : ℝ := (1 - γ) * γ ^ n

noncomputable def endMultiplier (r : ℝ) (flanks : Bool) (rest position : ℕ) : ℝ :=
  if flanks then
    1 / (1 - r) ^ ((if position = 0 then 1 else 0) + (if position = rest then 1 else 0) : ℕ)
  else 1

noncomputable def longRate (μ r γ : ℝ) (flanks : Bool) (n : ℕ) (e : Event) : ℝ :=
  match nextLength n e with
  | none => 0
  | some m =>
      match e with
      | .insert j k => μ * (1 - r)^2 * r^(k-1) * endMultiplier r flanks n j * γ^k
      | .delete j k => μ * (1 - r)^2 * r^(k-1) * endMultiplier r flanks m j

noncomputable def jumpProduct (M : RateLaw) (n : ℕ) : Path → ℝ
  | [] => 1
  | e :: es =>
      match nextLength n e with
      | none => 0
      | some m => M.eventRate n e / M.exitRate n * jumpProduct M m es

noncomputable def bridgeMass (M : RateLaw) (ρ : ℝ) (a z : ℕ) (path : Path) : ℝ :=
  if endLength a path = some z then
    let full := (1 - ρ) * ρ ^ path.length * jumpProduct M a path
    let prefix := path.dropLast
    let closure := match path, endLength a prefix with
      | [], _ => 0
      | _ :: _, some n =>
          if n = z then 0 else
            (1 - ρ) * ρ ^ prefix.length * jumpProduct M a prefix / ((min n z : ℕ) + 1 : ℝ)
      | _, none => 0
    full + closure
  else 0

/-- Appendix A, Eq. (21) with the event-rate product placed outside the integral. -/
noncomputable def timeIntegral (t : ℝ) : List ℝ → ℝ
  | [] => 0
  | ζ :: zs =>
      if zs.isEmpty then Real.exp (-ζ * t)
      else ∫ u in (0 : ℝ)..t, Real.exp (-ζ * u) * timeIntegral (t - u) zs

noncomputable def pathFactors (M : RateLaw) (n : ℕ) : Path → Option (List ℝ × ℝ)
  | [] => some ([M.exitRate n], 1)
  | e :: es => (nextLength n e).bind fun m =>
      (pathFactors M m es).map fun p =>
        (M.exitRate n :: p.1, M.eventRate n e * p.2)

noncomputable def pathWeight (M : RateLaw) (t : ℝ) (n : ℕ) (path : Path) : ℝ :=
  match pathFactors M n path with
  | none => 0
  | some p => p.2 * timeIntegral t p.1

noncomputable def homogeneous (d : List ℝ) (degree : ℕ) : ℝ :=
  ∑ ks : Fin d.length → Fin (degree + 1),
    if (∑ i, (ks i).val) = degree then
      ∏ i, d[i.val]! ^ (ks i).val
    else 0

noncomputable def seriesTerm (ζ : List ℝ) (B t : ℝ) (degree : ℕ) : ℝ :=
  homogeneous (ζ.map (B - ·)) degree *
    ((ζ.length - 1).factorial : ℝ) * t ^ degree /
    ((ζ.length - 1 + degree).factorial : ℝ)

abbrev Vertices (n : ℕ) := Fin (n+1)
abbrev Letters (q : ℕ) := Fin (q+1)
abbrev Word (q : ℕ) := List (Letters q)

structure TreeModel (n q : ℕ) where
  parent : Vertices n → Vertices n
  parentEarlier : ∀ {v}, v ≠ 0 → parent v < v
  edgeTime : Vertices n → ℝ
  timePos : ∀ {v}, v ≠ 0 → 0 < edgeTime v
  rates : Vertices n → RateLaw
  letters : Letters q → ℝ
  lettersPos : ∀ a, 0 < letters a
  lettersSum : ∑ a, letters a = 1
  subst : Vertices n → Letters q → Letters q → ℝ
  substPos : ∀ v a b, 0 < subst v a b
  substRows : ∀ v a, ∑ b, subst v a b = 1
  substStationary : ∀ v b, ∑ a, letters a * subst v a b = letters b
  rootRatio : ℝ
  rootRatioRange : rootRatio ∈ Set.Ioo 0 1

structure State (n q : ℕ) where
  word : Vertices n → Word q
  path : Vertices n → Path
  deriving DecidableEq

def children {n q : ℕ} (M : TreeModel n q) (v : Vertices n) : Finset (Vertices n) :=
  Finset.univ.filter fun w => w ≠ 0 ∧ M.parent w = v

def incident {n q : ℕ} (M : TreeModel n q) (v : Vertices n) : Finset (Vertices n) :=
  children M v ∪ if v = 0 then ∅ else {v}

def internal {n q : ℕ} (M : TreeModel n q) : Finset (Vertices n) :=
  Finset.univ.filter fun v => (children M v).Nonempty

def valid {n q : ℕ} (M : TreeModel n q) (observed : Vertices n → Word q)
    (s : State n q) : Prop :=
  s.path 0 = [] ∧ (∀ v ∉ internal M, s.word v = observed v) ∧
  (∀ v ≠ 0, endLength (s.word (M.parent v)).length (s.path v) = some (s.word v).length)

noncomputable def letterFactor {n q : ℕ} (M : TreeModel n q) (v : Vertices n)
    (x y : Word q) (path : Path) : ℝ :=
  match owners x.length path with
  | none => 0
  | some ancestry =>
      if ancestry.length = y.length then
        ((ancestry.zip y).map fun (source,b) =>
          match source with
          | none => M.letters b
          | some j => M.subst v x[j]! b).prod
      else 0

noncomputable def posteriorWeight {n q : ℕ} (M : TreeModel n q)
    (observed : Vertices n → Word q) (s : State n q) : ℝ := by
  classical
  exact if valid M observed s then
    lengthPrior M.rootRatio (s.word 0).length * ((s.word 0).map M.letters).prod *
      ∏ v ∈ Finset.univ.erase 0,
        pathWeight (M.rates v) (M.edgeTime v) (s.word (M.parent v)).length (s.path v) *
          letterFactor M v (s.word (M.parent v)) (s.word v) (s.path v)
  else 0

def withWord {n q : ℕ} (s : State n q) (v : Vertices n) (word : Word q) : State n q :=
  { s with word := Function.update s.word v word }

def canonical {n q : ℕ} (s : State n q) (v : Vertices n) : State n q :=
  withWord s v (List.replicate (s.word v).length 0)

def sameOutside {n q : ℕ} (M : TreeModel n q) (v : Vertices n) (s t : State n q) : Prop :=
  (∀ w ≠ v, s.word w = t.word w) ∧ (∀ w ∉ incident M v, s.path w = t.path w)

noncomputable def collapsed {n q : ℕ} (M : TreeModel n q)
    (observed : Vertices n → Word q) (v : Vertices n) (s : State n q) : ℝ :=
  ∑ x : Fin (s.word v).length → Letters q,
    posteriorWeight M observed (withWord s v (List.ofFn x))

noncomputable def siteFactor {n q : ℕ} (M : TreeModel n q) (v : Vertices n)
    (s : State n q) (j : ℕ) (a : Letters q) : ℝ :=
  let incoming :=
    if v = 0 then M.letters a else
      match ((owners (s.word (M.parent v)).length (s.path v)).getD [])[j]? with
      | some (some i) => M.subst v (s.word (M.parent v))[i]! a
      | _ => M.letters a
  incoming * ∏ w ∈ children M v,
    ∏ k : Fin (s.word w).length,
      if ((owners (s.word v).length (s.path w)).getD [])[k.val]? = some (some j) then
        M.subst w a (s.word w)[k.val]!
      else 1

noncomputable def proposal {n q : ℕ} (M : TreeModel n q) (ρ : ℝ)
    (lengthMass : (Vertices n → Word q) → Vertices n → ℕ → ℝ)
    (v : Vertices n) (s t : State n q) : ℝ := by
  classical
  exact if sameOutside M v s t then
    lengthMass (withWord s v []).word v (t.word v).length *
      ∏ w ∈ incident M v, bridgeMass (M.rates w) ρ
        (t.word (M.parent w)).length (t.word w).length (t.path w)
  else 0

noncomputable def acceptedMass {n q : ℕ} (M : TreeModel n q) (ρ : ℝ)
    (observed : Vertices n → Word q)
    (lengthMass : (Vertices n → Word q) → Vertices n → ℕ → ℝ)
    (v : Vertices n) (s t : State n q) : ℝ :=
  min (proposal M ρ lengthMass v s t)
    (collapsed M observed v t * proposal M ρ lengthMass v t s /
      collapsed M observed v s)

noncomputable def starKernel {n q : ℕ} (M : TreeModel n q) (ρ : ℝ)
    (observed : Vertices n → Word q)
    (lengthMass : (Vertices n → Word q) → Vertices n → ℕ → ℝ)
    (v : Vertices n) (s t : State n q) : ℝ := by
  classical
  let x := canonical s v
  let y := canonical t v
  let take := acceptedMass M ρ observed lengthMass v x y
  let stay := if x = y then 1 -
    ∑' z : {z : State n q // canonical z v = z},
      acceptedMass M ρ observed lengthMass v x z.val else 0
  exact (take + stay) * posteriorWeight M observed t / collapsed M observed v y

def PositiveLengthLaw {n q : ℕ}
    (lengthMass : (Vertices n → Word q) → Vertices n → ℕ → ℝ) : Prop :=
  (∀ words v k, 0 < lengthMass words v k) ∧
    (∀ words v, HasSum (lengthMass words v) 1)

theorem longRate_detailedBalance
    {μ r γ : ℝ} (hμ : 0 < μ) (hr : r ∈ Set.Ioo 0 1) (hγ : γ ∈ Set.Ioo 0 1)
    (flanks : Bool) {n m : ℕ} {e : Event} (hvalid : nextLength n e = some m) :
    lengthPrior γ n * longRate μ r γ flanks n e =
      lengthPrior γ m * longRate μ r γ flanks m (inverse e) := by
  sorry

theorem bridge_normalized_and_positive
    (M : RateLaw) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 1) (a z : ℕ) :
    HasSum (bridgeMass M ρ a z) 1 ∧
      ∀ path : Path, endLength a path = some z → 0 < bridgeMass M ρ a z path := by
  sorry

theorem collapsed_letter_factors
    {n q : ℕ} (M : TreeModel n q) (observed : Vertices n → Word q)
    (v : Vertices n) (hv : v ∈ internal M) (s : State n q) (hs : valid M observed s)
    (x : Fin (s.word v).length → Letters q) :
    posteriorWeight M observed (withWord s v (List.ofFn x)) / collapsed M observed v s =
      ∏ j, siteFactor M v s j.val (x j) / (∑ a, siteFactor M v s j.val a) := by
  sorry

theorem star_reversible
    {n q : ℕ} (M : TreeModel n q) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 1)
    (observed : Vertices n → Word q)
    (lengthMass : (Vertices n → Word q) → Vertices n → ℕ → ℝ)
    (hMass : PositiveLengthLaw lengthMass)
    (v : Vertices n) (hv : v ∈ internal M)
    (s t : State n q) (hs : valid M observed s) (ht : valid M observed t) :
    HasSum (starKernel M ρ observed lengthMass v s) 1 ∧
    posteriorWeight M observed s * starKernel M ρ observed lengthMass v s t =
      posteriorWeight M observed t * starKernel M ρ observed lengthMass v t s := by
  sorry

theorem star_reaches_every_valid_state
    {n q : ℕ} (M : TreeModel n q) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 1)
    (observed : Vertices n → Word q)
    (lengthMass : (Vertices n → Word q) → Vertices n → ℕ → ℝ)
    (hMass : PositiveLengthLaw lengthMass)
    (s t : State n q) (hs : valid M observed s) (ht : valid M observed t) :
    Relation.ReflTransGen
      (fun x y => valid M observed x ∧ valid M observed y ∧
         ∃ v ∈ internal M, 0 < starKernel M ρ observed lengthMass v x y) s t ∧
    (∀ v ∈ internal M, 0 < starKernel M ρ observed lengthMass v s s) := by
  sorry

theorem timeIntegral_positive_series
    (ζ : List ℝ) (hζ : ζ ≠ []) {B t : ℝ} (ht : 0 ≤ t)
    (hB : ∀ x ∈ ζ, 0 ≤ x ∧ x ≤ B) :
    HasSum
      (fun m => (Real.exp (-B*t) * t ^ (ζ.length-1) / ((ζ.length-1).factorial : ℝ)) *
        seriesTerm ζ B t m)
      (timeIntegral t ζ) := by
  sorry

theorem trajectory_series_tail
    (ζ : List ℝ) (hζ : ζ ≠ []) {B t x : ℝ} (ht : 0 ≤ t)
    (hB : ∀ y ∈ ζ, 0 ≤ y ∧ y ≤ B ∧ (B-y)*t ≤ x)
    (hx : 0 ≤ x) (M : ℕ) (hM : x < (M : ℝ)+2) :
    (∑' k : ℕ, seriesTerm ζ B t (M + 1 + k)) ≤
      x ^ (M + 1) / ((M + 1).factorial : ℝ) / (1 - x / ((M : ℝ) + 2)) := by
  sorry

end TrajectoryMCMC
