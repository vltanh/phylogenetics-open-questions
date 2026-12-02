import Mathlib

namespace StarPivotChallenge

open scoped BigOperators

structure BranchParams where
  newbornLoop : ℝ
  extinct : ℝ
  survives : ℝ

noncomputable def BranchParams.newbornOnly (p : BranchParams) : ℝ :=
  1 - p.survives - p.extinct

inductive Family where
  | extinct
  | survived (newborns : ℕ)
  | born (extra : ℕ)
  deriving DecidableEq

def Family.newborns : Family → ℕ
  | .extinct => 0
  | .survived count => count
  | .born extra => extra + 1

def Family.survival : Family → Bool
  | .survived _ => true
  | _ => false

structure Trace where
  immortal : ℕ
  mortal : List Family
  deriving DecidableEq

noncomputable def geometricRun {A : Type} (p : BranchParams) (bg : A → ℝ) (count : ℕ)
    (y : List A) : ℝ :=
  (1 - p.newbornLoop) * p.newbornLoop ^ count * ((y.take count).map bg).prod

noncomputable def mortalWeight {A : Type} (p : BranchParams) (bg : A → ℝ) (sub : A → A → ℝ) :
    List A → List Family → List A → ℝ
  | [], [], [] => 1
  | a :: x, .extinct :: rest, y =>
    p.extinct * mortalWeight p bg sub x rest y
  | a :: x, .survived count :: rest, b :: y =>
    if count ≤ y.length then
      p.survives * sub a b * geometricRun p bg count y *
        mortalWeight p bg sub x rest (y.drop count)
    else 0
  | a :: x, .born extra :: rest, b :: y =>
    if extra ≤ y.length then
      p.newbornOnly * bg b * geometricRun p bg extra y *
        mortalWeight p bg sub x rest (y.drop extra)
    else 0
  | _, _, _ => 0

noncomputable def traceWeight {A : Type} (p : BranchParams) (bg : A → ℝ) (sub : A → A → ℝ)
    (x y : List A) (h : Trace) : ℝ :=
  if h.immortal ≤ y.length then
    geometricRun p bg h.immortal y * mortalWeight p bg sub x h.mortal (y.drop h.immortal)
  else 0

def boundedFamilies (maxRun : ℕ) : ℕ → List (List Family)
  | 0 => [[]]
  | length + 1 =>
    let choices := .extinct :: ((List.range (maxRun + 1)).map Family.survived ++
      (List.range (maxRun + 1)).map Family.born)
    choices.flatMap fun h => (boundedFamilies maxRun length).map (h :: ·)

def boundedTraces (l n : ℕ) : List Trace :=
  (List.range (n + 1)).flatMap fun m =>
    (boundedFamilies n l).map fun h => ⟨m, h⟩

-- A fuel-unfolded version of the defining recursion, with true for G and false for F.
-- Memoized evaluation by (j,q,phase) is the algorithm described in the paper.
noncomputable def suffix {A : Type} (p : BranchParams) (bg : A → ℝ) (sub : A → A → ℝ) :
    ℕ → Bool → List A → List A → ℝ
  | 0, _, _, _ => 0
  | fuel + 1, true, x, [] => (1 - p.newbornLoop) * suffix p bg sub fuel false x []
  | fuel + 1, true, x, b :: y =>
    (1 - p.newbornLoop) * suffix p bg sub fuel false x (b :: y) +
      p.newbornLoop * bg b * suffix p bg sub fuel true x y
  | fuel + 1, false, [], [] => 1
  | fuel + 1, false, [], _ :: _ => 0
  | fuel + 1, false, a :: x, [] => p.extinct * suffix p bg sub fuel false x []
  | fuel + 1, false, a :: x, b :: y =>
    p.extinct * suffix p bg sub fuel false x (b :: y) +
      p.survives * sub a b * suffix p bg sub fuel true x y +
      p.newbornOnly * bg b * suffix p bg sub fuel true x y

noncomputable def branchLikelihood {A : Type} (p : BranchParams) (bg : A → ℝ) (sub : A → A → ℝ)
    (x y : List A) : ℝ :=
  suffix p bg sub (2 * x.length + y.length + 2) true x y

def familyMasks {k : ℕ} (family : Fin k → Family) : List (Bool × Finset (Fin k)) :=
  let survivor := Finset.univ.filter fun i => (family i).survival = true
  let bound := ∑ i, (family i).newborns
  let newborns := (List.range bound).filterMap fun j =>
    let mask := Finset.univ.filter fun i => j < (family i).newborns
    if mask.Nonempty then some (false, mask) else none
  (if survivor.Nonempty then [(true, survivor)] else []) ++ newborns

def markedMasks {k : ℕ} (l : ℕ) (h : Fin k → Trace) : List (Bool × Finset (Fin k)) :=
  familyMasks (fun i =>
    if (h i).immortal = 0 then .extinct else .born ((h i).immortal - 1)) ++
  (List.range l).flatMap fun j =>
    familyMasks (fun i => ((h i).mortal[j]?).getD .extinct)

def law {X : Type} (q : X → ℝ) : Prop :=
  (∀ x, 0 ≤ q x) ∧ Summable q ∧ (∑' x, q x) = 1

noncomputable def pivotWeight {X : Type} {k : ℕ} (ell : Fin k → X → ℝ)
    (pivot : Fin k) (x : X) : ℝ :=
  ∏ i ∈ Finset.univ.erase pivot, ell i x

noncomputable def evidence {X : Type} (q w : X → ℝ) : ℝ :=
  ∑' x, q x * w x

noncomputable def posterior {X : Type} (q w : X → ℝ) (x : X) : ℝ :=
  q x * w x / evidence q w

noncomputable def traceConditional {X H : Type} {k : ℕ}
    (ell : Fin k → X → ℝ) (trace : Fin k → X → H → ℝ)
    (x : X) (h : Fin k → H) : ℝ :=
  ∏ i, trace i x (h i) / ell i x

noncomputable def accepted {X : Type} (q w : X → ℝ) (x z : X) : ℝ :=
  q z * min 1 (w z / w x)

noncomputable def kernel {X : Type} [DecidableEq X] (q w : X → ℝ) (x z : X) : ℝ :=
  accepted q w x z + if x = z then 1 - ∑' r, accepted q w x r else 0

noncomputable def evolve {X : Type} (K : X → X → ℝ) : ℕ → (X → ℝ) → X → ℝ
  | 0, initial => initial
  | steps + 1, initial => fun z => ∑' x, evolve K steps initial x * K x z

noncomputable def tv {X : Type} (a b : X → ℝ) : ℝ :=
  (∑' x, |a x - b x|) / 2

end StarPivotChallenge

namespace StarPivotChallenge

open scoped BigOperators

theorem branch_recursion {A : Type} (p : BranchParams) (bg : A → ℝ)
    (sub : A → A → ℝ) (x y : List A) :
    branchLikelihood p bg sub x y =
      ((boundedTraces x.length y.length).map (traceWeight p bg sub x y)).sum := by
  sorry

theorem extinct_family_factor {k : ℕ} (delta : Fin k → ℝ) (rho : ℝ)
    (hρ : 0 ≤ rho ∧ rho < 1) (hδ : ∀ i, 0 ≤ delta i ∧ delta i ≤ 1) :
    (∑' r : ℕ, (rho * ∏ i, delta i) ^ r) = 1 / (1 - rho * ∏ i, delta i) := by
  sorry

theorem marked_consumption {k l : ℕ} (h : Fin k → Trace)
    (hlen : ∀ i, (h i).mortal.length = l) (i : Fin k) :
    ((markedMasks l h).filter fun col => decide (i ∈ col.2)).length =
      (h i).immortal + (((h i).mortal).map fun f =>
        f.newborns + if f.survival then 1 else 0).sum := by
  sorry

theorem pivot_factorization {X : Type} {k : ℕ} (p0 : X → ℝ)
    (ell : Fin k → X → ℝ) (pivot : Fin k) (m : ℝ) (q : X → ℝ)
    (hm : 0 < m) (hq : ∀ x, m * q x = p0 x * ell pivot x) (x : X) :
    p0 x * (∏ i, ell i x) = m * (q x * pivotWeight ell pivot x) := by
  sorry

theorem augmented_weight {X H : Type} {k : ℕ}
    (p0 q : X → ℝ) (ell : Fin k → X → ℝ) (trace : Fin k → X → H → ℝ)
    (pivot : Fin k) (m : ℝ) (hm : 0 < m)
    (hq : ∀ x, m * q x = p0 x * ell pivot x)
    (hEll : ∀ i x, 0 < ell i x)
    (x : X) (h : Fin k → H) :
    posterior q (pivotWeight ell pivot) x * traceConditional ell trace x h =
      (p0 x * ∏ i, trace i x (h i)) / (m * evidence q (pivotWeight ell pivot)) := by
  sorry

theorem kernel_law {X : Type} [Countable X] [DecidableEq X]
    (q w : X → ℝ) (hq : law q) (hw : ∀ x, 0 < w x ∧ w x ≤ 1) (x : X) :
    law (kernel q w x) := by
  sorry

theorem detailed_balance {X : Type} [Countable X] [DecidableEq X]
    (q w : X → ℝ) (hq : law q) (hw : ∀ x, 0 < w x ∧ w x ≤ 1) (x z : X) :
    posterior q w x * kernel q w x z = posterior q w z * kernel q w z x := by
  sorry

theorem kernel_minorization {X : Type} [Countable X] [DecidableEq X]
    (q w : X → ℝ) (hq : law q) (hw : ∀ x, 0 < w x ∧ w x ≤ 1) (x z : X) :
    evidence q w * posterior q w z ≤ kernel q w x z := by
  sorry

theorem tv_convergence {X : Type} [Countable X] [DecidableEq X]
    (q w initial : X → ℝ) (hq : law q) (hinit : law initial)
    (hw : ∀ x, 0 < w x ∧ w x ≤ 1) (s : ℕ) :
    tv (evolve (kernel q w) s initial) (posterior q w) ≤ (1 - evidence q w) ^ s := by
  sorry

theorem augmented_balance {X H : Type} [Countable X] [DecidableEq X] [Countable H]
    (q w : X → ℝ) (hq : law q) (hw : ∀ x, 0 < w x ∧ w x ≤ 1)
    (refresh : X → H → ℝ) (hr : ∀ x, law (refresh x)) (u v : X × H) :
    (posterior q w u.1 * refresh u.1 u.2) * (kernel q w u.1 v.1 * refresh v.1 v.2) =
    (posterior q w v.1 * refresh v.1 v.2) * (kernel q w v.1 u.1 * refresh u.1 u.2) := by
  sorry

theorem tv_trace_refresh {X H : Type} [Countable X] [Countable H] (a b : X → ℝ)
    (ha : law a) (hb : law b) (refresh : X → H → ℝ) (hr : ∀ x, law (refresh x)) :
    tv (fun u : X × H => a u.1 * refresh u.1 u.2)
       (fun u : X × H => b u.1 * refresh u.1 u.2) = tv a b := by
  sorry

end StarPivotChallenge
