module

public import Mathlib

@[expose] public section

namespace BlockGibbs

noncomputable section
open scoped BigOperators

abbrev Support (r : ℕ) := Finset (Fin r)
abbrev Alignment (r : ℕ) := List (Support r)

structure Substitution (α : Type) [Fintype α] where
  joint : α → α → ℝ
  positive : ∀ x y, 0 < joint x y
  symmetric : ∀ x y, joint x y = joint y x
  normalized : ∑ x, ∑ y, joint x y = 1

variable {α : Type} [Fintype α]

def background (M : Substitution α) (a : α) : ℝ := ∑ b, M.joint a b

def conditional (M : Substitution α) (a b : α) : ℝ :=
  M.joint a b / background M a

def emission (M : Substitution α) (z : List α) : ℝ :=
  (∑ a : Fin z.length,
      background M (z.get a) *
        ∏ b : Fin z.length, if a = b then 1 else conditional M (z.get a) (z.get b)) /
    (z.length : ℝ)

def rowSingleton {r : ℕ} (a : Support r) (i : ℕ) : Prop :=
  a.card = 1 ∧ ∃ h ∈ a, h.val = i

def canonicalStep {r : ℕ} (a b : Support r) : Prop :=
  r ≠ 2 ∨ ¬ (rowSingleton a 1 ∧ rowSingleton b 0)

def rowLength {r : ℕ} (a : Alignment r) (h : Fin r) : ℕ :=
  (a.filter (fun c => decide (h ∈ c))).length

def legal {r : ℕ} (n : Fin r → ℕ) (a : Alignment r) : Prop :=
  (∀ c ∈ a, c.Nonempty) ∧ (∀ h, rowLength a h = n h) ∧
  ∀ e ∈ a.zip a.tail, canonicalStep e.1 e.2

def blockStart {r : ℕ} (a b : Support r) : ℕ :=
  if b.card ≥ 2 ∧ a ≠ b then 1 else 0

def blockCountFrom {r : ℕ} (p : Support r) : Alignment r → ℕ
  | [] => 0
  | a :: tail => blockStart p a + blockCountFrom a tail

def blockCount {r : ℕ} (a : Alignment r) : ℕ := blockCountFrom ∅ a

def complement {r : ℕ} (h : Fin r) (a : Alignment r) : Alignment r :=
  (a.map (fun c => c.erase h)).filter (fun c => decide c.Nonempty)

def columns {r : ℕ} : Alignment r → (Fin r → List α) → List (List α)
  | [], _ => []
  | c :: tail, obs =>
      ((List.finRange r).filterMap
        (fun h => if h ∈ c then (obs h).head? else none)) ::
        columns tail (fun h => if h ∈ c then (obs h).tail else obs h)

def likelihood {r : ℕ} (M : Substitution α) (obs : Fin r → List α)
    (a : Alignment r) : ℝ :=
  ((columns a obs).map (emission M)).prod

def sourceLikelihood (M : Substitution α) (obs : Fin 2 → List α)
    (a : Alignment 2) : ℝ :=
  (∏ h : Fin 2, ((obs h).map (background M)).prod) *
    ((columns a obs).map fun z => match z with
      | [x, y] => M.joint x y / (background M x * background M y)
      | _ => 1).prod

def posteriorWeight {r : ℕ} {Θ : Type} (M : Θ → Substitution α)
    (q : Θ → ℝ) (f : ℕ → ℝ) (obs : Fin r → List α)
    (a : Alignment r) (t : Θ) : ℝ :=
  q t * f (blockCount a) * likelihood (M t) obs a

inductive Move where
  | row | profile | joint
  deriving DecidableEq, Fintype

def moves {r : ℕ} (h : Fin r) (a : Alignment r) : List Move :=
  a.map fun c =>
    if h ∉ c then .profile else if c.card = 1 then .row else .joint

def inflate {r : ℕ} (h : Fin r) : List Move → Alignment r → Option (Alignment r)
  | [], [] => some []
  | [], _ :: _ => none
  | .row :: tail, b => (inflate h tail b).map ({h} :: ·)
  | .profile :: tail, c :: b => (inflate h tail b).map (c :: ·)
  | .joint :: tail, c :: b => (inflate h tail b).map (insert h c :: ·)
  | _ :: _, [] => none

def admissiblePath {r : ℕ} (n : Fin r → ℕ) (h : Fin r)
    (profile : Alignment r) (p : List Move) : Prop :=
  ∃ a, inflate h p profile = some a ∧ legal n a ∧ complement h a = profile

structure Prefix where
  i : ℕ
  j : ℕ
  last : Option Move
  k : ℕ
  deriving DecidableEq

def start : Prefix := ⟨0, 0, none, 0⟩

def nextSupport {r : ℕ} (h : Fin r) (b : Alignment r) (j : ℕ) : Move → Option (Support r)
  | .row => some {h}
  | .profile => b[j]?
  | .joint => b[j]?.map (insert h)

def previousSupport {r : ℕ} (h : Fin r) (b : Alignment r) (p : Prefix) : Support r :=
  (p.last.bind (nextSupport h b (p.j - 1))).getD ∅

def advance {r : ℕ} (h : Fin r) (b : Alignment r) (m : ℕ) (p : Prefix)
    (u : Move) : Option Prefix := by
  classical
  exact do
    let c ← nextSupport h b p.j u
    let old := previousSupport h b p
    let i := p.i + if u = .profile then 0 else 1
    let j := p.j + if u = .row then 0 else 1
    if i ≤ m ∧ j ≤ b.length ∧ canonicalStep old c then
      some ⟨i, j, some u, p.k + blockStart old c⟩
    else none

def labelsFor {r : ℕ} (h : Fin r) (b : Alignment r)
    (obs : Fin r → List α) (p : Prefix) (u : Move) : List α :=
  let extra := ((obs h)[p.i]?).toList
  let fixed := ((columns b obs)[p.j]?).getD []
  match u with
  | .row => extra
  | .profile => fixed
  | .joint => fixed ++ extra

def predecessors (s : Prefix) : List Prefix :=
  match s.last with
  | none => []
  | some u =>
    let i := s.i - if u = .profile then 0 else 1
    let j := s.j - if u = .row then 0 else 1
    let counts := if s.k = 0 then [0] else [s.k, s.k - 1]
    [none, some .row, some .profile, some .joint].flatMap
      (fun last => counts.map (fun k => ⟨i, j, last, k⟩))

def forward {r : ℕ} (M : Substitution α) (h : Fin r) (b : Alignment r)
    (obs : Fin r → List α) : ℕ → Prefix → ℝ
  | 0, s => if s = start then 1 else 0
  | fuel + 1, s =>
      if s = start then 1 else
      ((predecessors s).map fun p =>
        match s.last with
        | none => 0
        | some u => if advance h b (obs h).length p u = some s then
              forward M h b obs fuel p * emission M (labelsFor h b obs p u)
            else 0).sum

def terminalPartition {r : ℕ} (M : Substitution α) (h : Fin r) (b : Alignment r)
    (obs : Fin r → List α) (f : ℕ → ℝ) : ℝ :=
  let m := (obs h).length
  let fuel := m + b.length
  ([none, some Move.row, some Move.profile, some Move.joint].map fun last =>
    (List.range (fuel + 1) |>.map fun k =>
      forward M h b obs fuel ⟨m, b.length, last, k⟩ * f k).sum).sum

def prefixes {r : ℕ} (h : Fin r) (b : Alignment r) (m : ℕ) :
    Prefix → List Move → Option (List (Prefix × Move × Prefix))
  | _, [] => some []
  | p, u :: tail => do
      let s ← advance h b m p u
      let rest ← prefixes h b m s tail
      pure ((p, u, s) :: rest)

def tracebackMass {r : ℕ} (M : Substitution α) (h : Fin r) (b : Alignment r)
    (obs : Fin r → List α) (f : ℕ → ℝ) (a : Alignment r) : ℝ :=
  let m := (obs h).length
  let T := forward M h b obs (m + b.length)
  match prefixes h b m start (moves h a) with
  | none => 0
  | some path =>
      let last := (path.getLast?.map fun edge => edge.2.2).getD start
      T last * f last.k / terminalPartition M h b obs f *
        (path.map fun (p, u, s) => T p * emission M (labelsFor h b obs p u) / T s).prod

variable {Ω : Type} [Fintype Ω]

def heatBath (w : Ω → ℝ) (related : Ω → Ω → Prop) [DecidableRel related]
    (x y : Ω) : ℝ :=
  if related x y then w y / ∑ z, if related x z then w z else 0 else 0

def detached {r : ℕ} (obs : Fin r → List α) : Alignment r :=
  (List.finRange r).flatMap (fun h => List.replicate (obs h).length {h})

def scan {U : Type} [Fintype U] (p : U → ℝ) (w : Ω → ℝ)
    (rel : U → Ω → Ω → Prop) [∀ u, DecidableRel (rel u)] (x y : Ω) : ℝ :=
  ∑ u, p u * heatBath w (rel u) x y

def kernelPower (K : Ω → Ω → ℝ) : ℕ → Ω → Ω → ℝ
  | 0, x, y => by classical exact if x = y then 1 else 0
  | n+1, x, y => ∑ z, kernelPower K n x z * K z y

end

end BlockGibbs
