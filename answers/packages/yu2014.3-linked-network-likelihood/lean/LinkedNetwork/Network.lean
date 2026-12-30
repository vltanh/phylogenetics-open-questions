module

public import LinkedNetwork.Genome

set_option autoImplicit false

@[expose] public section

namespace LinkedNetwork
noncomputable section
open Finset
open scoped Classical

abbrev Vertex (v : ℕ) := Fin (v+1)

inductive Parents (v : ℕ) where
  | single (p : Vertex v)
  | pair (p q : Vertex v)

variable {n b v : ℕ}

def Parents.after (i : Fin v) : Parents v → Prop
  | .single p => i.castSucc < p
  | .pair p q => i.castSucc < p ∧ i.castSucc < q ∧ p ≠ q

structure Network (n v : ℕ) where
  sample : Fin n → ℕ
  origin : ℕ → Vertex v
  parents : Fin v → Parents v
  older : ∀ i, (parents i).after i

structure Settings (n b v : ℕ) where
  dna : Scheme n b
  time : Fin v → Vertex v → ℝ
  gamma : Fin v → ℝ
  nonneg : ∀ i p, 0 ≤ time i p
  valid : ∀ i, gamma i ∈ Set.Icc (0:ℝ) 1

def stop (p : ℕ) : Place := (p,p)

def start (N : Network n v) : State n where
  live _ := true
  family := N.sample
  place k := stop (N.origin (N.sample k)).val
  bases _ := 0

def relocate (a c : Place) (S : State n) : State n :=
  { S with place := fun k => if S.place k = a then c else S.place k }

def board (i : Fin v) (p : Vertex v) (j : Fin n) (S : State n) : State n :=
  if leader S j ∧ S.place j = stop i.val then
    { S with place := fun k => if same S j k then (i.val,p.val) else S.place k }
  else S

inductive Action (n v : ℕ) where
  | travel (i : Fin v) (p : Vertex v)
  | route (i : Fin v) (p q : Vertex v) (j : Fin n)
  | shift (a c : Place)

def branch (i : Fin v) (p : Vertex v) : List (Action n v) :=
  [.travel i p, .shift (i.val,p.val) (stop p.val)]

def visit (N : Network n v) (i : Fin v) : List (Action n v) :=
  match N.parents i with
  | .single p => .shift (stop i.val) (i.val,p.val) :: branch i p
  | .pair p q => List.ofFn (fun j : Fin n => Action.route i p q j) ++
      branch i p ++ branch i q

def schedule (N : Network n v) :=
  (List.ofFn (fun i : Fin v => i)).flatMap (visit N)

def mean (w : Settings n b v) (i : Fin v) (p : Vertex v) :=
  clock w.dna * w.time i p

def phase (w : Settings n b v) : Action n v → Stage (State n)
  | .travel i p => .arc (mean w i p) (jump w.dna (fun a => a = (i.val,p.val)))
  | .route i p q j => .instant (coin (w.gamma i) (board i p j) (board i q j))
  | .shift a c => .instant (move (relocate a c))

def plan (N : Network n v) (w : Settings n b v) := (schedule N).map (phase w)

def likelihood (N : Network n v) (w : Settings n b v) (Y : Data n) :=
  exactPlan (plan N w) (infinity w.dna Y) (start N)

def score (N : Network n v) (w : Settings n b v) (Y : Data n) (m k : ℕ) :=
  approxPlan m (plan N w) (steps (root w.dna) k (observed Y)) (start N)

def radius (N : Network n v) (w : Settings n b v) (m k : ℕ) :=
  budget m (plan N w) + residual w.dna k

structure Candidate (n : ℕ) where
  b : ℕ
  v : ℕ
  N : Network n v
  w : Settings n b v

def Candidate.value (Y : Data n) (c : Candidate n) := likelihood c.N c.w Y

def Candidate.fit (Y : Data n) (m k : ℕ) (c : Candidate n) := score c.N c.w Y m k

def Candidate.error (m k : ℕ) (c : Candidate n) := radius c.N c.w m k

def separate (S : State n) := ∀ i j,
  S.family i = S.family j → S.place i = S.place j

def assign (i : Fin v) (σ : Fin n → Vertex v) (A : List (Fin n)) (S : State n) :=
  A.foldl (fun H j => board i (σ j) j H) S

end
end LinkedNetwork
