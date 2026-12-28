module

public import WholeGeneML.Coalescent

set_option autoImplicit false

@[expose] public section

namespace WholeGeneML
noncomputable section
open Finset
open scoped Classical

variable {n v : ℕ} {P : Type}

abbrev Vertex (v : ℕ) := Fin (v+1)

inductive Parents (v : ℕ) where
  | single (p : Vertex v)
  | pair (p q : Vertex v)

def Parents.after (a : Fin v) : Parents v → Prop
  | .single p => a.castSucc < p
  | .pair p q => a.castSucc < p ∧ a.castSucc < q ∧ p ≠ q

structure Network (v : ℕ) where
  parents : Fin v → Parents v
  older : ∀ i, (parents i).after i

structure Design (v : ℕ) (P : Type) where
  branch : Fin v → Vertex v → P
  inheritance : Fin v → P

structure Settings (v : ℕ) where
  duration : Fin v → Vertex v → ℝ
  gamma : Fin v → ℝ

def encoded (d : Design v P) (w : Settings v) (x : P → ℝ) :=
  (∀ i p, x (d.branch i p) = Real.exp (-w.duration i p)) ∧
  (∀ i, x (d.inheritance i) = w.gamma i)

def parameters (d : Design v P) (x : P → ℝ) : Settings v where
  duration i p := -Real.log (x (d.branch i p))
  gamma i := x (d.inheritance i)

def valid (d : Design v P) (x : P → ℝ) :=
  cube x ∧ ∀ i p, 0 < x (d.branch i p)

abbrev State (n v : ℕ) := Vertex v → Forest n
abbrev Continuation (n v : ℕ) (R : Type) := State n v → R

def initial (atNode : Fin n → Vertex v) : State n v :=
  fun a => ((List.ofFn (fun i : Fin n => i)).filter fun i => decide (atNode i = a)).map Tree.leaf

def push (H : State n v) (p : Vertex v) (F : Forest n) : State n v :=
  Function.update H p (H p ++ F)

def clear (H : State n v) (i : Fin v) : State n v :=
  Function.update H i.castSucc []

def route {R : Type} (branch : R → R → R) (V : Forest n → Forest n → R) :
    Forest n → Forest n → Forest n → R
  | [], L, M => V L M
  | b::F, L, M => branch (route branch V F (b::L) M) (route branch V F L (b::M))

def choose (p : ℝ) (a b : ℝ) := p*a + (1-p)*b

def send (w : Settings v) (i : Fin v) (p : Vertex v)
    (V : Continuation n v ℝ) (F : Forest n) (H : State n v) : ℝ :=
  finiteEdge (fun G => V (push H p G)) F.length F (w.duration i p)

def sendCode (d : Design v P) (i : Fin v) (p : Vertex v)
    (B : Continuation n v (Circuit P)) (F : Forest n) (H : State n v) :=
  draw (d.branch i p) (rate F) (curve (fun G => B (push H p G)) F.length F)

def step {R : Type} (N : Network v) (branch : Fin v → R → R → R)
    (travel : Fin v → Vertex v → Continuation n v R → Forest n → State n v → R)
    (i : Fin v) (V : Continuation n v R) (H : State n v) : R :=
  let base := clear H i
  let F := H i.castSucc
  match N.parents i with
  | .single p => travel i p V F base
  | .pair p q => route (branch i)
    (fun L M => travel i p (travel i q V M) L base) F [] []

def schedule (v : ℕ) := List.ofFn (fun i : Fin v => i)

def likelihood (N : Network v) (w : Settings v) (samples : Fin n → Vertex v)
    (T : Topology n) :=
  (schedule v).foldr (step N (fun i => choose (w.gamma i)) (send w))
    (fun H => let F := H (Fin.last v)
              ancestral T F.length F) (initial samples)

def compile (N : Network v) (d : Design v P) (samples : Fin n → Vertex v)
    (T : Topology n) :=
  (schedule v).foldr (step N (fun i => Circuit.draw (d.inheritance i)) (sendCode d))
    (fun H => let F := H (Fin.last v)
              root T F.length F) (initial samples)

structure Locus (v : ℕ) (P : Type) where
  n : ℕ
  samples : Fin n → Vertex v
  trees : List (Topology n)
  present : trees ≠ []
  design : Design v P

def Locus.score (N : Network v) (x : P → ℝ) (l : Locus v P) :=
  (l.trees.map (likelihood N (parameters l.design x) l.samples)).sum / l.trees.length

def Locus.code (N : Network v) (l : Locus v P) :=
  Circuit.div (addAll (l.trees.map (compile N l.design l.samples))) l.trees.length

structure Candidate (P : Type) where
  v : ℕ
  network : Network v
  loci : List (Locus v P)

def Candidate.validAt (c : Candidate P) (x : P → ℝ) :=
  ∀ l ∈ c.loci, valid l.design x

def Candidate.score (c : Candidate P) (x : P → ℝ) :=
  (c.loci.map (Locus.score c.network x)).prod

def Candidate.program (c : Candidate P) :=
  multiply (c.loci.map (Locus.code c.network))

end
end WholeGeneML
