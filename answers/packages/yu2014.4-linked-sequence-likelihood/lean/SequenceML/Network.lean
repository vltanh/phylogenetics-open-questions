module

public import SequenceML.Spectrum

set_option autoImplicit false

@[expose] public section

namespace SequenceML
noncomputable section
open Finset
open scoped Classical

variable {n s v : ℕ} {P : Type}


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
  clock : Fin v → Vertex v → Clock
  length : Fin v → Vertex v → P
  inherit : Fin v → P
  root : Clock

structure Settings (v : ℕ) where
  duration : Fin v → Vertex v → ℝ
  gamma : Fin v → ℝ

def Encoded (d : Design v P) (w : Settings v) (x : P → ℝ) :=
  (∀ i p, x (d.length i p) = Real.exp (-w.duration i p / (d.clock i p).D)) ∧
  (∀ i, x (d.inherit i) = w.gamma i)

def parameters (d : Design v P) (x : P → ℝ) : Settings v where
  duration i p := -((d.clock i p).D:ℝ) * Real.log (x (d.length i p))
  gamma i := x (d.inherit i)

def allowed (d : Design v P) (x : P → ℝ) :=
  (∀ i p, x (d.length i p) ∈ Set.Ioc (0:ℝ) 1) ∧
  (∀ i, x (d.inherit i) ∈ Set.Icc (0:ℝ) 1)

abbrev State (n v : ℕ) := Vertex v → Forest n

def leaf (i : Fin n) : Block n := fun j => if i = j then 1 else 0

def initial (atNode : Fin n → Vertex v) : State n v :=
  fun a => ((List.ofFn (fun i : Fin n => i)).filter fun i => decide (atNode i = a)).map leaf

def push (H : State n v) (p : Vertex v) (F : Forest n) : State n v :=
  Function.update H p (H p ++ F)

def clear (H : State n v) (i : Fin v) : State n v :=
  Function.update H i.castSucc []

def route {R : Type} [CommRing R] (g : R) (V : Forest n → Forest n → R) :
    Forest n → Forest n → Forest n → R
  | [], L, M => V L M
  | b::F, L, M => g * route g V F (b::L) M + (1-g)*route g V F L (b::M)

abbrev Law (n v : ℕ) := State n v → Trace n → ℝ

abbrev Table (n s v : ℕ) (P : Type) := Alignment n s → State n v → Poly P

def send (d : Design v P) (w : Settings v) (i : Fin v) (p : Vertex v)
    (V : Law n v) (F : Forest n) (H : State n v) : Trace n → ℝ :=
  finiteEdge (d.clock i p) (fun G => V (push H p G)) F.length F (w.duration i p)

def sendPoly (d : Design v P) (i : Fin v) (p : Vertex v) (B : Table n s v P)
    (F : Forest n) (r : Alignment n s) (H : State n v) : Poly P :=
  through (expandEdge (d.clock i p) r (fun G => B r (push H p G)) F.length F) (d.length i p)

def step (N : Network v) (d : Design v P) (w : Settings v) (i : Fin v)
    (V : Law n v) (H : State n v) (tr : Trace n) : ℝ :=
  let start := clear H i
  let F := H i.castSucc
  match N.parents i with
  | .single p => send d w i p V F start tr
  | .pair p q => route (w.gamma i)
    (fun L M => send d w i p (send d w i q V M) L start tr) F [] []

def stepPoly (N : Network v) (d : Design v P) (i : Fin v)
    (B : Table n s v P) (r : Alignment n s) (H : State n v) : Poly P :=
  let start := clear H i
  let F := H i.castSucc
  match N.parents i with
  | .single p => sendPoly d i p B F r start
  | .pair p q => route (MvPolynomial.X (d.inherit i))
    (fun L M => sendPoly d i p (sendPoly d i q B M) L r start) F [] []

def finalLaw (c : Clock) (o : Alignment n s) (H : State n v) : Trace n → ℝ :=
  let F := H (Fin.last v)
  ancestral c o F.length F

def finalPoly (c : Clock) (o r : Alignment n s) (H : State n v) : Poly P :=
  let F := H (Fin.last v)
  MvPolynomial.C (linearWeight o r * rootFactor c r F.length F)

def schedule (v : ℕ) := List.ofFn (fun i : Fin v => i)

def likelihood (N : Network v) (d : Design v P) (w : Settings v)
    (atNode : Fin n → Vertex v) (o : Alignment n s) : ℝ :=
  (schedule v).foldr (step N d w) (finalLaw d.root o) (initial atNode) []

def polynomial (N : Network v) (d : Design v P)
    (atNode : Fin n → Vertex v) (o : Alignment n s) : Poly P :=
  ∑ r, (schedule v).foldr (stepPoly N d) (finalPoly d.root o) r (initial atNode)

structure Locus (v : ℕ) (P : Type) where
  samples : ℕ
  sites : ℕ
  observed : Alignment samples sites
  atNode : Fin samples → Vertex v
  design : Design v P

def Locus.score (N : Network v) (x : P → ℝ) (l : Locus v P) :=
  likelihood N l.design (parameters l.design x) l.atNode l.observed

def Locus.compile (N : Network v) (l : Locus v P) :=
  polynomial N l.design l.atNode l.observed

def joint (N : Network v) (x : P → ℝ) (ls : List (Locus v P)) :=
  (ls.map (Locus.score N x)).prod

def objective (N : Network v) (ls : List (Locus v P)) :=
  (ls.map (Locus.compile N)).prod

end
end SequenceML
