module
public import Mathlib
public section

namespace AttachmentPairs

abbrev Taxa := Finset Nat
abbrev Arcs := Finset (Nat × Nat)
abbrev Triplet := Taxa × Nat
abbrev Profile := Finset Triplet

def WellFormed (X : Taxa) (T : Profile) : Prop :=
  ∀ t ∈ T, t.1 ⊆ X ∧ t.1.card = 3 ∧ t.2 ∈ t.1

def restrict (T : Profile) (B : Taxa) : Profile := T.filter (fun t => t.1 ⊆ B)

def connectedOn (E : Nat → Nat → Prop) (S : Taxa) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, Relation.ReflTransGen (fun u v => u ∈ S ∧ v ∈ S ∧ E u v) a b

def uncut (E : Nat → Nat → Prop) (S : Taxa) : Prop :=
  S.Nonempty ∧ connectedOn E S ∧ ∀ x ∈ S, connectedOn E (S.erase x)

structure Network where
  vertices : Taxa
  arcs : Arcs
  root : Nat
  leaf : Nat → Nat

def parents (F : Arcs) (v : Nat) : Taxa := (F.filter (fun e => e.2 = v)).image Prod.fst
def children (F : Arcs) (v : Nat) : Taxa := (F.filter (fun e => e.1 = v)).image Prod.snd

def Network.legal (N : Network) (X : Taxa) : Prop :=
  X.Nonempty ∧ N.root ∈ N.vertices ∧ X.image N.leaf ⊆ N.vertices ∧
  Set.InjOn N.leaf (X : Set Nat) ∧
  (∀ e ∈ N.arcs, e.1 ∈ N.vertices ∧ e.2 ∈ N.vertices) ∧
  (∃ r : Nat → Nat, ∀ e ∈ N.arcs, r e.1 < r e.2) ∧
  ∀ v ∈ N.vertices,
    let deg := ((parents N.arcs v).card, (children N.arcs v).card)
    if v = N.root then deg = (0, if X.card = 1 then 0 else 2) ∧
      (v ∈ X.image N.leaf ↔ X.card = 1)
    else if v ∈ X.image N.leaf then deg = (1,0)
    else deg = (1,2) ∨ deg = (2,1)

def Network.levelAtMost (N : Network) (k : Nat) : Prop :=
  ∀ B ⊆ N.vertices, 3 ≤ B.card →
    uncut (fun u v => (u,v) ∈ N.arcs ∨ (v,u) ∈ N.arcs) B →
    (B.filter (fun v => (parents N.arcs v).card = 2)).card ≤ k

def Network.switch (N : Network) (F : Arcs) : Prop :=
  F ⊆ N.arcs ∧ ∀ v ∈ N.vertices, v ≠ N.root → (parents F v).card = 1

def reachable (F : Arcs) := Relation.ReflTransGen (fun u v : Nat => (u,v) ∈ F)

def Network.displays (N : Network) (t : Triplet) : Prop :=
  ∃ F, N.switch F ∧ ∃ v ∈ N.vertices, ¬ reachable F v (N.leaf t.2) ∧
    ∀ x ∈ t.1, x ≠ t.2 → reachable F v (N.leaf x)

def Network.support (N : Network) (B : Taxa) : Prop :=
  uncut (fun u v => (u,v) ∈ N.arcs ∨ (v,u) ∈ N.arcs) B

def Network.blob (N : Network) (B : Taxa) : Prop :=
  B ⊆ N.vertices ∧ 3 ≤ B.card ∧ N.support B ∧
  ∀ C ⊆ N.vertices, B ⊆ C → N.support C → C = B

def Reduced (N : Network) : Prop :=
  ∀ B, N.blob B → 3 ≤ (N.arcs.filter (fun e => e.1 ∈ B ∧ e.2 ∉ B)).card

def rootsAt (N : Network) : Prop :=
  N.root ∈ N.vertices ∧ (∀ e ∈ N.arcs, e.1 ∈ N.vertices ∧ e.2 ∈ N.vertices) ∧
  (∃ h : Nat → Nat, ∀ e ∈ N.arcs, h e.1 < h e.2) ∧
  (parents N.arcs N.root).card = 0 ∧
  ∀ v ∈ N.vertices, v ≠ N.root → (parents N.arcs v).card ∈ ({1,2} : Taxa)

def rank (N : Network) : Nat := (N.vertices.filter (fun v => (parents N.arcs v).card = 2)).card

def runs (prev : Bool) : List Bool → Nat
  | [] => 0
  | b :: bs => (if b && !prev then 1 else 0) + runs b bs

noncomputable def descendantRuns (F : Arcs) (v : Nat) (order : List Nat) : Nat := by
  classical
  exact runs false (order.map (fun t => decide (reachable F v t)))

def displayAt (N : Network) (f : Fin 3 → Nat) : Prop :=
  ∃ F, N.switch F ∧ ∃ v ∈ N.vertices,
    reachable F v (f 0) ∧ reachable F v (f 1) ∧ ¬ reachable F v (f 2)

-- Keep the probe graph as an ambient DAG. Choosing either incoming arc at h
-- recovers the marked-leaf placement at that donor. Unused markers are harmless.
def linkProbes (N : Network) (p q h x : Nat) : Network :=
  ⟨insert h (insert x N.vertices), N.arcs ∪ {(p,h),(q,h),(h,x)}, N.root,N.leaf⟩

def dense (X : Taxa) (P : Profile) : Prop :=
  WellFormed X P ∧ ∀ q ∈ X.powersetCard 3, ∃ t ∈ q, (q,t) ∈ P

def fits (X : Taxa) (k : Nat) (P : Profile) (N : Network) : Prop :=
  N.legal X ∧ N.levelAtMost k ∧ Reduced N ∧ ∀ t ∈ P, N.displays t

noncomputable def pivotal (X : Taxa) (k : Nat) (P : Profile) : Profile := by
  classical
  exact ((X.powersetCard 3).biUnion (fun q => q.image (fun t => (q,t)))).filter
    (fun t => t ∉ P ∧ ¬ ∃ N, fits X k (insert t P) N)

-- Word RAM with indirect loads/stores and a finite program. Clipping bounds
-- words and addresses; the cost below counts instructions actually executed.
inductive Instr where
  | constant (dst val : Nat)
  | add (dst a b : Nat)
  | sub (dst a b : Nat)
  | mul (dst a b : Nat)
  | read (dst ptr : Nat)
  | write (ptr src : Nat)
  | branchLE (a b target : Nat)
  | stop

structure State where
  pc : Nat
  mem : Nat → Nat
  done : Bool

def step (prog : List Instr) (modulus : Nat) (s : State) : State :=
  let m := s.mem
  let store := fun i v => {s with pc := s.pc+1, mem := Function.update m i (v%modulus)}
  if s.done then s else
    match prog[s.pc]? with
    | some (.constant d v) => store d v
    | some (.add d a b) => store d (m a + m b)
    | some (.sub d a b) => store d (m a - m b)
    | some (.mul d a b) => store d (m a * m b)
    | some (.read d p) => store d (m (m p))
    | some (.write p a) => store (m p) (m a)
    | some (.branchLE a b t) => {s with pc := if m a ≤ m b then t else s.pc+1}
    | _ => {s with done := true}

noncomputable def input (n : Nat) (P : Profile) : State := by
  classical
  exact ⟨0,fun i => if i=0 then n else if i-1<n^3 then
    let a := ((i-1)/n)/n
    let b := ((i-1)/n)%n
    let c := (i-1)%n
    if a<b ∧ a≠c ∧ b≠c ∧ (({a,b,c} : Taxa),c) ∈ P then 1 else 0
    else 0,false⟩

def output (n : Nat) (s : State) : Network :=
  let bound := s.mem 1
  let vs := Finset.range bound
  let edges := (vs ×ˢ vs).filter (fun e => s.mem (3+n+e.1*bound+e.2)=1)
  ⟨vs,edges,s.mem 2,fun x => s.mem (3+x)⟩

def captures (n : Nat) (P : Profile) (s : State) : Prop :=
  s.done = true ∧ (s.mem 0=1 ↔ ∃ N, fits (Finset.range n) 2 P N) ∧
  (s.mem 0=1 → fits (Finset.range n) 2 P (output n s))

end AttachmentPairs

namespace AttachmentPairsChallenge
open AttachmentPairs

theorem cut_forest_order (N : Network) (M : Taxa) (hn : rootsAt N) (hm : M ⊆ N.vertices) :
    ∃ order : List Nat, order.Nodup ∧ order.toFinset = M ∧
      ∀ F, N.switch F → ∀ v ∈ N.vertices, descendantRuns F v order ≤ rank N+1 := by
  sorry

theorem attachment_union (N : Network) (p q h x : Nat) (i : Fin 3) (f : Fin 3 → Nat)
    (hn : rootsAt N) (hp : p ∈ N.vertices) (hq : q ∈ N.vertices)
    (hh : h ∉ N.vertices) (hx : x ∉ N.vertices) (hd : h ≠ x)
    (ho : ∀ j, j ≠ i → f j ∈ N.vertices)
    (hmark : ∀ j, j ≠ i → f j ≠ p ∧ f j ≠ q) :
    displayAt (linkProbes N p q h x) (Function.update f i x) ↔
      displayAt N (Function.update f i p) ∨ displayAt N (Function.update f i q) := by
  sorry

theorem dense_level_two_time :
    ∃ (prog : List Instr) (c b : Nat), ∀ n : Nat, 1 ≤ n → ∀ P : Profile,
      dense (Finset.range n) P → captures n P
        ((step prog ((n+2)^b))^[c*(n+1)^5] (input n P)) := by
  sorry

theorem cubic_pivotal_cells (k : Nat) (hk : 2 ≤ k) :
    ∃ C n₀ : Nat, ∀ n : Nat, n₀ ≤ n → ∃ P : Profile,
      dense (Finset.range n) P ∧ (∃ N, fits (Finset.range n) k P N) ∧
      n^3 ≤ C * (pivotal (Finset.range n) k P).card := by
  sorry

end AttachmentPairsChallenge
