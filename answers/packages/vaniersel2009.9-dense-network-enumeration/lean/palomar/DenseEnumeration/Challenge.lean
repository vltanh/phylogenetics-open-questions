module
public import Mathlib
public section

namespace DenseEnumeration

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

def Iso (X : Taxa) (N M : Network) : Prop :=
  ∃ f : Nat → Nat, Set.BijOn f (N.vertices : Set Nat) (M.vertices : Set Nat) ∧
    f N.root = M.root ∧ (∀ x ∈ X, f (N.leaf x) = M.leaf x) ∧
    ∀ u ∈ N.vertices, ∀ v ∈ N.vertices, ((u,v) ∈ N.arcs ↔ (f u,f v) ∈ M.arcs)

def Witness (k : Nat) (X : Taxa) (P Q : Profile) (N : Network) : Prop :=
  N.legal X ∧ N.levelAtMost k ∧ (∀ t ∈ P, N.displays t) ∧ (∀ t ∈ Q, ¬ N.displays t)

def Representatives (X : Taxa) (P : Network → Prop) (m : Nat) : Prop :=
  ∃ F : Fin m → Network, (∀ i, P (F i)) ∧
    (∀ i j, Iso X (F i) (F j) → i = j) ∧ ∀ N, P N → ∃ i, Iso X N (F i)

def dense (X : Taxa) (P : Profile) : Prop :=
  WellFormed X P ∧ ∀ q ∈ X.powersetCard 3, ∃ x ∈ q, (q,x) ∈ P

def closed (P : Profile) (A C : Taxa) : Prop :=
  C ⊆ A ∧ ∀ t ∈ P, t.1 ⊆ A → (t.1 ∩ C).card = 2 → t.2 ∉ C

noncomputable def sn (P : Profile) (A : Taxa) : Finset Taxa := by
  classical
  exact A.powerset.filter (closed P A)

noncomputable def differences (P : Profile) (A : Taxa) : Finset Taxa := by
  classical
  exact ((sn P A ×ˢ sn P A).filter (fun uv => uv.2 ⊆ uv.1)).image (fun uv => uv.1 \ uv.2)

noncomputable def homeChoices (P : Profile) (r : Nat) : Taxa → Finset (List Taxa) := by
  classical
  exact Nat.rec (motive := fun _ => Taxa → Finset (List Taxa))
    (fun S => {[S]})
    (fun _ prior S => (sn P S).biUnion (fun B => (prior (S \ B)).image (List.cons B))) r

def retics (N : Network) (B : Taxa) : Taxa :=
  B.filter (fun v => (parents N.arcs v).card = 2)

-- Retain routes through pendant subnetworks; only arrivals at top-blob
-- reticulations are cut when determining where an exit label lives.
noncomputable def home (N : Network) (X B : Taxa) (v : Nat) : Taxa := by
  classical
  exact X.filter (fun x => Relation.ReflTransGen
    (fun u w => (u,w) ∈ N.arcs ∧ w ∉ retics N B) v (N.leaf x))

noncomputable def descendants (N : Network) (H : Taxa) (v : Nat) : Taxa := by
  classical
  exact H.filter (fun x => reachable N.arcs v (N.leaf x))

def reverseOrder (N : Network) (B : Taxa) (order : List Nat) : Prop :=
  order.Nodup ∧ order.toFinset = retics N B ∧
    ∀ u ∈ order, ∀ v ∈ order, u ≠ v → reachable N.arcs u v → order.idxOf v < order.idxOf u

-- A finite Boolean circuit decoding a rank into a labelled adjacency matrix.
-- The taxon x has vertex x. The next two groups of pins mark vertices and root.
inductive Gate where
  | input (i : Nat)
  | constant (b : Bool)
  | inv (i : Nat)
  | conj (i j : Nat)
  | disj (i j : Nat)

def value (a : Nat) (prev : Array Bool) : Gate → Bool
  | .input i => a.testBit i
  | .constant b => b
  | .inv i => !(prev[i]?.getD false)
  | .conj i j => (prev[i]?.getD false) && (prev[j]?.getD false)
  | .disj i j => (prev[i]?.getD false) || (prev[j]?.getD false)

structure Circuit where
  gates : List Gate
  pins : Array Nat

def Circuit.read (C : Circuit) (a : Nat) : Nat → Bool :=
  let data := C.gates.foldl (fun prev gate => prev.push (value a prev gate)) #[]
  fun j => (C.pins[j]?.bind (fun i => data[i]?)).getD false

def Circuit.graph (C : Circuit) (bound a : Nat) : Network :=
  let read := C.read a
  let vs := (Finset.range bound).filter (fun v => read v = true)
  let root := ((List.range bound).find? (fun v => read (bound+v))).getD 0
  let arcs := (vs ×ˢ vs).filter (fun e => read (2*bound+bound*e.1+e.2) = true)
  ⟨vs,arcs,root,id⟩

def Circuit.size (C : Circuit) : Nat := C.gates.length + C.pins.size

def representation (k n : Nat) (P Q : Profile) (C : Circuit) (m : Nat) : Prop :=
  let X := Finset.range n
  let bound := (k+2)*n+1
  let G := fun i => C.graph bound i
  (∀ i < m, Reduced (G i) ∧ Witness k X P Q (G i)) ∧
    (∀ i < m, ∀ j < m, Iso X (G i) (G j) → i=j) ∧
    ∀ N, Reduced N → Witness k X P Q N → ∃ i < m, Iso X N (G i)

end DenseEnumeration

namespace DenseEnumerationChallenge
open DenseEnumeration

theorem laminar (A : Taxa) (P : Profile) (hd : dense A P) (C D : Taxa)
    (hc : C ∈ sn P A) (he : D ∈ sn P A) : Disjoint C D ∨ C ⊆ D ∨ D ⊆ C := by
  sorry

theorem sn_count (A : Taxa) (P : Profile) (hd : dense A P) (hn : A.Nonempty) :
    (sn P A).card ≤ 2*A.card := by
  sorry

theorem home_choice_bound (S : Taxa) (P : Profile) (r : Nat) (hd : dense S P) :
    (homeChoices P r S).card ≤ (2*S.card+1)^r := by
  sorry

theorem home_localization (X B : Taxa) (P Q : Profile) (N : Network) (k : Nat)
    (hw : Witness k X P Q N) (hd : dense X P) (hr : Reduced N)
    (hb : N.blob B ∧ N.root ∈ B) (order : List Nat) (ho : reverseOrder N B order) :
    order.map (home N X B) ++ [home N X B N.root] ∈ homeChoices P order.length X := by
  sorry

theorem side_localization (X B : Taxa) (P Q : Profile) (N : Network) (k : Nat)
    (hw : Witness k X P Q N) (hd : dense X P) (hr : Reduced N)
    (hb : N.blob B ∧ N.root ∈ B) (v u w : Nat) (hv : v = N.root ∨ v ∈ retics N B)
    (hu : u ∈ B) (he : w ∈ B) (huw : reachable N.arcs u w) :
    let H := home N X B v
    descendants N H u \ descendants N H w ∈ differences P H := by
  sorry

theorem side_candidates (A : Taxa) (P : Profile) (hd : dense A P) :
    (differences P A).card ≤ (2*A.card+1)^2 := by
  sorry

theorem polynomial_rank_access :
    ∃ d : Nat, ∀ k : Nat, ∃ c : Nat, ∀ (n : Nat) (P Q : Profile),
      2 ≤ n → dense (Finset.range n) P → WellFormed (Finset.range n) Q →
      ∃ (m : Nat) (C : Circuit), representation k n P Q C m ∧
        C.size ≤ c*(n+P.card+Q.card+2)^(d*(k+1)) := by
  sorry

end DenseEnumerationChallenge
