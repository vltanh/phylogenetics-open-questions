module
public import Mathlib
public section

namespace TripletUniqueness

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

def Outwards (N : Network) : Prop := ∀ B, N.blob B → 5 ≤ B.card

noncomputable def splits (N : Network) : Taxa := by
  classical
  exact N.vertices.filter (fun v => (children N.arcs v).card = 2 ∧
    ¬ ∃ B, N.blob B ∧ v ∈ B)

def Iso (X : Taxa) (N M : Network) : Prop :=
  ∃ f : Nat → Nat, Set.BijOn f (N.vertices : Set Nat) (M.vertices : Set Nat) ∧
    f N.root = M.root ∧ (∀ x ∈ X, f (N.leaf x) = M.leaf x) ∧
    ∀ u ∈ N.vertices, ∀ v ∈ N.vertices, ((u,v) ∈ N.arcs ↔ (f u,f v) ∈ M.arcs)

def Witness (k : Nat) (X : Taxa) (P Q : Profile) (N : Network) : Prop :=
  N.legal X ∧ N.levelAtMost k ∧ (∀ t ∈ P, N.displays t) ∧ (∀ t ∈ Q, ¬ N.displays t)

def Representatives (X : Taxa) (P : Network → Prop) (m : Nat) : Prop :=
  ∃ F : Fin m → Network, (∀ i, P (F i)) ∧
    (∀ i j, Iso X (F i) (F j) → i = j) ∧ ∀ N, P N → ∃ i, Iso X N (F i)

noncomputable def displayed (X : Taxa) (N : Network) : Profile := by
  classical
  exact (X.powersetCard 3 ×ˢ X).filter (fun t => t.2 ∈ t.1 ∧ N.displays t)

noncomputable def clusters (X : Taxa) (N : Network) (F : Arcs) : Finset Taxa := by
  classical
  exact (N.vertices.image (fun v => X.filter (fun x => reachable F v (N.leaf x)))).erase ∅

def SameTrees (X : Taxa) (N M : Network) : Prop :=
  ∀ U : Finset Taxa, (∃ F, N.switch F ∧ clusters X N F = U) ↔
                     (∃ F, M.switch F ∧ clusters X M F = U)

def Expand (N M : Network) : Prop :=
  ∃ v ∈ splits N, ∃ a b u r : Nat, a ≠ b ∧ children N.arcs v = {a,b} ∧
    u ∉ N.vertices ∧ r ∉ N.vertices ∧ u ≠ r ∧ M.vertices = N.vertices ∪ {u,r} ∧
    M.root = N.root ∧ M.leaf = N.leaf ∧
    M.arcs = (N.arcs.erase (v,a)).erase (v,b) ∪ {(v,u),(v,r),(u,b),(u,r),(r,a)}

def Fiber (X : Taxa) (M N : Network) : Prop :=
  ∃ R, Relation.ReflTransGen Expand M R ∧ Iso X R N

-- A finite invariant of the graph up to label-preserving isomorphism.
noncomputable def canon (X : Taxa) (N : Network) : Nat :=
  sInf {z | ∃ f : Nat → Nat,
    Set.BijOn f (N.vertices : Set Nat) (Finset.range N.vertices.card : Set Nat) ∧
    z = Encodable.encode (N.vertices.card, f N.root,
      N.arcs.image (fun e => (f e.1,f e.2)), (X.sort (· ≤ ·)).map (fun x => f (N.leaf x)))}

def reducedCodes (k : Nat) (X : Taxa) (P Q : Profile) : Set Nat :=
  {z | ∃ N, Reduced N ∧ Witness k X P Q N ∧ z = canon X N}

-- Positive level-one subset recurrence. A cell is stored with its outgroup.
def rootOK (T : Profile) (S B L R : Taxa) : Prop :=
  ∀ t ∈ T, t.1 ⊆ S →
    ((t.1 ∩ B).card = 2 → t.2 ∉ B) ∧
    ((t.1 ∩ B).card = 0 → (t.1 ∩ L).card = 2 → (t.1 ∩ R).card = 1 → t.2 ∈ R) ∧
    ((t.1 ∩ B).card = 0 → (t.1 ∩ R).card = 2 → (t.1 ∩ L).card = 1 → t.2 ∈ L) ∧
    ((t.1 ∩ B).card = 1 → (t.1 ∩ L).card = 1 → (t.1 ∩ R).card = 1 → t.2 ∉ B)

def prefixOK (T : Profile) (B V G : Taxa) : Prop :=
  ∀ t ∈ T,
    (t.1 ⊆ V → (t.1 ∩ G).card = 1 → t.2 ∈ G) ∧
    (t.1 ⊆ V → (t.1 ∩ G).card = 2 → t.2 ∉ G) ∧
    (t.1 ⊆ V ∪ B → (t.1 ∩ B).card = 1 →
      ((t.1 ∩ G).card = 2 → t.2 ∈ B) ∧ ((t.1 ∩ G).card = 1 → t.2 ∈ B ∪ G))

noncomputable def sideCount (T : Profile) (f : Taxa → Nat) (B : Taxa) :
    Nat → Taxa → Nat
  | 0, V => if V = ∅ then 1 else 0
  | d+1, V => by
      classical
      exact if V = ∅ then 1 else ∑ G ∈ V.powerset,
        if G.Nonempty ∧ prefixOK T B V G then f G * sideCount T f B d (V \ G) else 0

def orientation (U L : Taxa) : Prop := ∃ x ∈ L, ∀ y ∈ U, x ≤ y

noncomputable def netCount (literal : Bool) (T : Profile) : Nat → Taxa → Nat
  | 0, S => if S.card = 1 then 1 else 0
  | d+1, S => by
      classical
      let f := netCount literal T d
      let forks := ∑ L ∈ S.powerset,
        if orientation S L ∧ (S \ L).Nonempty ∧ rootOK T S ∅ L (S \ L)
        then f L * f (S \ L) else 0
      let galls := ∑ B ∈ S.powerset, ∑ L ∈ (S \ B).powerset,
        let U := S \ B
        let R := U \ L
        if B.Nonempty ∧ orientation U L ∧ rootOK T S B L R then
          let side := fun V => sideCount T f B V.card V
          let one := if R = ∅ ∧ prefixOK T B L L then f L else 0
          f B * (side L * side R - one)
        else 0
      exact if S.card ≤ 1 then S.card else (if literal then 3 else 1)*forks + galls

end TripletUniqueness

namespace TripletUniquenessChallenge
open TripletUniqueness

theorem unbounded_witnesses (X : Taxa) (P Q : Profile) (k : Nat) (hk : 2 ≤ k)
    (hn : 3 ≤ X.card) (N : Network) (hw : Witness k X P Q N) :
    ∃ G : Nat → Network, (∀ i, Witness k X P Q (G i) ∧ SameTrees X N (G i)) ∧
      ∀ i j, Iso X (G i) (G j) → i = j := by
  sorry

theorem reduced_uncapped (X : Taxa) (P : Profile) (hn : 3 ≤ X.card) (N : Network)
    (hr : Reduced N) (hl : N.legal X) (hp : ∀ t ∈ P, N.displays t) :
    ∃ G : Nat → Network, (∀ i, Reduced (G i) ∧ (G i).legal X ∧ ∀ t ∈ P, (G i).displays t) ∧
      ∀ i j, Iso X (G i) (G j) → i = j := by
  sorry

theorem triangle_count (X : Taxa) (M : Network) (hl : M.legal X)
    (hk : M.levelAtMost 1) (hr : Reduced M) :
    Representatives X (fun N => N.legal X ∧ N.levelAtMost 1 ∧ Fiber X M N)
      (3^(splits M).card) := by
  sorry

theorem triangle_tree_sets (X : Taxa) (M N : Network) (hm : M.legal X)
    (hn : N.legal X) (h : Fiber X M N) : SameTrees X M N := by
  sorry

theorem full_characterization (X : Taxa) (M : Network) (hn : 3 ≤ X.card)
    (hl : M.legal X) (hk : M.levelAtMost 1) :
    (∀ N, Witness 1 X (displayed X M) ∅ N → Iso X N M) ↔
    Outwards M ∧ splits M = ∅ := by
  sorry

theorem reduced_size (X : Taxa) (k : Nat) (N : Network) (hl : N.legal X)
    (hk : N.levelAtMost k) (hr : Reduced N) :
    N.vertices.card ≤ 2*X.card - 1 + k*(X.card-1) := by
  sorry

theorem reduced_count (X : Taxa) (k : Nat) (P Q : Profile)
    (hp : WellFormed X P) (hq : WellFormed X Q) :
    (reducedCodes k X P Q).Finite ∧
    Representatives X (fun N => Reduced N ∧ Witness k X P Q N) (reducedCodes k X P Q).ncard := by
  sorry

theorem positive_recurrence (literal : Bool) (X : Taxa) (T : Profile)
    (hne : X.Nonempty) (hw : WellFormed X T) :
    Representatives X (fun N => Witness 1 X T ∅ N ∧ (literal = true ∨ Reduced N))
      (netCount literal T X.card X) := by
  sorry

end TripletUniquenessChallenge
