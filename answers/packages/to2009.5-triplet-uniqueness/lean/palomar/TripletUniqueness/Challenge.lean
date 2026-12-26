module

public import Mathlib
@[expose] public section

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

instance (T : Profile) (S B L R : Taxa) : Decidable (rootOK T S B L R) := by
  unfold rootOK
  infer_instance

instance (T : Profile) (B V G : Taxa) : Decidable (prefixOK T B V G) := by
  unfold prefixOK
  infer_instance

def sideCount (T : Profile) (f : Taxa → Nat) (B : Taxa) :
    Nat → Taxa → Nat
  | 0, V => if V = ∅ then 1 else 0
  | d+1, V => if V = ∅ then 1 else ∑ G ∈ V.powerset,
        if G.Nonempty ∧ prefixOK T B V G then f G * sideCount T f B d (V \ G) else 0

def orientation (U L : Taxa) : Prop := ∃ x ∈ L, ∀ y ∈ U, x ≤ y

instance (U L : Taxa) : Decidable (orientation U L) := by
  unfold orientation
  infer_instance

def netCount (literal : Bool) (T : Profile) : Nat → Taxa → Nat
  | 0, S => if S.card = 1 then 1 else 0
  | d+1, S =>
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
      if S.card ≤ 1 then S.card else (if literal then 3 else 1)*forks + galls

def reticulations (N : Network) : Taxa :=
  N.vertices.filter (fun v => (parents N.arcs v).card = 2)

def sampleTaxa : Taxa := {0,1,2,3,4}

def sampleProfile : Profile :=
  {({0,1,2},2), ({0,2,4},4), ({0,3,4},3), ({0,2,4},0), ({2,3,4},2)}

end TripletUniqueness

namespace TripletUniquenessChallenge
open TripletUniqueness
open scoped BigOperators

theorem sum_indegrees (N : Network)
    (h : ∀ e ∈ N.arcs, e.2 ∈ N.vertices) :
    ∑ v ∈ N.vertices, (parents N.arcs v).card = N.arcs.card := by
  sorry

theorem sum_outdegrees (N : Network)
    (h : ∀ e ∈ N.arcs, e.1 ∈ N.vertices) :
    ∑ v ∈ N.vertices, (children N.arcs v).card = N.arcs.card := by
  sorry

theorem binary_degree_identity (X : Taxa) (N : Network) (hl : N.legal X) :
    N.vertices.card + 1 = 2*X.card + 2*(reticulations N).card := by
  sorry

theorem reduced_size_of_exit_budget (X : Taxa) (k : Nat) (N : Network) (hl : N.legal X)
    {ι : Type*} (B : Finset ι) (exits rank : ι → Nat)
    (hexit : ∀ b ∈ B, 3 ≤ exits b) (hlevel : ∀ b ∈ B, rank b ≤ k)
    (hbudget : (∑ b ∈ B, (exits b-1)) ≤ X.card-1)
    (hcovers : (reticulations N).card ≤ ∑ b ∈ B, rank b) :
    N.vertices.card ≤ 2*X.card - 1 + k*(X.card-1) := by
  sorry

theorem generator_sides_bound (r c b a s : Nat) (hcr : c ≤ r)
    (hin : a = b+2*r) (hout : a = 2+2*b+(r-c)) (hs : s=a+c) :
    s + 2 = 3*r + 2*c ∧ s ≤ 5*r-2 := by
  sorry

theorem triangle_choices (s : Taxa) : Fintype.card (↥s → Fin 3) = 3^s.card := by
  sorry

theorem iso_vertex_count {X : Taxa} {N M : Network} (h : Iso X N M) :
    N.vertices.card = M.vertices.card := by
  sorry

theorem canon_eq_iff_iso {X : Taxa} {N M : Network} (hN : N.legal X) (hM : M.legal X) :
    canon X N = canon X M ↔ Iso X N M := by
  sorry

theorem bounded_code_representatives (X : Taxa) (P : Network → Prop) (b : Nat)
    (h : ∀ N, P N → N.legal X ∧ N.vertices.card ≤ b) :
    {z | ∃ N, P N ∧ z = canon X N}.Finite ∧
      Representatives X P {z | ∃ N, P N ∧ z = canon X N}.ncard := by
  sorry

theorem sample_count :
    netCount false sampleProfile 5 sampleTaxa = 1 ∧
    netCount true sampleProfile 5 sampleTaxa = 3 := by
  sorry

theorem orientation_selects_min {U L : Taxa}
    (hU : U.Nonempty) (hL : L ⊆ U) :
    orientation U L ↔ U.min' hU ∈ L := by
  sorry

theorem reduced_count_of_exit_budget (X : Taxa) (k : Nat) (P Q : Profile)
    (h : ∀ N, Reduced N → Witness k X P Q N →
      ∃ (B : Taxa) (exits rank : Nat → Nat),
        (∀ x ∈ B, 3 ≤ exits x) ∧ (∀ x ∈ B, rank x ≤ k) ∧
        (∑ x ∈ B, (exits x - 1)) ≤ X.card - 1 ∧
        (reticulations N).card ≤ ∑ x ∈ B, rank x) :
    (reducedCodes k X P Q).Finite ∧
    Representatives X (fun N => Reduced N ∧ Witness k X P Q N) (reducedCodes k X P Q).ncard := by
  sorry

end TripletUniquenessChallenge
