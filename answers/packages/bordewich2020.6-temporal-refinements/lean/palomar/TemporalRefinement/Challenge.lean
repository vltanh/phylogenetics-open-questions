module
public import Mathlib
@[expose] public noncomputable section

namespace TemporalRefinement

abbrev V := Sum ℕ ℕ
abbrev Arc := V × V
abbrev Triple := ℕ × ℕ × ℕ

def tips (X : Finset ℕ) : Finset V := X.image Sum.inl
structure Graph where
  vertices : Finset V
  arcs : Finset Arc
  root : V

def pre (A : Finset Arc) (v : V) := (A.filter fun e => e.2 = v).image Prod.fst
def post (A : Finset Arc) (v : V) := (A.filter fun e => e.1 = v).image Prod.snd

def net (binary : Bool) (G : Graph) (X : Finset ℕ) : Prop :=
  (∀ e ∈ G.arcs, e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices) ∧
  tips X ⊆ G.vertices ∧ (∀ x, Sum.inl x ∈ G.vertices → x ∈ X) ∧
  G.root ∈ G.vertices ∧
  (∃ h : V → ℕ, ∀ e ∈ G.arcs, h e.1 < h e.2) ∧
  ∀ v ∈ G.vertices,
    let d := ((pre G.arcs v).card, (post G.arcs v).card)
    if X.card = 1 then v = G.root ∧ v ∈ tips X ∧ d = (0,0) else
    if v = G.root then v ∉ tips X ∧ d = (0,2) else
    if v ∈ tips X then d = (1,0) else d = (1,2) ∨ (d.2 = 1 ∧ 2 ≤ d.1 ∧ (binary = true → d.1 = 2))

def rank (G : Graph) : ℕ := (G.arcs.card+1)-G.vertices.card
def reaches (A : Finset Arc) (u v : V) : Prop :=
  Relation.ReflTransGen (fun a b => (a,b) ∈ A) u v

def switching (N : Graph) (A : Finset Arc) : Prop :=
  A ⊆ N.arcs ∧ ∀ v ∈ N.vertices, v ≠ N.root → (pre A v).card = 1


abbrev Row := Finset (Finset ℕ)
structure Profile where
  taxa : Finset ℕ
  rows : Finset Row

def Laminar (A B : Finset ℕ) : Prop := Disjoint A B ∨ A ⊆ B ∨ B ⊆ A

def good (P : Profile) : Prop := P.taxa.Nonempty ∧ P.rows.Nonempty ∧
  ∀ t ∈ P.rows, (∀ C ∈ t, C ⊆ P.taxa ∧ 2 ≤ C.card ∧ C ≠ P.taxa) ∧
    ∀ C ∈ t, ∀ D ∈ t, Laminar C D

def maximalRows (P : Profile) := P.rows.filter fun t => ¬ ∃ u ∈ P.rows, t ⊂ u
def desc (A : Finset Arc) (X : Finset ℕ) (v : V) : Finset ℕ := by
  classical
  exact X.filter (fun x => reaches A v (.inl x))

def clades (N : Graph) (A : Finset Arc) (X : Finset ℕ) : Row := by
  classical
  exact (N.vertices.image (desc A X)).filter (fun C => 2 ≤ C.card ∧ C ≠ X)

def Displays (N : Graph) (X : Finset ℕ) (t : Row) : Prop :=
  ∃ A, switching N A ∧ t ⊆ clades N A X

def treeChild (G : Graph) : Prop := ∀ v ∈ G.vertices, (post G.arcs v).Nonempty →
  ∃ w ∈ post G.arcs v, (pre G.arcs w).card = 1

def temporal (G : Graph) : Prop := ∃ time : V → ℕ, ∀ e ∈ G.arcs,
  if 2 ≤ (pre G.arcs e.2).card then time e.1 = time e.2 else time e.1 < time e.2

def valid (binary : Bool) (N : Graph) (X : Finset ℕ) : Prop :=
  net binary N X ∧ treeChild N ∧ temporal N

def Feasible (binary : Bool) (P : Profile) (k : ℕ) : Prop :=
  ∃ N, valid binary N P.taxa ∧ rank N ≤ k ∧ ∀ t ∈ P.rows, Displays N P.taxa t

def restrict (P : Profile) (x : ℕ) : Profile :=
  let X := P.taxa.erase x
  ⟨X, P.rows.image (fun t => (t.image (fun C => C.erase x)).filter (fun D => 2 ≤ D.card ∧ D ≠ X))⟩

def Shared (P : Profile) (x y : ℕ) : Prop :=
  x ∈ P.taxa ∧ y ∈ P.taxa ∧ x ≠ y ∧ ∀ t ∈ P.rows, ∀ C ∈ t, (x ∈ C ↔ y ∈ C)

def Reduced (P : Profile) : Prop := ∀ x y, ¬Shared P x y

def hierarchy (X : Finset ℕ) (t : Row) : Row := insert X (t ∪ X.image (fun x => {x}))

def children (X : Finset ℕ) (t : Row) (C : Finset ℕ) : Row :=
  (hierarchy X t).filter fun D => D ⊂ C ∧ ¬ ∃ E ∈ hierarchy X t, D ⊂ E ∧ E ⊂ C

def degree (X : Finset ℕ) (t : Row) (C : Finset ℕ) := (children X t C).card

def bottoms (X : Finset ℕ) (t : Row) : Row :=
  (hierarchy X t).filter fun C => 2 ≤ C.card ∧ ∀ D ∈ children X t C, D.card = 1

def polytomies (X : Finset ℕ) (t : Row) : Row := (hierarchy X t).filter (fun C => 3 ≤ degree X t C)

def depth (X : Finset ℕ) (t : Row) : ℕ :=
  X.sup fun x => ((polytomies X t).filter fun C => x ∈ C).card

def maxDepth (P : Profile) : ℕ := P.rows.sup (depth P.taxa)
def maxDegree (P : Profile) : ℕ := P.rows.sup fun t => (hierarchy P.taxa t).sup (degree P.taxa t)
def allBinary (P : Profile) := ∀ t ∈ P.rows, t.card = P.taxa.card-2

def resolutions (X : Finset ℕ) (t : Row) : Finset Row := by
  classical
  exact X.powerset.powerset.filter fun b => t ⊆ b ∧ b.card = X.card-2 ∧
    (∀ C ∈ b, 2 ≤ C.card ∧ C ≠ X) ∧ ∀ C ∈ b, ∀ D ∈ b, Laminar C D

def resolutionBound (P : Profile) : ℕ := (maximalRows P).sup fun t => (resolutions P.taxa t).card

def starProfile (m : ℕ) : Profile :=
  ⟨Finset.range (m+1), (Finset.range m).image (fun i => ({ {i,m} } : Row))⟩

end TemporalRefinement

@[expose] public noncomputable section
namespace TemporalRefinement
open scoped BigOperators

def searchNodes (R : ℕ) : ℕ → ℕ
  | 0 => 1
  | d+1 => 1+R*searchNodes R d

section Coverage
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

def Covered (choices : α → Finset β) (W : Finset β) (r : α) : Prop :=
  ∃ x ∈ choices r, x ∈ W

end Coverage

def allSwitchings (N : Graph) : Finset (Finset Arc) := by
  classical
  exact N.arcs.powerset.filter (switching N)

def switchingRows (N : Graph) (X : Finset ℕ) : Row → Prop :=
  fun row => row ∈ (allSwitchings N).image (fun A => clades N A X)

/-- The core leaf has label `none`, and each potential donor has label `some i`. Each
row prescribes its core-donor cherry and attaches all other leaves to the root. -/
def starSiblings {m : ℕ} (row : Fin m) : Option (Fin m) → Finset (Option (Fin m))
  | none => {some row}
  | some j => if j = row then {none} else
      ((Finset.univ.erase j).erase row).image some

def StarCover {m : ℕ} (pick : Option (Fin m)) (D : Finset (Option (Fin m))) : Prop :=
  ∀ row : Fin m, Covered (fun i => starSiblings i pick) D row

end TemporalRefinement

public noncomputable section
namespace TemporalRefinementChallenge
open TemporalRefinement
open scoped BigOperators
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

theorem bottom_below {X : Finset ℕ} {t : Row} {C : Finset ℕ}
    (hX : X.Nonempty) (ht : ∀ D ∈ t, 2 ≤ D.card)
    (hc : C ∈ hierarchy X t) (hsize : 2 ≤ C.card) :
    ∃ B ∈ bottoms X t, B ⊆ C := by
  sorry

theorem polytomy_cap {X : Finset ℕ} {t : Row} (hp : good ⟨X,{t}⟩) :
    (polytomies X t).card ≤ (bottoms X t).card * depth X t := by
  sorry

theorem depth_bound_from_bottom_cap {X : Finset ℕ} {t : Row} {k : ℕ}
    (hp : good ⟨X,{t}⟩) (hb : (bottoms X t).card ≤ 2*k) :
    (polytomies X t).card ≤ 2*k*depth X t := by
  sorry

theorem search_nodes_eq_sum (R d : ℕ) :
    searchNodes R d = ∑ i ∈ Finset.range (d+1), R^i := by
  sorry

theorem bounded_choice_certificate (rows : Finset α) (choices : α → Finset β)
    (Valid : Finset β → Prop) (bound R : ℕ) (hR : ∀ r ∈ rows, (choices r).card ≤ R)
    (h0 : Valid ∅)
    (hno : ¬ ∃ W, Valid W ∧ W.card ≤ bound ∧ ∀ r ∈ rows, Covered choices W r) :
    ∃ S ⊆ rows, S.Nonempty ∧ S.card ≤ searchNodes R bound ∧
      ¬ ∃ W, Valid W ∧ W.card ≤ bound ∧ ∀ r ∈ S, Covered choices W r := by
  sorry

theorem parent_choice_bound {ι : Type*} (R : Finset ι) (d : ι → ℕ)
    (hd : ∀ i ∈ R, 1 ≤ d i) :
    (∏ i ∈ R, d i) ≤ 2^(∑ i ∈ R, (d i-1)) := by
  sorry

theorem switching_count_valid {binary : Bool} {N : Graph} {X : Finset ℕ}
    (hv : valid binary N X) : (allSwitchings N).card ≤ 2^(rank N) := by
  sorry

theorem switching_cover_bound {binary : Bool} {P : Profile} {k : ℕ} {N : Graph}
    (hv : valid binary N P.taxa) (hk : rank N ≤ k)
    (hdisplay : ∀ t ∈ P.rows, Displays N P.taxa t) :
    ∃ R : Finset Row, R.card ≤ 2^k ∧ ∀ t ∈ P.rows, ∃ C ∈ R, t ⊆ C := by
  sorry

theorem profile_certificate_from_lists {binary : Bool} (P : Profile) (k R : ℕ)
    (choices : Row → Finset Row) (hbound : ∀ t ∈ P.rows, (choices t).card ≤ R)
    (hrefines : ∀ t ∈ P.rows, ∀ u ∈ choices t, t ⊆ u)
    (hrecovers : ∀ N, valid binary N P.taxa → rank N ≤ k → ∀ t ∈ P.rows,
      Displays N P.taxa t → ∃ u ∈ choices t, switchingRows N P.taxa u)
    (h0 : ∃ N, valid binary N P.taxa ∧ rank N ≤ k)
    (hbad : ¬ Feasible binary P k) :
    ∃ S ⊆ P.rows, S.Nonempty ∧ S.card ≤ searchNodes R (2^k) ∧
      ¬ Feasible binary { P with rows := S } k := by
  sorry

theorem star_center_cover_card {m : ℕ} (D : Finset (Option (Fin m))) (h : StarCover none D) :
    m ≤ D.card := by
  sorry

theorem star_donor_cover_card {m : ℕ} (hm : 2 ≤ m) (j : Fin m)
    (D : Finset (Option (Fin m))) (h : StarCover (some j) D) :
    3 ≤ D.card := by
  sorry

theorem star_donor_cover_three {m : ℕ} {j a b : Fin m}
    (ha : a ≠ j) (hb : b ≠ j) (hab : a ≠ b) :
    StarCover (some j) {none, some a, some b} := by
  sorry

theorem star_first_pick_exceeds_binary_cap {m : ℕ} (hm : 3 ≤ m)
    (pick : Option (Fin m)) (D : Finset (Option (Fin m))) (h : StarCover pick D) :
    2 < D.card := by
  sorry

end TemporalRefinementChallenge
