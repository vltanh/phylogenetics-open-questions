import Mathlib

namespace ABARefinement
open scoped BigOperators

abbrev Glue (V : Type) := V → V → Prop
abbrev Weight (V : Type) := V → V → ℚ

inductive Connected {V : Type} (E : Glue V) : Glue V
  | refl (p) : Connected E p p
  | edge {p q} : E p q → Connected E p q
  | symm {p q} : Connected E p q → Connected E q p
  | trans {p q r} : Connected E p q → Connected E q r → Connected E p r

def join {V : Type} (E F : Glue V) : Glue V := fun p q => E p q ∨ F p q

def Columns {V : Type} (cols : List (List V)) : Glue V :=
  fun p q => ∃ col ∈ cols, p ∈ col ∧ q ∈ col

def Supported {V : Type} (W : Set V) (E : Glue V) : Prop :=
  ∀ p q, E p q → p ∈ W ∧ q ∈ W

def AlignmentOf {V : Type} [DecidableEq V] (windows cols : List (List V)) : Prop :=
  windows.flatten.Nodup ∧ cols.flatten.Nodup ∧
  cols.flatten.toFinset = windows.flatten.toFinset ∧
  (∀ col ∈ cols, col ≠ []) ∧
  ∀ row ∈ windows,
    cols.flatten.filter (fun p => decide (p ∈ row)) = row ∧
    ∀ col ∈ cols, (col.filter (fun p => decide (p ∈ row))).length ≤ 1

def QuotientLabel {V I : Type} (E : Glue V) (lab : V → I) : Prop :=
  ∀ p q, lab p = lab q ↔ Connected E p q

def Project {V I : Type} (lab : V → I) (F : Glue V) : Glue I :=
  fun a b => ∃ p q, F p q ∧ lab p = a ∧ lab q = b

noncomputable def score {V : Type} [Fintype V] [DecidableEq V]
    (w : Weight V) (E : Glue V) : ℚ := by
  classical
  exact (∑ p, ∑ q, if p ≠ q ∧ Connected E p q then w p q else 0) / 2

noncomputable def aggregate {V I : Type} [Fintype V] [DecidableEq I]
    (w : Weight V) (lab : V → I) : Weight I := fun a b =>
  ∑ p, ∑ q, if lab p = a ∧ lab q = b then w p q else 0

noncomputable def columnScore {V I : Type} [Fintype V] [DecidableEq V] [DecidableEq I]
    (w : Weight V) (lab : V → I) (col : List V) : ℚ :=
  (∑ p ∈ col.toFinset, ∑ q ∈ col.toFinset,
    if p ≠ q then aggregate w lab (lab p) (lab q) else 0) / 2

def Hub {n len : ℕ} (p : Fin (2*n) × Fin len) : Prop :=
  p.1.val < n ∧ p.2.val = 0

def HardExterior {n len : ℕ} : Glue (Fin (2*n) × Fin len) :=
  fun p q => Hub p ∧ Hub q

def hardRows (n len : ℕ) : List (List (Fin (2*n) × Fin len)) :=
  List.ofFn (fun i : Fin (2*n) => List.ofFn (fun j : Fin len => (i,j)))

def oldColumns (n len : ℕ) : List (List (Fin (2*n) × Fin len)) :=
  List.ofFn (fun j : Fin len => List.ofFn (fun i : Fin (2*n) => (i,j)))

def PrivatePosition {n len : ℕ} (i : Fin n) (p : Fin (2*n) × Fin len) : Prop :=
  p.1.val = n + i.val ∧ p.2.val = 1

def RewardedHub {n len : ℕ} (p : Fin (2*n) × Fin len) : Prop :=
  p.1.val = 0 ∧ p.2.val = 0

noncomputable def hardWeight {n len : ℕ} (G : SimpleGraph (Fin n)) :
    Weight (Fin (2*n) × Fin len) := fun p q => by
  classical
  exact if (RewardedHub p ∧ ∃ i, PrivatePosition i q) ∨
      (RewardedHub q ∧ ∃ i, PrivatePosition i p) then 1
    else if ∃ i j, G.Adj i j ∧ PrivatePosition i p ∧ PrivatePosition j q
    then -(n+1 : ℚ) else 0

def independent {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, ¬ G.Adj i j

def SupportClasses {V I : Type} (lab : V → I) (W : Set V) : Set I :=
  lab '' W

noncomputable def gain {V : Type} [Fintype V] [DecidableEq V] (w : Weight V) (E F : Glue V) : ℚ :=
  score w (join E F) - score w E

def LocalCertificate {V : Type} [Fintype V] [DecidableEq V] (w : Weight V)
    (incumbent : Glue V) (next : List (Glue V)) : Prop :=
  ∀ candidate ∈ next, score w candidate ≤ score w incumbent

def UnsafeTwoBlockExample : Prop :=
  ∃ (E F G : Glue (Fin 4)) (W U : Set (Fin 4)) (w : Weight (Fin 4)),
    Disjoint W U ∧ Supported W F ∧ Supported U G ∧
    (∀ p q, w p q = w q p) ∧
    gain w E F = 1 ∧ gain w E G = 1 ∧ gain w E (join F G) = -1

end ABARefinement

namespace ABARefinementChallenge



open ABARefinement

open scoped BigOperators


theorem exact_interface_score {V I : Type} [Fintype V] [DecidableEq V]
    [Fintype I] [DecidableEq I] (w : Weight V) (E F : Glue V)
    (lab : V → I) (h : QuotientLabel E lab) :
    gain w E F = score (aggregate w lab) (Project lab F) := by
  sorry

theorem injective_column_score {V I : Type} [Fintype V] [DecidableEq V]
    [Fintype I] [DecidableEq I] (w : Weight V) (E : Glue V)
    (lab : V → I) (h : QuotientLabel E lab) (windows cols : List (List V))
    (alignment : AlignmentOf windows cols)
    (inj : Set.InjOn lab {p | p ∈ windows.flatten}) :
    gain w E (Columns cols) = (cols.map (columnScore w lab)).sum := by
  sorry

theorem hard_instance_old_chain (n len : ℕ) (hn : 2 ≤ n) (hl : 2 ≤ len)
    (p q : Fin (2*n) × Fin len) :
    (Connected (join HardExterior (Columns (oldColumns n len))) p q ↔ p.2 = q.2) ∧
    (Connected HardExterior p q ↔ p = q ∨ Hub p ∧ Hub q) := by
  sorry

theorem independent_set_reduction {n len : ℕ} (hn : 2 ≤ n) (hl : 2 ≤ len)
    (G : SimpleGraph (Fin n)) (k : ℕ) :
    (∃ cols, AlignmentOf (hardRows n len) cols ∧
      (k : ℚ) ≤ score (hardWeight (len := len) G) (join HardExterior (Columns cols))) ↔
    ∃ S : Finset (Fin n), independent G S ∧ k ≤ S.card := by
  sorry

theorem disjoint_support_batch {V I : Type} [Fintype V] [DecidableEq V]
    (w : Weight V) (E F G : Glue V) (lab : V → I) (h : QuotientLabel E lab)
    (W U : Set V) (hf : Supported W F) (hg : Supported U G)
    (sep : Disjoint (SupportClasses lab W) (SupportClasses lab U)) :
    gain w E (join F G) = gain w E F + gain w E G := by
  sorry

theorem unsafe_overlap_batch : UnsafeTwoBlockExample := by
  sorry

theorem strict_gain_changes_partition {V : Type} [Fintype V] [DecidableEq V]
    (w : Weight V) (old new : Glue V) (gain : score w old < score w new) :
    ∃ p q, ¬ (Connected old p q ↔ Connected new p q) := by
  sorry

theorem final_sweep_certificate {V : Type} [Fintype V] [DecidableEq V]
    (w : Weight V) (incumbent : Glue V) (menu : List (List (Glue V)))
    (audit : ∀ branch ∈ menu, ∃ best ∈ branch,
      (∀ proposed ∈ branch, score w proposed ≤ score w best) ∧
      score w best ≤ score w incumbent) :
    LocalCertificate w incumbent menu.flatten := by
  sorry

end ABARefinementChallenge
