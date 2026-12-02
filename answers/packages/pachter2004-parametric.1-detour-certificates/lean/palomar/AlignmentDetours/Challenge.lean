import Mathlib

open scoped BigOperators

namespace AlignmentDetoursChallenge

inductive Move where
  | matchCol | insertCol | deleteCol
  deriving DecidableEq, Fintype

inductive Vertex where
  | source | sink
  | atPrefix (i j : ℕ) (last : Move)
  deriving DecidableEq

def dx : Move → ℕ
  | .insertCol => 0
  | _ => 1

def dy : Move → ℕ
  | .deleteCol => 0
  | _ => 1

abbrev FullCoord (ell : ℕ) :=
  (Fin ell × Fin ell) ⊕ ((Move × Move) ⊕ (Fin ell ⊕ Fin ell))

abbrev RetainedTransition := { p : Move × Move // p ≠ (.deleteCol, .deleteCol) }

abbrev Coord (ell : ℕ) := (Fin ell × Fin ell) ⊕ RetainedTransition

def includeCoord {ell : ℕ} : Coord ell → FullCoord ell
  | .inl pair => .inl pair
  | .inr transition => .inr (.inl transition.val)

abbrev Summary (J : Type) := J → ℤ

def alignmentArc (n m : ℕ) : Vertex → Vertex → Prop
  | .source, .sink => n = 0 ∧ m = 0
  | .source, .atPrefix i j q => i = dx q ∧ j = dy q ∧ i ≤ n ∧ j ≤ m
  | .atPrefix i j _, .sink => i = n ∧ j = m
  | .atPrefix i j p, .atPrefix u v q =>
      u = i + dx q ∧ v = j + dy q ∧ u ≤ n ∧ v ≤ m
  | _, _ => False

def previousMove : Vertex → Option Move
  | .atPrefix _ _ p => some p
  | _ => none

/-- Emission on entry, transition only when the predecessor has a move. -/
noncomputable def fullLabel {ell : ℕ} (x y : List (Fin ell)) (u v : Vertex) :
    Summary (FullCoord ell) := by
  classical
  exact match v with
    | .atPrefix i j q =>
        fun coord => if (match coord with
          | .inl (a, b) =>
              q = .matchCol ∧ x[i - 1]? = some a ∧ y[j - 1]? = some b
          | .inr (.inl (p, r)) => previousMove u = some p ∧ q = r
          | .inr (.inr (.inl a)) => q = .deleteCol ∧ x[i - 1]? = some a
          | .inr (.inr (.inr b)) => q = .insertCol ∧ y[j - 1]? = some b)
        then 1 else 0
    | _ => 0

noncomputable def retainedLabel {ell : ℕ} (x y : List (Fin ell)) (u v : Vertex) : Summary (Coord ell) :=
  fun c => fullLabel x y u v (includeCoord c)

def Walk {V : Type} (edge : V → V → Prop) : List V → Prop
  | [] => True
  | [_] => True
  | u :: v :: tail => edge u v ∧ Walk edge (v :: tail)

def AlignmentPath {V : Type} (edge : V → V → Prop) (source sink : V) (h : List V) : Prop :=
  h.head? = some source ∧ h.getLast? = some sink ∧ Walk edge h

def pathCount {J V : Type} (label : V → V → Summary J) : List V → Summary J
  | [] => 0
  | [_] => 0
  | u :: v :: tail => label u v + pathCount label (v :: tail)

def DetourDifference {J V : Type} (edge : V → V → Prop) (label : V → V → Summary J)
    (chosen : List V) (delta : Summary J) : Prop :=
  delta ≠ 0 ∧ ∃ before after chosenPiece alternatePiece a b,
    chosen = before ++ chosenPiece ++ after ∧
    AlignmentPath edge a b chosenPiece ∧ AlignmentPath edge a b alternatePiece ∧ a ≠ b ∧
    (∀ z ∈ (alternatePiece.drop 1).dropLast, z ∉ chosen) ∧
    delta = pathCount label alternatePiece - pathCount label chosenPiece

noncomputable def cost {J : Type} [Fintype J] (w : J → ℝ) (v : Summary J) : ℝ :=
  ∑ j, w j * (v j : ℝ)

def Realizable {O J V : Type} [Fintype J]
    (edge : O → V → V → Prop) (label : O → V → V → Summary J)
    (source sink : V) (chosen : O → List V) : Prop :=
  ∃ w : J → ℝ, ∀ z h, AlignmentPath (edge z) source sink h →
    pathCount (label z) h ≠ pathCount (label z) (chosen z) →
    0 < cost w (pathCount (label z) h - pathCount (label z) (chosen z))

def Balanced {J : Type} [Fintype J] (D : Set (Summary J)) (L : ℕ) : Prop :=
  ∃ B : Finset (Summary J), B.Nonempty ∧ (B : Set (Summary J)) ⊆ D ∧
    B.card ≤ Fintype.card J + 1 ∧
    ∃ coeff : Summary J → ℕ,
      (∀ delta ∈ B, 0 < coeff delta ∧
        coeff delta ≤ (Fintype.card J).factorial * L ^ Fintype.card J) ∧
      ∀ j, ∑ delta ∈ B, (coeff delta : ℤ) * delta j = 0

def LexFeatureLess {J : Type} [LinearOrder J] (a b : Summary J) : Prop :=
  ∃ j, (∀ k, k < j → a k = b k) ∧ a j < b j

def CostLess {J : Type} [Fintype J] [LinearOrder J] (w : J → ℝ)
    (a b : Summary J) : Prop :=
  cost w a < cost w b ∨ (cost w a = cost w b ∧ LexFeatureLess a b)

def AmongTwo {J : Type} [Fintype J] [LinearOrder J] (w : J → ℝ)
    (A : Set (Summary J)) (a : Summary J) : Prop :=
  a ∈ A ∧ ¬ ∃ b ∈ A, ∃ c ∈ A, b ≠ c ∧ CostLess w b a ∧ CostLess w c a

def TranslatedUnion {I J : Type} (A : I → Set (Summary J)) (delta : I → Summary J) :
    Set (Summary J) :=
  {v | ∃ i u, u ∈ A i ∧ v = u + delta i}

def coordinateArc {J V : Type} (edge : V → V → Prop) (label : V → V → Summary J)
    (j : J) (L : ℕ) (u v : V × ℕ) : Prop :=
  edge u.1 v.1 ∧ (v.2 : ℤ) = (u.2 : ℤ) + label u.1 v.1 j ∧ v.2 ≤ L

def liftedLabel {J V : Type} (label : V → V → Summary J) (u v : V × ℕ) :
    Summary J :=
  label u.1 v.1

def moveWord (order : Move → Fin 3) (h : List Vertex) : List (Fin 3) :=
  h.filterMap (fun v => (previousMove v).map order)

def earlier (order : Move → Fin 3) (h p : List Vertex) : Prop :=
  List.Lex (fun a b => a < b) (moveWord order h) (moveWord order p)

def MarkedDifference {J : Type} (edge : Vertex → Vertex → Prop)
    (label : Vertex → Vertex → Summary J) (order : Move → Fin 3)
    (chosen : List Vertex) (row : Summary J × Bool) : Prop :=
  ∃ before after chosenPiece alternatePiece a b,
    chosen = before ++ chosenPiece ++ after ∧
    AlignmentPath edge a b chosenPiece ∧ AlignmentPath edge a b alternatePiece ∧ a ≠ b ∧
    (∀ z ∈ (alternatePiece.drop 1).dropLast, z ∉ chosen) ∧
    row.1 = pathCount label alternatePiece - pathCount label chosenPiece ∧
    (row.2 = true ↔ earlier order alternatePiece chosenPiece)

def MarkedBalanced {J : Type} [Fintype J] (D : Set (Summary J × Bool)) (L : ℕ) : Prop :=
  ∃ B : Finset (Summary J × Bool), (∃ row ∈ B, row.2 = true) ∧
    (B : Set (Summary J × Bool)) ⊆ D ∧ B.card ≤ Fintype.card J + 1 ∧
    ∃ coeff : Summary J × Bool → ℕ,
      (∀ row ∈ B, 0 < coeff row ∧
        coeff row ≤ (Fintype.card J).factorial * L ^ Fintype.card J) ∧
      ∀ j, ∑ row ∈ B, (coeff row : ℤ) * row.1 j = 0

/-- Section 1: dropping gap emissions and DD preserves all equality information. -/
theorem projection_preserves_summary_equality {ell : ℕ} (x y : List (Fin ell))
    (p q : List Vertex)
    (hp : AlignmentPath (alignmentArc x.length y.length) .source .sink p)
    (hq : AlignmentPath (alignmentArc x.length y.length) .source .sink q) :
    pathCount (retainedLabel x y) p = pathCount (retainedLabel x y) q ↔
      pathCount (fullLabel x y) p = pathCount (fullLabel x y) q := by
  sorry

/-- Theorem 1: local detours suffice and admit bounded integer certificates. -/
theorem realizable_iff_no_balanced_detours {O J V : Type} [Fintype O] [Fintype J]
    (edge : O → V → V → Prop) (label : O → V → V → Summary J)
    (source sink : V) (chosen : O → List V) (rank : O → V → ℕ)
    (L : ℕ) (hL : 1 ≤ L)
    (hdag : ∀ z u v, edge z u v → rank z u < rank z v)
    (hfinite : ∀ z, {h | AlignmentPath (edge z) source sink h}.Finite)
    (hchosen : ∀ z, AlignmentPath (edge z) source sink (chosen z))
    (hbound : ∀ z delta, DetourDifference (edge z) (label z) (chosen z) delta →
      ∀ j, (delta j).natAbs ≤ L) :
    Realizable edge label source sink chosen ↔
      ¬ Balanced {delta | ∃ z, DetourDifference (edge z) (label z) (chosen z) delta} L := by
  sorry

/-- Theorem 1 specialized to the source's pair-HMM graph, with L = max(1,n+m). -/
theorem pair_hmm_detour_certificate (ell n m : ℕ)
    (chosen : ((Fin n → Fin ell) × (Fin m → Fin ell)) → List Vertex)
    (hchosen : ∀ z, AlignmentPath (alignmentArc n m) .source .sink (chosen z)) :
    let O := (Fin n → Fin ell) × (Fin m → Fin ell)
    let edge : O → Vertex → Vertex → Prop := fun _ => alignmentArc n m
    let label : O → Vertex → Vertex → Summary (Coord ell) :=
      fun z => retainedLabel (List.ofFn z.1) (List.ofFn z.2)
    Realizable edge label .source .sink chosen ↔
      ¬ Balanced {delta | ∃ z, DetourDifference (edge z) (label z) (chosen z) delta}
        (max 1 (n + m)) := by
  sorry

/-- Theorem 2: two distinct best vectors per predecessor suffice under translation. -/
theorem two_best_survive_translation {I J : Type} [Fintype I] [Fintype J] [LinearOrder J]
    (w : J → ℝ) (A : I → Set (Summary J)) (delta : I → Summary J)
    (hfinite : ∀ i, (A i).Finite) (v : Summary J) :
    AmongTwo w (TranslatedUnion A delta) v ↔
    AmongTwo w (TranslatedUnion (fun i => {u | AmongTwo w (A i) u}) delta) v := by
  sorry

/-- Theorem 2: coordinate-indexed arc potentials characterize the competitor margin. -/
theorem margin_iff_coordinate_potentials {J V : Type} [Fintype J] [Fintype V]
    (edge : V → V → Prop) (label : V → V → Summary J) (w : J → ℝ)
    (source sink : V) (chosen : List V) (L : ℕ) (rank : V → ℕ)
    (hchosen : AlignmentPath edge source sink chosen)
    (hrank : ∀ u v, edge u v → rank u < rank v)
    (hnonneg : ∀ u v j, edge u v → 0 ≤ label u v j)
    (hbounded : ∀ h v j, AlignmentPath edge source v h → pathCount label h j ≤ (L : ℤ)) :
    (∀ h, AlignmentPath edge source sink h → pathCount label h ≠ pathCount label chosen →
      cost w (pathCount label chosen) + 1 ≤ cost w (pathCount label h)) ↔
    (∀ j, ∃ p : V × ℕ → ℝ, p (source, 0) = 0 ∧
      (∀ u v, Relation.ReflTransGen (coordinateArc edge label j L) (source, 0) u →
        coordinateArc edge label j L u v → p v ≤ p u + cost w (liftedLabel label u v)) ∧
      (∀ k, Relation.ReflTransGen (coordinateArc edge label j L) (source, 0) (sink, k) →
        (k : ℤ) ≠ pathCount label chosen j →
        cost w (pathCount label chosen) + 1 ≤ p (sink, k))) := by
  sorry

/-- Theorem 3: allow fan-boundary ties and compare paths using a fixed move order. -/
theorem lexicographic_detour_certificate (ell n m : ℕ) (order : Move → Fin 3)
    (horder : Function.Injective order)
    (chosen : ((Fin n → Fin ell) × (Fin m → Fin ell)) → List Vertex)
    (hchosen : ∀ z, AlignmentPath (alignmentArc n m) .source .sink (chosen z)) :
    let O := (Fin n → Fin ell) × (Fin m → Fin ell)
    let edge := alignmentArc n m
    let label : O → Vertex → Vertex → Summary (Coord ell) :=
      fun z => retainedLabel (List.ofFn z.1) (List.ofFn z.2)
    (∃ w : Coord ell → ℝ, ∀ z h, AlignmentPath edge .source .sink h →
      let change := cost w (pathCount (label z) h - pathCount (label z) (chosen z))
      0 ≤ change ∧ (earlier order h (chosen z) → 0 < change)) ↔
    ¬ MarkedBalanced {row | ∃ z, MarkedDifference edge (label z) order (chosen z) row}
      (max 1 (n + m)) := by
  sorry

end AlignmentDetoursChallenge
