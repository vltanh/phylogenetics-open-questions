import Mathlib

-- BEGIN SHARED DEFINITIONS
open scoped BigOperators

/-! Shared definitions. A graft joins two disjoint copies of finite trees by an
edge between their roots. Labels may repeat; vertices are tree occurrences.
Thus zero-cost edges and repeated observed sequences are permitted. -/
namespace MSTCertificatesReplay

structure DistanceLaw {α : Type*} (d : α → α → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ d x y
  self : ∀ x, d x x = 0
  symm : ∀ x y, d x y = d y x
  triangle : ∀ x y z, d x z ≤ d x y + d y z

inductive Tree (α : Type*) where
  | tip : α → Tree α
  | graft : Tree α → Tree α → Tree α

@[reducible] def Tree.root {α : Type*} : Tree α → α
  | .tip a => a
  | .graft t _ => t.root

def Tree.nodes {α : Type*} [DecidableEq α] : Tree α → Finset α
  | .tip a => {a}
  | .graft t u => t.nodes ∪ u.nodes

def Tree.cost {α : Type*} (d : α → α → ℝ) : Tree α → ℝ
  | .tip _ => 0
  | .graft t u => t.cost d + u.cost d + d t.root u.root

def Tree.star {α : Type*} (a : α) : List α → Tree α
  | [] => .tip a
  | b :: bs => .graft (Tree.star a bs) (.tip b)

def Tree.map {α β : Type*} (f : α → β) : Tree α → Tree β
  | .tip a => .tip (f a)
  | .graft t u => .graft (t.map f) (u.map f)

inductive Route {α : Type*} : α → α → Type _ where
  | nil (a : α) : Route a a
  | step {a b c : α} : Route b c → Route a c

def Route.edge {α : Type*} (a b : α) : Route a b := .step (.nil b)

def Route.append {α : Type*} {a b c : α} (p : Route a b) (q : Route b c) : Route a c :=
  match p with
  | .nil _ => q
  | .step p' => .step (p'.append q)

def Route.reverse {α : Type*} {a b : α} (p : Route a b) : Route b a :=
  match p with
  | .nil a => .nil a
  | @Route.step _ a b c q => q.reverse.append (Route.edge b a)

def Route.nodes {α : Type*} [DecidableEq α] {a b : α} : Route a b → Finset α
  | .nil a => {a}
  | @Route.step _ a _ _ p => insert a p.nodes

def Route.cost {α : Type*} (d : α → α → ℝ) {a b : α} : Route a b → ℝ
  | .nil _ => 0
  | @Route.step _ a b _ p => d a b + p.cost d

def Route.asTree {α : Type*} {a b : α} : Route a b → Tree α
  | .nil a => .tip a
  | @Route.step _ a _ _ p => .graft (.tip a) p.asTree

/-- Terminal-only labelled trees have the same minimum as the usual metric MST:
identifying equal labels and deleting cycle edges converts one to a usual
spanning tree without increasing cost. -/
def IsMST {α : Type*} [DecidableEq α] (d : α → α → ℝ)
    (S : Finset α) (M : ℝ) : Prop :=
  (∃ t : Tree α, t.nodes = S ∧ t.cost d = M) ∧
    ∀ t : Tree α, t.nodes = S → M ≤ t.cost d

def IsDiameter {α : Type*} [DecidableEq α] (d : α → α → ℝ)
    (S : Finset α) (D : ℝ) : Prop :=
  (∀ a ∈ S, ∀ b ∈ S, d a b ≤ D) ∧ ∃ a ∈ S, ∃ b ∈ S, d a b = D

def IsSteinerOptimum {α : Type*} [DecidableEq α] (d : α → α → ℝ)
    (S : Finset α) (W : ℝ) : Prop :=
  (∃ t : Tree α, S ⊆ t.nodes ∧ t.cost d = W) ∧
    ∀ t : Tree α, S ⊆ t.nodes → W ≤ t.cost d

noncomputable def certificate (M D : ℝ) : ℝ := (M + D) / 2

noncomputable def ratioCertificate (M D : ℝ) : ℝ := 2 * M / (M + D)

/-- A certified lower bound on terminal-covering walks with prescribed endpoints.
Such walks can be shortcut to Hamiltonian paths in a pseudometric. -/
def PathLowerBound {α : Type*} [DecidableEq α] (d : α → α → ℝ)
    (S : Finset α) (a b : α) (H : ℝ) : Prop :=
  ∀ p : Route a b, p.nodes = S → H ≤ p.cost d

abbrev StarLeaf (m : ℕ) := Fin m ⊕ Bool
abbrev StarPoint (m : ℕ) := Option (StarLeaf m)

def radius (m : ℕ) (a b : ℝ) : StarPoint m → ℝ
  | none => 0
  | some (.inl _) => a
  | some (.inr _) => b

def starDistance (m : ℕ) (a b : ℝ) (x y : StarPoint m) : ℝ :=
  if x = y then 0 else radius m a b x + radius m a b y

def starTerminals (m : ℕ) : Finset (StarPoint m) := Finset.univ.image some

def anchor (m : ℕ) (hm : 0 < m) : StarPoint m := some (.inl ⟨0, hm⟩)

def starCharge (m : ℕ) (hm : 0 < m) (a b : ℝ) (x : StarPoint m) : ℝ :=
  if x = anchor m hm then 0 else
    match x with
    | none => 0
    | some _ => radius m a b x + a

def cutStep {α : Type*} (c : α → Bool) (x y : α) : ℕ :=
  if c x = c y then 0 else 1

def Route.crossings {α : Type*} (c : α → Bool) {a b : α} : Route a b → ℕ
  | .nil _ => 0
  | @Route.step _ a b _ p => cutStep c a b + p.crossings c

def cutMetric {α ι : Type*} [Fintype ι] (c : ι → α → Bool) (w : ι → ℝ)
    (x y : α) : ℝ := ∑ i, w i * (cutStep (c i) x y : ℝ)

def residual {α ι : Type*} [Fintype ι] (d : α → α → ℝ)
    (c : ι → α → Bool) (w : ι → ℝ) (x y : α) : ℝ := d x y - cutMetric c w x y

structure AdmissibleCuts {α ι : Type*} [DecidableEq α] [Fintype ι]
    (d : α → α → ℝ) (S : Finset α) (c : ι → α → Bool) (w : ι → ℝ) : Prop where
  nonnegative : ∀ i, 0 ≤ w i
  splits : ∀ i, ∃ x ∈ S, ∃ y ∈ S, c i x ≠ c i y
  dominated : ∀ x ∈ S, ∀ y ∈ S, cutMetric c w x y ≤ d x y

noncomputable def splitCertificate {α ι : Type*} [Fintype ι] (d : α → α → ℝ)
    (c : ι → α → Bool) (w : ι → ℝ) (N : ℝ) (a b : α) : ℝ :=
  (N + 2 * (∑ i, w i) - cutMetric c w a b + d a b) / 2

end MSTCertificatesReplay

namespace MSTCertificatesReplay

/-- Literal insertion/deletion scripts. A substitution can be performed as one
deletion and one insertion, so its cost is two in this model. -/
inductive EditWalk {α : Type*} : List α → List α → ℕ → Prop where
  | refl (s : List α) : EditWalk s s 0
  | erase (u : List α) (a : α) (v : List α) : EditWalk (u ++ a :: v) (u ++ v) 1
  | insert (u : List α) (a : α) (v : List α) : EditWalk (u ++ v) (u ++ a :: v) 1
  | trans {s t u : List α} {m n : ℕ} :
      EditWalk s t m → EditWalk t u n → EditWalk s u (m + n)

theorem EditWalk.reverse {α : Type*} {s t : List α} {n : ℕ}
    (h : EditWalk s t n) : EditWalk t s n := by
  induction h with
  | refl s => exact EditWalk.refl s
  | erase u a v => exact EditWalk.insert u a v
  | insert u a v => exact EditWalk.erase u a v
  | trans _ _ ih₁ ih₂ => simpa [Nat.add_comm] using EditWalk.trans ih₂ ih₁

theorem EditWalk.to_empty {α : Type*} (s : List α) : EditWalk s [] s.length := by
  induction s with
  | nil => exact EditWalk.refl []
  | cons a s ih =>
      have h : EditWalk (a :: s) s 1 := by simpa using EditWalk.erase [] a s
      simpa [List.length_cons, Nat.add_comm] using EditWalk.trans h ih

theorem edit_connected {α : Type*} (s t : List α) : ∃ n, EditWalk s t n :=
  ⟨s.length + t.length, EditWalk.trans (EditWalk.to_empty s) (EditWalk.to_empty t).reverse⟩

noncomputable def editNatDistance {α : Type*} (s t : List α) : ℕ := by
  classical
  exact Nat.find (edit_connected s t)

noncomputable def editDistance {α : Type*} (s t : List α) : ℝ := editNatDistance s t

def signedCount {α : Type*} [DecidableEq α] (a : α) (s : List α) : ℤ :=
  (s.map (fun b => if b = a then (1 : ℤ) else -1)).sum

def leafLength (m : ℕ) (a b : ℕ) : StarLeaf m → ℕ
  | .inl _ => a
  | .inr _ => b

def homopolymerWord (m : ℕ) (a b : ℕ) : StarPoint m → List (StarLeaf m)
  | none => []
  | some x => List.replicate (leafLength m a b x) x

end MSTCertificatesReplay
-- END SHARED DEFINITIONS

namespace MSTCertificatesChallenge

open MSTCertificatesReplay
open scoped BigOperators

section
variable {α : Type*} [DecidableEq α] {d : α → α → ℝ}

/-- Theorem 1. -/
theorem tree_open_walk (hd : DistanceLaw d) (t : MSTCertificatesReplay.Tree α) :
    ∀ a ∈ t.nodes, ∀ b ∈ t.nodes, ∃ p : Route a b,
      t.nodes ⊆ p.nodes ∧ p.cost d ≤ 2 * t.cost d - d a b := by
  sorry

end

section
variable {α : Type*} [DecidableEq α] {d : α → α → ℝ}

/-- Theorem 2, endpoints. -/
theorem mst_endpoint_bound (hd : DistanceLaw d) {S : Finset α} {M : ℝ}
    (hM : IsMST d S M) (t : MSTCertificatesReplay.Tree α) (hS : S ⊆ t.nodes)
    (a b : α) (ha : a ∈ S) (hb : b ∈ S) :
    M + d a b ≤ 2 * t.cost d := by
  sorry

end

section
variable {α : Type*} [DecidableEq α] {d : α → α → ℝ}

/-- Theorem 2, diameter. -/
theorem mst_diameter_bound (hd : DistanceLaw d) {S : Finset α} {M D : ℝ}
    (hM : IsMST d S M) (hD : IsDiameter d S D)
    (t : MSTCertificatesReplay.Tree α) (hS : S ⊆ t.nodes) : certificate M D ≤ t.cost d := by
  sorry

end

section
variable {α : Type*} [DecidableEq α] {d : α → α → ℝ}

/-- Corollary 3, star comparison. -/
theorem mst_star_upper (hd : DistanceLaw d) {S : Finset α} {M D : ℝ}
    (hM : IsMST d S M) (hD : IsDiameter d S D) :
    M ≤ ((S.card : ℝ) - 1) * D := by
  sorry

end

section
variable {α : Type*} [DecidableEq α] {d : α → α → ℝ}

/-- Corollary 3, certified ratio. -/
theorem certified_ratio (hd : DistanceLaw d) {S : Finset α} {M D W : ℝ}
    (hM : IsMST d S M) (hD : IsDiameter d S D)
    (hW : IsSteinerOptimum d S W) (hpos : 0 < M + D) :
    0 < W ∧ M / W ≤ ratioCertificate M D := by
  sorry

end

section
variable {α : Type*} [DecidableEq α] {d : α → α → ℝ}

/-- Corollary 3, prior bound. -/
theorem ratio_improves_prior (hd : DistanceLaw d) {S : Finset α} {M D : ℝ}
    (hM : IsMST d S M) (hD : IsDiameter d S D)
    (hk : 2 ≤ S.card) (hpos : 0 < M + D) :
    ratioCertificate M D ≤ 2 * ((S.card : ℝ) - 1) / (S.card : ℝ) := by
  sorry

end

section
variable {α : Type*} [DecidableEq α] {d : α → α → ℝ}

/-- Corollary 3, strictness. -/
theorem ratio_strict_iff {k M D : ℝ} (hk : 0 < k) (hpos : 0 < M + D) :
    ratioCertificate M D < 2 * (k - 1) / k ↔ M < (k - 1) * D := by
  sorry

end

section
variable {α : Type*} [DecidableEq α] {d : α → α → ℝ}

/-- Corollary 3, exactness. -/
theorem mst_is_optimal_of_diameter (hd : DistanceLaw d) {S : Finset α} {M : ℝ}
    (hM : IsMST d S M) (hD : IsDiameter d S M) : IsSteinerOptimum d S M := by
  sorry

end

section
variable {α : Type*} [DecidableEq α] {d : α → α → ℝ}

/-- Theorem 4. -/
theorem endpoint_path_certificate (hd : DistanceLaw d) {S : Finset α}
    {a b : α} {H : ℝ} (ha : a ∈ S) (hb : b ∈ S)
    (hH : PathLowerBound d S a b H) (t : MSTCertificatesReplay.Tree α) (ht : S ⊆ t.nodes) :
    (H + d a b) / 2 ≤ t.cost d := by
  sorry

end

section
variable {α : Type*} [DecidableEq α] {d : α → α → ℝ}

/-- Theorem 5, pseudometric. -/
theorem star_distance_law (m : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    DistanceLaw (starDistance m a b) := by
  sorry

end

section
variable {α : Type*} [DecidableEq α] {d : α → α → ℝ}

/-- Theorem 5, diameter. -/
theorem sharp_star_diameter (m : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IsDiameter (starDistance m a b) (starTerminals m) (2 * b) := by
  sorry

end

section
variable {α : Type*} [DecidableEq α] {d : α → α → ℝ}

/-- Theorem 5, MST. -/
theorem sharp_star_mst (m : ℕ) (hm : 0 < m) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    IsMST (starDistance m a b) (starTerminals m) (2 * (m : ℝ) * a + 2 * b) := by
  sorry

end

section
variable {α : Type*} [DecidableEq α] {d : α → α → ℝ}

/-- Theorem 5, optimum. -/
theorem sharp_star_optimum (m : ℕ) (hm : 0 < m) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    IsSteinerOptimum (starDistance m a b) (starTerminals m) ((m : ℝ) * a + 2 * b) := by
  sorry

end

section
variable {α : Type*} [DecidableEq α] {d : α → α → ℝ}

/-- Theorem 6. -/
theorem sharp_parameters (m : ℕ) (hm : 0 < m) (M D : ℝ)
    (hD : 0 ≤ D) (hlo : D ≤ M) (hhi : M ≤ ((m : ℝ) + 1) * D) :
    ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧
      IsMST (starDistance m a b) (starTerminals m) M ∧
      IsDiameter (starDistance m a b) (starTerminals m) D ∧
      IsSteinerOptimum (starDistance m a b) (starTerminals m) (certificate M D) := by
  sorry

end

section
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Lemma 7, MST. -/
theorem mst_isometric_image {da : α → α → ℝ} {db : β → β → ℝ}
    (hda : DistanceLaw da) (hdb : DistanceLaw db) (f : α → β)
    (hf : ∀ x y, db (f x) (f y) = da x y) {S : Finset α} {M : ℝ}
    (hM : IsMST da S M) : IsMST db (S.image f) M := by
  sorry

end

section
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Lemma 7, diameter. -/
theorem diameter_isometric_image {da : α → α → ℝ} {db : β → β → ℝ}
    (f : α → β) (hf : ∀ x y, db (f x) (f y) = da x y)
    {S : Finset α} {D : ℝ} (hD : IsDiameter da S D) :
    IsDiameter db (S.image f) D := by
  sorry

end

section
variable {α : Type*}

/-- Theorem 8, edit metric. -/
theorem edit_distance_law : DistanceLaw (editDistance (α := α)) := by
  sorry

end

section
variable {α : Type*}

/-- Theorem 8, empty string. -/
theorem editNat_empty (s : List α) : editNatDistance s [] = s.length := by
  sorry

end

section
variable {α : Type*}

/-- Theorem 8, distance. -/
theorem homopolymer_distance [DecidableEq α] (a b : α) (hne : a ≠ b) (p q : ℕ) :
    editNatDistance (List.replicate p a) (List.replicate q b) = p + q := by
  sorry

end

section
variable {α : Type*}

/-- Theorem 8, realization. -/
theorem homopolymer_isometry (m a b : ℕ) (x y : StarPoint m) :
    editDistance (homopolymerWord m a b x) (homopolymerWord m a b y) =
      starDistance m a b x y := by
  sorry

end

section
variable {α : Type*}

/-- Theorem 8, actual MST. -/
theorem homopolymer_mst (m : ℕ) (hm : 0 < m) (a b : ℕ) (hab : a ≤ b) :
    IsMST editDistance ((starTerminals m).image (homopolymerWord m a b))
      (2 * (m : ℝ) * (a : ℝ) + 2 * (b : ℝ)) := by
  sorry

end

section
variable {α : Type*}

/-- Theorem 8, actual diameter. -/
theorem homopolymer_diameter (m a b : ℕ) (hab : a ≤ b) :
    IsDiameter editDistance ((starTerminals m).image (homopolymerWord m a b))
      (2 * (b : ℝ)) := by
  sorry

end

section
variable {α : Type*}

/-- Theorem 8, actual optimum. -/
theorem homopolymer_optimum (m : ℕ) (hm : 0 < m) (a b : ℕ) (hab : a ≤ b) :
    IsSteinerOptimum editDistance ((starTerminals m).image (homopolymerWord m a b))
      ((m : ℝ) * (a : ℝ) + 2 * (b : ℝ)) := by
  sorry

end

section
variable {α ι : Type*} [DecidableEq α] [Fintype ι]

/-- Theorem 9. -/
theorem split_certificate_bound {d : α → α → ℝ} (hd : DistanceLaw d)
    {S : Finset α} (c : ι → α → Bool) (w : ι → ℝ)
    (hc : AdmissibleCuts d S c w) {N : ℝ} (hN : IsMST (residual d c w) S N)
    (a b : α) (ha : a ∈ S) (hb : b ∈ S) (t : MSTCertificatesReplay.Tree α) (ht : S ⊆ t.nodes) :
    splitCertificate d c w N a b ≤ t.cost d := by
  sorry

end

section
variable {α ι : Type*} [DecidableEq α] [Fintype ι]

/-- Theorem 9, residual diameter. -/
theorem split_diameter_certificate {d : α → α → ℝ} (hd : DistanceLaw d)
    {S : Finset α} (c : ι → α → Bool) (w : ι → ℝ)
    (hc : AdmissibleCuts d S c w) {N R : ℝ}
    (hN : IsMST (residual d c w) S N) (hR : IsDiameter (residual d c w) S R)
    (t : MSTCertificatesReplay.Tree α) (ht : S ⊆ t.nodes) :
    (∑ i, w i) + (N + R) / 2 ≤ t.cost d := by
  sorry

end

section
variable {α ι : Type*} [DecidableEq α] [Fintype ι]

/-- Corollary 10, metric lower bound. -/
theorem exact_cut_lower_bound {d : α → α → ℝ} (hd : DistanceLaw d)
    {S : Finset α} (hne : S.Nonempty) (c : ι → α → Bool) (w : ι → ℝ)
    (hc : AdmissibleCuts d S c w)
    (he : ∀ x ∈ S, ∀ y ∈ S, d x y = cutMetric c w x y)
    (t : MSTCertificatesReplay.Tree α) (ht : S ⊆ t.nodes) : (∑ i, w i) ≤ t.cost d := by
  sorry

end

section
variable {α ι : Type*} [DecidableEq α] [Fintype ι]

/-- Corollary 10, actual realization. -/
theorem exact_cut_realization {d : α → α → ℝ} (hd : DistanceLaw d)
    {S : Finset α} (hne : S.Nonempty) (c : ι → α → Bool) (w : ι → ℝ)
    (hc : AdmissibleCuts d S c w)
    (he : ∀ x ∈ S, ∀ y ∈ S, d x y = cutMetric c w x y)
    (t : MSTCertificatesReplay.Tree α) (ht : S ⊆ t.nodes) (hw : t.cost d = ∑ i, w i) :
    IsSteinerOptimum d S (∑ i, w i) := by
  sorry

end

end MSTCertificatesChallenge
