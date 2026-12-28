module

public import Mathlib.Tactic
public import Mathlib.Data.Finset.Prod

@[expose] public section

namespace RowBarrier

inductive Letter where
  | gap | a | b
  deriving DecidableEq

/-- The genuine three-symbol scoring metric; g is a residue-gap cost, d a mismatch cost. -/
def symbolCost (g d : ℚ) : Letter → Letter → ℚ
  | .gap, .gap | .a, .a | .b, .b => 0
  | .a, .b | .b, .a => d
  | _, _ => g

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

def pairs (α β : Type*) [Fintype α] [Fintype β] : Finset (α × β) :=
  Finset.univ ×ˢ Finset.univ

def separated (a : α → ℕ) : Finset (α × α) :=
  (pairs α α).filter (fun z => a z.1 ≠ a z.2)

def matched (a : α → ℕ) (b : β → ℕ) : Finset (α × β) :=
  (pairs α β).filter (fun z => a z.1 = b z.2)

def moved (a : α → ℕ) (c : ℕ) : Finset α :=
  Finset.univ.filter (fun i => a i ≠ c)

def fixed (a : α → ℕ) (c : ℕ) : Finset α :=
  Finset.univ.filter (fun i => a i = c)

/-- Literal sum of induced pair costs. Within each letter class, ordered pairs are
counted with factor 1/2; diagonal terms vanish. Across classes every pair occurs once.
If residues occupy different columns, their pair projection has two residue-gap columns. -/
def score (g d : ℚ) (a : α → ℕ) (b : β → ℕ) : ℚ :=
  (∑ z ∈ pairs α α, if a z.1 = a z.2 then 0 else 2 * g) / 2 +
  (∑ z ∈ pairs β β, if b z.1 = b z.2 then 0 else 2 * g) / 2 +
  ∑ z ∈ pairs α β, if a z.1 = b z.2 then d else 2 * g

/-- Algebraic count form, proved equal to the literal score in score_eq_counts. -/
def countScore (g d : ℚ) (a : α → ℕ) (b : β → ℕ) : ℚ :=
  g * ((separated a).card + (separated b).card : ℚ) +
  2 * g * (Fintype.card α : ℚ) * (Fintype.card β : ℚ) -
  (2 * g - d) * ((matched a b).card : ℚ)

def changes (a : α → ℕ) (b : β → ℕ) (c e : ℕ) : ℕ :=
  (moved a c).card + (moved b e).card

def baseline (g : ℚ) (p q : ℕ) : ℚ := 2 * g * p * q

def drift (g d : ℚ) (p q : ℕ) : ℚ :=
  2 * g * p - (2 * g - d) * q

def increment (g D : ℚ) (k : ℕ) : ℚ := (k : ℚ) * (D - 2 * g * k)

/-- An explicit simultaneous row-gap insertion: selected A residues move to the B column. -/
def transfer (S : Finset α) (c e : ℕ) (i : α) : ℕ :=
  if i ∈ S then e else c

/-- Scores achieved by arbitrary reoptimization of at most k rows, preserving the
two frozen columns c and e. New residues may occupy any natural-numbered columns. -/
def attainable (g d : ℚ) (c e k : ℕ) : Set ℚ :=
  {v | ∃ (a : α → ℕ) (b : β → ℕ), changes a b c e ≤ k ∧ score g d a b = v}

end RowBarrier

namespace RowBarrier

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- A homopolymer row is its finite set of residue-column positions, in increasing
order. Equal cardinality L means the ungapped row is exactly A^L or B^L. -/
def HasLength (L : ℕ) (a : α → Finset ℕ) : Prop := ∀ i, (a i).card = L

def samePair (g : ℚ) (S T : Finset ℕ) : ℚ :=
  g * ((S \ T).card + (T \ S).card : ℚ)

def crossPair (g d : ℚ) (S T : Finset ℕ) : ℚ :=
  d * ((S ∩ T).card : ℚ) + samePair g S T

def withinScore (g : ℚ) (a : α → Finset ℕ) : ℚ :=
  (∑ z ∈ pairs α α, samePair g (a z.1) (a z.2)) / 2

/-- Actual sum of per-column symbol costs over every unordered pair of rows. -/
def homScore (g d : ℚ) (a : α → Finset ℕ) (b : β → Finset ℕ) : ℚ :=
  withinScore g a + withinScore g b + ∑ z ∈ pairs α β, crossPair g d (a z.1) (b z.2)

def homMatched (a : α → Finset ℕ) (b : β → Finset ℕ) : ℚ :=
  ∑ z ∈ pairs α β, ((a z.1 ∩ b z.2).card : ℚ)

def displacement (a : α → Finset ℕ) (P : Finset ℕ) : ℚ :=
  ∑ i, ((a i \ P).card : ℚ)

def changedRows (a : α → Finset ℕ) (P : Finset ℕ) : Finset α :=
  Finset.univ.filter (fun i => a i ≠ P)

def frozenRows (a : α → Finset ℕ) (P : Finset ℕ) : Finset α :=
  Finset.univ.filter (fun i => a i = P)

def rowChanges (a : α → Finset ℕ) (b : β → Finset ℕ) (P Q : Finset ℕ) : ℕ :=
  (changedRows a P).card + (changedRows b Q).card

def blockTransfer (S : Finset α) (P Q : Finset ℕ) (i : α) : Finset ℕ :=
  if i ∈ S then Q else P

def homAttainable (g d : ℚ) (L : ℕ) (P Q : Finset ℕ) (k : ℕ) : Set ℚ :=
  {v | ∃ (a : α → Finset ℕ) (b : β → Finset ℕ),
    HasLength L a ∧ HasLength L b ∧ rowChanges a b P Q ≤ k ∧ homScore g d a b = v}

/-- Literal frozen-profile preservation after deleting selected rows and all-gap
columns: surviving A rows share all L columns, surviving B rows share all L
columns, and every surviving A residue precedes every surviving B residue.
Empty surviving classes impose no conditions. Absolute column coordinates are
not fixed, so arbitrary global gap-column insertion is included. -/
def FrozenProfile (k : ℕ) (a : α → Finset ℕ) (b : β → Finset ℕ) : Prop :=
  ∃ (S : Finset α) (T : Finset β), S.card + T.card ≤ k ∧
    (∀ i j, i ∉ S → j ∉ S → a i = a j) ∧
    (∀ i j, i ∉ T → j ∉ T → b i = b j) ∧
    (∀ i j, i ∉ S → j ∉ T → ∀ u ∈ a i, ∀ v ∈ b j, u < v)

def fullAttainable (g d : ℚ) (L k : ℕ) : Set ℚ :=
  {v | ∃ (a : α → Finset ℕ) (b : β → Finset ℕ),
    HasLength L a ∧ HasLength L b ∧ FrozenProfile k a b ∧ homScore g d a b = v}

end RowBarrier

namespace RowBarrierChallenge

open RowBarrier

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

theorem metric_triangle (g d : ℚ) (hg : 0 ≤ g) (hd : 0 ≤ d) (hdg : d ≤ 2 * g)
    (x y z : Letter) : symbolCost g d x z ≤ symbolCost g d x y + symbolCost g d y z := by
  sorry

theorem metric_positive (g d : ℚ) (hg : 0 < g) (hd : 0 < d)
    (x y : Letter) (hxy : x ≠ y) : 0 < symbolCost g d x y := by
  sorry

theorem metric_symmetric (g d : ℚ) (x y : Letter) :
    symbolCost g d x y = symbolCost g d y x := by
  sorry

theorem metric_zero_iff (g d : ℚ) (hg : 0 < g) (hd : 0 < d) (x y : Letter) :
    symbolCost g d x y = 0 ↔ x = y := by
  sorry

theorem score_eq_counts (g d : ℚ) (a : α → ℕ) (b : β → ℕ) :
    score g d a b = countScore g d a b := by
  sorry

theorem pair_equal_length (g d : ℚ) (S T : Finset ℕ) (L : ℕ)
    (hS : S.card = L) (hT : T.card = L) :
    crossPair g d S T = 2 * g * L - (2 * g - d) * ((S ∩ T).card : ℚ) := by
  sorry

theorem within_displacement_lower (g : ℚ) (hg : 0 ≤ g) (L : ℕ)
    (a : α → Finset ℕ) (P : Finset ℕ) (ha : HasLength L a) (hP : P.card = L) :
    2 * g * ((frozenRows a P).card : ℚ) * displacement a P ≤ withinScore g a := by
  sorry

theorem intersection_anchor_bound (S T P Q : Finset ℕ) (hPQ : Disjoint P Q) :
    (S ∩ T).card ≤ (S \ P).card + (T \ Q).card := by
  sorry

theorem matching_displacement_upper (a : α → Finset ℕ) (b : β → Finset ℕ)
    (P Q : Finset ℕ) (hPQ : Disjoint P Q) :
    homMatched a b ≤ (Fintype.card β : ℚ) * displacement a P +
      (Fintype.card α : ℚ) * displacement b Q := by
  sorry

theorem displacement_upper (L : ℕ) (a : α → Finset ℕ) (P : Finset ℕ)
    (ha : HasLength L a) :
    displacement a P ≤ (L : ℚ) * ((changedRows a P).card : ℚ) := by
  sorry

theorem homScore_decomposition (g d : ℚ) (L : ℕ) (a : α → Finset ℕ)
    (b : β → Finset ℕ) (ha : HasLength L a) (hb : HasLength L b) :
    homScore g d a b = withinScore g a + withinScore g b +
      2 * g * L * (Fintype.card α : ℚ) * (Fintype.card β : ℚ) -
      (2 * g - d) * homMatched a b := by
  sorry

theorem hom_budget_lower (g d : ℚ) (hg : 0 ≤ g) (hdg : d ≤ 2 * g)
    (L : ℕ) (a : α → Finset ℕ) (b : β → Finset ℕ) (P Q : Finset ℕ)
    (ha : HasLength L a) (hb : HasLength L b) (hP : P.card = L) (hQ : Q.card = L)
    (hPQ : Disjoint P Q) (hpq : Fintype.card α ≤ Fintype.card β)
    (k : ℕ) (hk : rowChanges a b P Q ≤ k) :
    (L : ℚ) * baseline g (Fintype.card α) (Fintype.card β) +
      min 0 ((L : ℚ) * increment g (drift g d (Fintype.card α) (Fintype.card β)) k) ≤
      homScore g d a b := by
  sorry

theorem hom_global_lower (g d : ℚ) (hg : 0 ≤ g) (hdg : d ≤ 2 * g)
    (L : ℕ) (a : α → Finset ℕ) (b : β → Finset ℕ)
    (ha : HasLength L a) (hb : HasLength L b) :
    d * L * (Fintype.card α : ℚ) * (Fintype.card β : ℚ) ≤ homScore g d a b := by
  sorry

theorem block_has_length (S : Finset α) (L : ℕ) (P Q : Finset ℕ)
    (hP : P.card = L) (hQ : Q.card = L) : HasLength L (blockTransfer S P Q) := by
  sorry

theorem block_changes (S : Finset α) (P Q : Finset ℕ) (hPQ : P ≠ Q) :
    rowChanges (blockTransfer S P Q) (fun _ : β => Q) P Q = S.card := by
  sorry

theorem block_score_inflation (g d : ℚ) (L : ℕ) (S : Finset α) (P Q : Finset ℕ)
    (hP : P.card = L) (hQ : Q.card = L) (hPQ : Disjoint P Q) :
    homScore g d (blockTransfer S P Q) (fun _ : β => Q) =
      (L : ℚ) * score g d (transfer S 0 1) (fun _ : β => 1) := by
  sorry

theorem hom_transfer_score (g d : ℚ) (L : ℕ) (S : Finset α) (P Q : Finset ℕ)
    (hP : P.card = L) (hQ : Q.card = L) (hPQ : Disjoint P Q) :
    homScore g d (blockTransfer S P Q) (fun _ : β => Q) =
      (L : ℚ) * baseline g (Fintype.card α) (Fintype.card β) +
      (L : ℚ) * increment g (drift g d (Fintype.card α) (Fintype.card β)) S.card := by
  sorry

theorem hom_score_base (g d : ℚ) (L : ℕ) (P Q : Finset ℕ)
    (hP : P.card = L) (hQ : Q.card = L) (hPQ : Disjoint P Q) :
    homScore g d (fun _ : α => P) (fun _ : β => Q) =
      (L : ℚ) * baseline g (Fintype.card α) (Fintype.card β) := by
  sorry

theorem hom_score_joined (g d : ℚ) (L : ℕ) (P : Finset ℕ) (hP : P.card = L) :
    homScore g d (fun _ : α => P) (fun _ : β => P) =
      d * L * (Fintype.card α : ℚ) * (Fintype.card β : ℚ) := by
  sorry

theorem frozen_profile_anchors (L k : ℕ) (a : α → Finset ℕ) (b : β → Finset ℕ)
    (ha : HasLength L a) (hb : HasLength L b) (hf : FrozenProfile k a b)
    (hpq : Fintype.card α ≤ Fintype.card β) (hk : k < Fintype.card α) :
    ∃ P Q : Finset ℕ, P.card = L ∧ Q.card = L ∧ Disjoint P Q ∧ rowChanges a b P Q ≤ k := by
  sorry

theorem block_frozen_profile (S : Finset α) (P Q : Finset ℕ) (k : ℕ)
    (hk : S.card ≤ k) (horder : ∀ u ∈ P, ∀ v ∈ Q, u < v) :
    FrozenProfile k (blockTransfer S P Q) (fun _ : β => Q) := by
  sorry

theorem full_budget_lower_le (g d : ℚ) (hg : 0 ≤ g) (hdg : d ≤ 2 * g)
    (L k : ℕ) (a : α → Finset ℕ) (b : β → Finset ℕ)
    (ha : HasLength L a) (hb : HasLength L b) (hf : FrozenProfile k a b)
    (hpq : Fintype.card α ≤ Fintype.card β) (hk : k ≤ Fintype.card α) :
    (L : ℚ) * baseline g (Fintype.card α) (Fintype.card β) +
      min 0 ((L : ℚ) * increment g (drift g d (Fintype.card α) (Fintype.card β)) k) ≤
      homScore g d a b := by
  sorry

theorem full_exact_budget (g d : ℚ) (hg : 0 ≤ g) (hdg : d ≤ 2 * g)
    (L : ℕ) (hL : 0 < L) (P Q : Finset ℕ) (hP : P.card = L) (hQ : Q.card = L)
    (horder : ∀ u ∈ P, ∀ v ∈ Q, u < v)
    (hpq : Fintype.card α ≤ Fintype.card β) (k : ℕ) (hk : k ≤ Fintype.card α) :
    IsLeast (fullAttainable (α := α) (β := β) g d L k)
      ((L : ℚ) * baseline g (Fintype.card α) (Fintype.card β) +
        min 0 ((L : ℚ) * increment g (drift g d (Fintype.card α) (Fintype.card β)) k)) := by
  sorry

theorem full_global_endpoint (g d : ℚ) (hg : 0 ≤ g) (hdg : d ≤ 2 * g)
    (L k : ℕ) (Q : Finset ℕ) (hQ : Q.card = L) (hk : Fintype.card α ≤ k) :
    IsLeast (fullAttainable (α := α) (β := β) g d L k)
      (d * L * (Fintype.card α : ℚ) * (Fintype.card β : ℚ)) := by
  sorry

theorem full_local_iff (g d : ℚ) (hg : 0 ≤ g) (hdg : d ≤ 2 * g)
    (L : ℕ) (hL : 0 < L) (P Q : Finset ℕ) (hP : P.card = L) (hQ : Q.card = L)
    (horder : ∀ u ∈ P, ∀ v ∈ Q, u < v)
    (hpq : Fintype.card α ≤ Fintype.card β) (k : ℕ) (hk : k ≤ Fintype.card α)
    (hkpos : 0 < k) :
    (∀ (a : α → Finset ℕ) (b : β → Finset ℕ), HasLength L a → HasLength L b →
      FrozenProfile k a b →
      (L : ℚ) * baseline g (Fintype.card α) (Fintype.card β) ≤ homScore g d a b) ↔
      2 * g * k ≤ drift g d (Fintype.card α) (Fintype.card β) := by
  sorry

theorem hom_integer_family (G k L : ℕ) (hG : 1 ≤ G) (hL : 0 < L)
    (P Q : Finset ℕ) (hP : P.card = L) (hQ : Q.card = L) (hPQ : Disjoint P Q) :
    homScore G 1 (fun _ : Fin (2 * G * k + 1) => P)
      (fun _ : Fin (2 * G * k + 1) => Q) =
      (2 * G * L * (2 * G * k + 1) ^ 2 : ℚ) ∧
    homScore G 1 (fun _ : Fin (2 * G * k + 1) => Q)
      (fun _ : Fin (2 * G * k + 1) => Q) =
      (L * (2 * G * k + 1) ^ 2 : ℚ) ∧
    (∀ (a b : Fin (2 * G * k + 1) → Finset ℕ),
      HasLength L a → HasLength L b → rowChanges a b P Q ≤ k →
      (2 * G * L * (2 * G * k + 1) ^ 2 : ℚ) ≤ homScore G 1 a b) := by
  sorry

theorem full_integer_barrier (G k L : ℕ) (hG : 1 ≤ G)
    (a b : Fin (2 * G * k + 1) → Finset ℕ)
    (ha : HasLength L a) (hb : HasLength L b) (hf : FrozenProfile k a b) :
    (2 * G * L * (2 * G * k + 1) ^ 2 : ℚ) ≤ homScore G 1 a b := by
  sorry

theorem ratio_identity (G L N : ℚ) (hL : L ≠ 0) (hN : N ≠ 0) :
    (2 * G * L * N ^ 2) / (L * N ^ 2) = 2 * G := by
  sorry

end RowBarrierChallenge
