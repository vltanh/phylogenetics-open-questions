import Mathlib

-- BEGIN SHARED DEFINITIONS
/-! Exact combinatorial representations.  A peel record `(v,p)` removes the
current leaf v through its sole remaining neighbour p.  Its reversal grows the
same tree by attaching fresh vertices.  The terminal edge has two orientations
in RawTrace and one canonical orientation in ConeTrace. -/
namespace NJConeCounts

variable {α : Type*} [DecidableEq α]

def support (B : Finset α) (xs : List (α × α)) : Finset α :=
  B ∪ (xs.map Prod.fst).toFinset

def Peel (B : Finset α) : List (α × α) → Prop
  | [] => True
  | (v, p) :: xs => v ∉ support B xs ∧ p ∈ support B xs ∧ Peel B xs

def Grow (B : Finset α) : List (α × α) → Prop
  | [] => True
  | (v, p) :: xs => v ∉ B ∧ p ∈ B ∧ Grow (insert v B) xs

def edgeSet (a b : α) : List (α × α) → Finset (α × α)
  | [] => {(a, b), (b, a)}
  | (v, p) :: xs => insert (v, p) (insert (p, v) (edgeSet a b xs))

abbrev Encoding (α : Type*) (k : ℕ) := (α × α) × (Fin k → α × α)

def moves {k : ℕ} (x : Encoding α k) : List (α × α) := List.ofFn x.2

def flip {k : ℕ} (x : Encoding α k) : Encoding α k :=
  ((x.1.2, x.1.1), x.2)

def Valid {k : ℕ} (E : Finset (α × α)) (x : Encoding α k) : Prop :=
  Peel {x.1.1, x.1.2} (moves x) ∧ edgeSet x.1.1 x.1.2 (moves x) = E

abbrev RawTrace [Fintype α] (k : ℕ) (E : Finset (α × α)) :=
  {x : Encoding α k // x.1.1 ≠ x.1.2 ∧ Valid E x}

abbrev ConeTrace [LinearOrder α] [Fintype α] (k : ℕ) (E : Finset (α × α)) :=
  {x : Encoding α k // x.1.1 < x.1.2 ∧ Valid E x}

noncomputable instance rawTraceFintype [Fintype α] (k : ℕ) (E : Finset (α × α)) :
    Fintype (RawTrace k E) := Fintype.ofFinite _

noncomputable instance coneTraceFintype [LinearOrder α] [Fintype α]
    (k : ℕ) (E : Finset (α × α)) : Fintype (ConeTrace k E) := Fintype.ofFinite _

/-- Rooted internal branch; `empty` denotes an external bough. -/
inductive Branch
  | empty
  | node (left right : Branch)
  deriving DecidableEq, Repr

def Branch.size : Branch → ℕ
  | .empty => 0
  | .node a b => a.size + b.size + 1

def Branch.hook : Branch → ℕ
  | .empty => 1
  | .node a b => (a.size + b.size + 1) * a.hook * b.hook

/-- An interleaving is specified by the positions occupied by the left branch. -/
def Slots (a b : ℕ) := {S : Finset (Fin (a + b)) // S.card = a}

/-- Literal shuffle encodings of all descendant-before-parent event orders. -/
def Branch.Schedule : Branch → Type
  | .empty => Unit
  | .node a b => Slots a.size b.size × a.Schedule × b.Schedule

noncomputable instance slotsFintype (a b : ℕ) : Fintype (Slots a b) :=
  inferInstanceAs (Fintype {S : Finset (Fin (a+b)) // S.card = a})

noncomputable instance scheduleFintype (t : Branch) : Fintype t.Schedule := by
  induction t with
  | empty => exact inferInstanceAs (Fintype Unit)
  | node a b ha hb =>
    letI := ha
    letI := hb
    exact inferInstanceAs (Fintype (Slots a.size b.size × a.Schedule × b.Schedule))

noncomputable def Branch.count (t : Branch) : ℕ := Fintype.card t.Schedule

def Branch.recCount : Branch → ℕ
  | .empty => 1
  | .node a b => (a.size + b.size).choose a.size * a.recCount * b.recCount

def rootCount (a b c : Branch) : ℕ :=
  (a.size + b.size + c.size).choose a.size *
  (b.size + c.size).choose b.size * a.recCount * b.recCount * c.recCount

/-- Number of ways to interleave four rooted branches around the terminal edge. -/
def edgeCount (a b c d : Branch) : ℕ :=
  (a.size + b.size + c.size + d.size).choose (a.size + b.size) *
  (a.size + b.size).choose a.size * (c.size + d.size).choose c.size *
  a.recCount * b.recCount * c.recCount * d.recCount

def RootSchedule (a b c : Branch) :=
  Slots a.size (b.size + c.size) × Slots b.size c.size ×
  a.Schedule × b.Schedule × c.Schedule

noncomputable instance rootScheduleFintype (a b c : Branch) :
    Fintype (RootSchedule a b c) :=
  inferInstanceAs (Fintype (Slots a.size (b.size + c.size) ×
    Slots b.size c.size × a.Schedule × b.Schedule × c.Schedule))

/-- Q entries in the lift replacing z by a,b.  There are n other active nodes.
`S` is the sum of z-to-other distances, and `R`,`R'` are the indicated rows
restricted to other nodes.  These are the literal expanded NJ row sums. -/
def qLiftAB (n : ℚ) (t M S : ℚ) :=
  n * (2 * t) - 2 * (2 * t + S + n * (t + M))
def qLiftAK (n t M S z R : ℚ) :=
  n * (z + t + M) - (2 * t + S + n * (t + M)) - (2 * (z + t + M) + R)
def qLiftKL (n t M z z' R R' d : ℚ) :=
  n * d - (2 * (z + t + M) + R) - (2 * (z' + t + M) + R')


/-- Binary words specifying actual order-preserving interleavings. -/
inductive Shuffle : ℕ → ℕ → Type
  | done : Shuffle 0 0
  | left {a b : ℕ} : Shuffle a b → Shuffle (a + 1) b
  | right {a b : ℕ} : Shuffle a b → Shuffle a (b + 1)

def Shuffle.numerator : {a b : ℕ} → Shuffle a b → ℕ
  | _, _, .done => 1
  | a + 1, _, .left w => (a + 1) * w.numerator
  | _, b + 1, .right w => (b + 1) * w.numerator


end NJConeCounts
-- END SHARED DEFINITIONS

namespace NJConeCountsChallenge
open NJConeCounts

section
variable {α : Type*} [DecidableEq α]

/-- Theorem 1: peel/growth reversal. -/
theorem peel_iff_reverse_growth (B : Finset α) (xs : List (α × α)) :
    Peel B xs ↔ Grow B xs.reverse := by
  sorry
end

section
variable {α : Type*} [DecidableEq α]

/-- Theorem 1: actual degree-one deletion. -/
theorem peel_head_is_leaf (a b v p : α) (xs : List (α × α))
    (h : Peel {a, b} ((v, p) :: xs)) (z : α) :
    (v, z) ∈ edgeSet a b ((v, p) :: xs) ↔ z = p := by
  sorry
end

section

/-- Theorem 1: degree-three vertex has two active boughs. -/
theorem leaf_has_two_boughs (internal external : ℕ)
    (hdegree : internal + external = 3) (hleaf : internal = 1) : external = 2 := by
  sorry
end

section
variable {α : Type*} [DecidableEq α]
variable [LinearOrder α] [Fintype α] (k : ℕ) (E : Finset (α × α))

/-- Theorem 1: explicit final-pair quotient. -/
theorem terminal_pair_bijection :
    Nonempty (RawTrace k E ≃ ConeTrace k E × Bool) := by
  sorry
end

section
variable {α : Type*} [DecidableEq α]
variable [LinearOrder α] [Fintype α] (k : ℕ) (E : Finset (α × α))

/-- Theorem 1: every final-pair fibre has size two. -/
theorem raw_card_twice_cone_card :
    Fintype.card (RawTrace k E) = 2 * Fintype.card (ConeTrace k E) := by
  sorry
end

section

/-- Theorem 2: rooted branch hook formula. -/
theorem schedule_hook_formula (t : Branch) :
    Fintype.card t.Schedule * t.hook = t.size.factorial := by
  sorry
end

section

/-- Theorem 2: rooted three-branch shuffle count. -/
theorem root_schedule_card (a b c : Branch) :
    Fintype.card (RootSchedule a b c) = rootCount a b c := by
  sorry
end

section

/-- Theorem 2: rational root hook formula. -/
theorem root_count_division (a b c : Branch) :
    (rootCount a b c : ℚ) = ((a.size + b.size + c.size).factorial : ℚ) /
      ((a.hook : ℚ) * b.hook * c.hook) := by
  sorry
end

section

/-- Theorem 2: disjoint union over all roots. -/
theorem all_roots_count {ι : Type*} [Fintype ι] (a b c : ι → Branch) :
    Fintype.card (Σ i, RootSchedule (a i) (b i) (c i)) =
      ∑ i, rootCount (a i) (b i) (c i) := by
  sorry
end

section

/-- Theorem 2 and Section 6: conditional formal cone-count contract. -/
theorem fixed_topology_cone_count {α : Type*} [LinearOrder α] [Fintype α]
    {ι : Type*} [Fintype ι] (k : ℕ) (E : Finset (α × α)) (a b c : ι → Branch)
    (root_decomposition : RawTrace k E ≃ Σ r, RootSchedule (a r) (b r) (c r)) :
    (Fintype.card (ConeTrace k E) : ℚ) = (1 / 2 : ℚ) *
      ∑ r, (((a r).size + (b r).size + (c r).size).factorial : ℚ) /
        (((a r).hook : ℚ) * (b r).hook * (c r).hook) := by
  sorry
end

section

/-- Theorem 2: adjacent-root identity. -/
theorem reroot_identity (a b c d : Branch) :
    rootCount a b (.node c d) * (c.size + d.size + 1) =
      rootCount c d (.node a b) * (a.size + b.size + 1) := by
  sorry
end

section

/-- Theorem 2: terminal-edge distribution. -/
theorem terminal_edge_identity (a b c d : Branch) :
    edgeCount a b c d * (a.size + b.size + c.size + d.size + 1) =
      rootCount a b (.node c d) * (c.size + d.size + 1) := by
  sorry
end

section

/-- Equation (3): subcubic degree-product algebra. -/
theorem subcubic_degree_bound (b k : ℕ) : 2 ^ (k + 2 * b) ≤ 6 ^ b * 2 ^ k := by
  sorry
end

section

/-- Equation (3): strictness if a degree-three core vertex exists. -/
theorem subcubic_degree_bound_strict (b k : ℕ) (hb : 0 < b) :
    2 ^ (k + 2 * b) < 6 ^ b * 2 ^ k := by
  sorry
end

section

/-- Proposition 3: exact shuffle probability numerator. -/
theorem shuffle_numerator {a b : ℕ} (w : Shuffle a b) :
    w.numerator = a.factorial * b.factorial := by
  sorry
end

section

/-- Proposition 3: uniform binary interleaving. -/
theorem shuffle_uniform {a b : ℕ} (w : Shuffle a b) :
    (w.numerator : ℚ) / ((a + b).factorial : ℚ) =
      1 / ((a + b).choose a : ℚ) := by
  sorry
end

section

/-- Proposition 3: root-weighted mixture. -/
theorem root_mixture_uniform (r total : ℚ) (hr : r ≠ 0) (ht : total ≠ 0) :
    (r / total) * (1 / r) = 1 / total := by
  sorry
end

section

/-- Proposition 3: two-to-one pushforward probability. -/
theorem terminal_quotient_uniform (cones : ℚ) (hc : cones ≠ 0) :
    1 / (2 * cones) + 1 / (2 * cones) = 1 / cones := by
  sorry
end

section

/-- Proposition 4: selected-pair Q slope. -/
theorem lift_ab_slope (n t M S : ℚ) :
    qLiftAB n t M S = qLiftAB n t 0 S - 2 * n * M := by
  sorry
end

section

/-- Proposition 4: sharing-pair Q slope. -/
theorem lift_share_slope (n t M S z R : ℚ) :
    qLiftAK n t M S z R = qLiftAK n t 0 S z R - 2 * M := by
  sorry
end

section

/-- Proposition 4: disjoint-pair Q slope. -/
theorem lift_disjoint_slope (n t M z z' R R' d : ℚ) :
    qLiftKL n t M z z' R R' d = qLiftKL n t 0 z z' R R' d - 4 * M := by
  sorry
end

section

/-- Proposition 4: literal NJ reduction. -/
theorem lift_reduction (z t M : ℚ) :
    ((z + t + M) + (z + t + M) - 2 * t) / 2 = z + M := by
  sorry
end

section

/-- Proposition 4: pendant-shift invariance. -/
theorem q_shift (r d rowi rowj si sj total : ℚ) :
    (r - 2) * (d + si + sj) - (rowi + (r - 2) * si + total) -
      (rowj + (r - 2) * sj + total) =
        (r - 2) * d - rowi - rowj - 2 * total := by
  sorry
end

section

/-- Proposition 4: strict finite gap. -/
theorem lift_positive_gap (chosen other B slope : ℚ)
    (hc : |chosen| ≤ B) (ho : |other| ≤ B) (hs : 2 ≤ slope) :
    0 < other - chosen + slope * (1 + B) := by
  sorry
end

section

/-- Proposition 4: forced unique Q minimum above four boughs. -/
theorem lift_unique_ab (n t S z R z' R' d B : ℚ) (hn : 3 ≤ n)
    (hab : |qLiftAB n t 0 S| ≤ B)
    (hak : |qLiftAK n t 0 S z R| ≤ B)
    (hkl : |qLiftKL n t 0 z z' R R' d| ≤ B) :
    qLiftAB n t (1 + B) S < qLiftAK n t (1 + B) S z R ∧
    qLiftAB n t (1 + B) S < qLiftKL n t (1 + B) z z' R R' d := by
  sorry
end

section

/-- Proposition 4: complementary-pair identity at four boughs. -/
theorem four_pair_tie (ab ac ad bc bd cd : ℚ) :
    2 * ab - (ab + ac + ad) - (ab + bc + bd) =
      2 * cd - (ac + bc + cd) - (ad + bd + cd) := by
  sorry
end

section

/-- Proposition 4: strict metric lift. -/
theorem lift_triangles (zi zj dij t M : ℚ)
    (hzi : 0 < zi) (hzj : 0 < zj) (ht : 0 < t) (hM : 0 ≤ M)
    (h1 : dij < zi + zj) (h2 : zj < zi + dij) (h3 : zi < zj + dij) :
    0 < zi + t + M ∧
    dij < (zi + t + M) + (zj + t + M) ∧
    zj + t + M < (zi + t + M) + dij ∧
    zi + t + M < (zj + t + M) + dij ∧
    2 * t < (zi + t + M) + (zi + t + M) ∧
    zi + t + M < 2 * t + (zi + t + M) := by
  sorry
end

end NJConeCountsChallenge
