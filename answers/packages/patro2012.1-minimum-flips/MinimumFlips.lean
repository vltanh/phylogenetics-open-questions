import Std

/-! Unit-cost Minimum Flips on binary cherries. A block is the four observed
interactions between two *different* families. Bits 0,1 form the first row.
A physical event can occur only during the intersection of two lifetimes.
Histories are stored by unordered family pair. Independently timed flips
in different blocks can be united because they use the same duplication times. -/

namespace MinimumFlips

inductive Side where | parent | first | second
  deriving DecidableEq, Repr

abbrev Event := Side × Side
abbrev Mask := BitVec 4

def rectangle : Event → Mask
  | (.parent, .parent) => 15
  | (.first, .parent) => 3
  | (.second, .parent) => 12
  | (.parent, .first) => 5
  | (.parent, .second) => 10
  | (.first, .first) => 1
  | (.first, .second) => 2
  | (.second, .first) => 4
  | (.second, .second) => 8

/-- A child is a descendant of its parent and of its own terminal lineage. -/
def containsChild : Side → Bool → Bool
  | .parent, _ => true
  | .first, child => !child
  | .second, child => child

def cellMask (i j : Bool) : Mask :=
  if i then (if j then 8 else 4) else (if j then 2 else 1)

/-- The bit numbering realizes the Cartesian product of descendant sets. -/
theorem rectangle_semantics (x y : Side) (i j : Bool) :
    ((rectangle (x,y) &&& cellMask i j) != 0) = (containsChild x i && containsChild y j) := by
  cases x <;> cases y <;> cases i <;> cases j <;> decide

def alive (split time : Nat) : Side → Prop
  | .parent => time < split
  | .first | .second => split ≤ time

def available (rowFirst : Bool) : Event → Bool
  | (.first, .parent) | (.second, .parent) => rowFirst
  | (.parent, .first) | (.parent, .second) => !rowFirst
  | _ => true

/-- Half-open lifetimes, with positive, distinct duplication times. -/
theorem coexistence {r c : Nat} (hr : 0 < r) (hc : 0 < c) (hne : r ≠ c)
    (x y : Side) :
    (∃ t, alive r t x ∧ alive c t y) ↔ available (decide (r < c)) (x,y) = true := by
  constructor
  · rintro ⟨t,hx,hy⟩
    cases x <;> cases y <;> simp_all [alive, available] <;> omega
  · intro h
    cases x <;> cases y <;> simp_all [alive, available] <;>
      first | exact ⟨0, by omega, by omega⟩
            | exact ⟨r, by omega, by omega⟩
            | exact ⟨c, by omega, by omega⟩
            | exact ⟨r+c, by omega, by omega⟩

def effect : List Event → Mask
  | [] => 0
  | e :: es => rectangle e ^^^ effect es

def rowStripe (b : Mask) : Bool := b == 3 || b == 12
def colStripe (b : Mask) : Bool := b == 5 || b == 10

/-- Cheapest cost when the two duplications may be ordered locally. -/
def baseline (b : Mask) : Nat :=
  if b == 0 then 0
  else if rowStripe b || colStripe b || b == 15 ||
      b == 1 || b == 2 || b == 4 || b == 8 then 1
  else 2

def penalty (rowFirst : Bool) (b : Mask) : Nat :=
  if (rowStripe b && !rowFirst) || (colStripe b && rowFirst) then 1 else 0

def score (rowFirst : Bool) (b : Mask) : Nat := baseline b + penalty rowFirst b

private def sides := [Side.parent, .first, .second]
private def events : List Event := sides.flatMap fun x => sides.map fun y => (x,y)
private def words : List (List Event) :=
  [[]] ++ events.map (fun e => [e]) ++ events.flatMap (fun e => events.map fun f => [e,f])

/-- The search here has fixed size (91 words), independent of the input. -/
def witness (d : Bool) (b : Mask) : List Event :=
  ((words.find? fun w => effect w == b && w.all (available d) && w.length == score d b)).getD []

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem witness_spec : ∀ (d : Bool) (b : Mask),
    effect (witness d b) = b ∧ (witness d b).all (available d) = true ∧
    (witness d b).length = score d b := by decide

private theorem score_le_two : ∀ (d : Bool) (b : Mask), score d b ≤ 2 := by decide

private theorem one_event (d : Bool) (e : Event) (he : available d e = true) :
    score d (rectangle e) ≤ 1 := by
  obtain ⟨x,y⟩ := e
  cases d <;> cases x <;> cases y <;> revert he <;> decide

/-- Lower bound for every finite flip list, including ones with cancellations. -/
theorem block_lower (d : Bool) (w : List Event) (hw : w.all (available d) = true) :
    score d (effect w) ≤ w.length := by
  cases w with
  | nil => cases d <;> decide
  | cons e tail =>
    cases tail with
    | nil =>
      have he : available d e = true := by simpa using hw
      simpa [effect] using one_event d e he
    | cons f rest =>
      exact Nat.le_trans (score_le_two d _) (by simp)

structure Block (α : Type) where
  row : α
  col : α
  target : Mask

abbrev Rank (α : Type) := α → Nat

def firstRow (rank : Rank α) (b : Block α) : Bool := decide (rank b.row < rank b.col)

def baseSum (bs : List (Block α)) : Nat := (bs.map (fun b => baseline b.target)).sum

def backwards (rank : Rank α) (bs : List (Block α)) : Nat :=
  (bs.map (fun b => penalty (firstRow rank b) b.target)).sum

/-- A history is an arbitrary list of physical flips in each block. The family
split times are shared across *all* blocks. The final parameter counts flips. -/
inductive Realizes (rank : Rank α) : List (Block α) → Nat → Prop where
  | nil : Realizes rank [] 0
  | cons {b : Block α} {bs n} (w : List Event)
      (timed : ∀ e ∈ w, ∃ t, alive (rank b.row) t e.1 ∧ alive (rank b.col) t e.2)
      (target : effect w = b.target) (tail : Realizes rank bs n) :
      Realizes rank (b :: bs) (w.length + n)

def ProperTimes (rank : Rank α) (bs : List (Block α)) : Prop :=
  ∀ b ∈ bs, 0 < rank b.row ∧ 0 < rank b.col ∧ rank b.row ≠ rank b.col

private theorem physical_iff {rank : Rank α} {b : Block α} (w : List Event)
    (times : 0 < rank b.row ∧ 0 < rank b.col ∧ rank b.row ≠ rank b.col) :
    (∀ e ∈ w, ∃ t, alive (rank b.row) t e.1 ∧ alive (rank b.col) t e.2) ↔
      w.all (available (firstRow rank b)) = true := by
  simp only [List.all_eq_true, firstRow]
  constructor
  · intro h e he
    exact (coexistence times.1 times.2.1 times.2.2 e.1 e.2).mp (h e he)
  · intro h e he
    exact (coexistence times.1 times.2.1 times.2.2 e.1 e.2).mpr (h e he)

theorem history_lower {rank : Rank α} {bs : List (Block α)} {n : Nat}
    (h : Realizes rank bs n) (ht : ProperTimes rank bs) :
    baseSum bs + backwards rank bs ≤ n := by
  induction h with
  | nil => simp [baseSum, backwards]
  | @cons b bs n w timed target tail ih =>
    have hw := block_lower _ w ((physical_iff w (ht b (by simp))).mp timed)
    rw [target] at hw
    have htail := ih (fun x hx => ht x (by simp [hx]))
    simp [baseSum, backwards, score] at hw htail ⊢
    omega

theorem history_attains (rank : Rank α) (bs : List (Block α)) (ht : ProperTimes rank bs) :
    Realizes rank bs (baseSum bs + backwards rank bs) := by
  induction bs with
  | nil => exact .nil
  | cons b bs ih =>
    let d := firstRow rank b
    obtain ⟨he,ha,hl⟩ := witness_spec d b.target
    have timed := (physical_iff (witness d b.target) (ht b (by simp))).mpr ha
    have hist := Realizes.cons _ timed he (ih (fun x hx => ht x (by simp [hx])))
    rw [hl] at hist
    have eqn : baseSum (b :: bs) + backwards rank (b :: bs) =
        score d b.target + (baseSum bs + backwards rank bs) := by
      simp [baseSum, backwards, score, d]
      omega
    rwa [eqn]

/-- A schedule formulation of the decision problem. Strict ranks suffice after
breaking tied split times. On finite inputs they can be compressed to 1,...,n. -/
def Schedule (rank : Rank α) : Prop :=
  (∀ x, 0 < rank x) ∧ (∀ x y, rank x = rank y → x = y)

def Within (bs : List (Block α)) (budget : Nat) : Prop :=
  ∃ rank, Schedule rank ∧ ∃ n, Realizes rank bs n ∧ n ≤ budget

theorem threshold_iff (bs : List (Block α)) (distinct : ∀ b ∈ bs, b.row ≠ b.col)
    (budget : Nat) :
    Within bs budget ↔ ∃ rank, Schedule rank ∧ baseSum bs + backwards rank bs ≤ budget := by
  have ht (r : Rank α) (hs : Schedule r) : ProperTimes r bs :=
    fun b hb => ⟨hs.1 _, hs.1 _, fun h => distinct b hb (hs.2 _ _ h)⟩
  constructor
  · rintro ⟨r,hs,n,hn,hk⟩
    exact ⟨r,hs,Nat.le_trans (history_lower hn (ht r hs)) hk⟩
  · rintro ⟨r,hs,hk⟩
    exact ⟨r,hs,_,history_attains r bs (ht r hs),hk⟩

/-- Non-interacting family pairs contribute nothing, even if flips on
them are allowed. This justifies the sparse representation of the reduction. -/
theorem strip_empty (bs : List (Block α)) (distinct : ∀ b ∈ bs, b.row ≠ b.col)
    (budget : Nat) :
    Within (bs.filter (fun b => b.target != 0)) budget ↔ Within bs budget := by
  have keep : ∀ b ∈ bs.filter (fun b => b.target != 0), b.row ≠ b.col :=
    fun b hb => distinct b (List.mem_filter.mp hb).1
  rw [threshold_iff _ keep, threshold_iff _ distinct]
  have sums (r : Rank α) : baseSum (bs.filter (fun b => b.target != 0)) = baseSum bs ∧
      backwards r (bs.filter (fun b => b.target != 0)) = backwards r bs := by
    clear keep distinct
    induction bs with
    | nil => exact ⟨rfl,rfl⟩
    | cons b bs ih =>
      by_cases h : b.target = (0#4)
      · have z : penalty (firstRow r b) (0#4) = 0 := by cases firstRow r b <;> decide
        simpa [List.filter_cons, h, baseSum, backwards, baseline, z] using ih
      · simpa [List.filter_cons, h, baseSum, backwards] using ih
  constructor <;> rintro ⟨r,hr,h⟩ <;> refine ⟨r,hr,?_⟩ <;>
    obtain ⟨hb,hp⟩ := sums r <;> omega

def encode (e : α × α) : Block α := ⟨e.1,e.2,3⟩
def backwardCount (r : Rank α) (es : List (α × α)) : Nat :=
  (es.filter (fun e => decide (¬ r e.1 < r e.2))).length

private theorem stripe_sum (r : Rank α) (es : List (α × α)) :
    baseSum (es.map encode) = es.length ∧
    backwards r (es.map encode) = backwardCount r es := by
  induction es with
  | nil => exact ⟨rfl,rfl⟩
  | cons e es ih =>
    by_cases h : r e.1 < r e.2 <;> have hh : (r e.2 ≤ r e.1) = (¬ r e.1 < r e.2) := propext (by omega) <;>
      simp [baseSum, backwards, backwardCount, firstRow, encode, baseline, penalty,
        rowStripe, colStripe, List.filter_cons, hh, h, Nat.add_comm] at ih ⊢ <;> omega

/-- For an oriented simple graph each encoded block is a different family
pair. The target budget is m+k. Isolated families may be included in α. -/
theorem reduction (es : List (α × α)) (loopless : ∀ e ∈ es, e.1 ≠ e.2) (k : Nat) :
    Within (es.map encode) (es.length + k) ↔
      ∃ r, Schedule r ∧ backwardCount r es ≤ k := by
  have distinct : ∀ b ∈ es.map encode, b.row ≠ b.col := by
    intro b hb
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hb
    exact loopless e he
  rw [threshold_iff _ distinct]
  constructor <;> rintro ⟨r,hr,hk⟩ <;> refine ⟨r,hr,?_⟩ <;>
    obtain ⟨hb,hp⟩ := stripe_sum r es <;> omega


/-- The two observed degrees include every incoming stripe once on each
child, and every outgoing stripe twice on the child supporting that row. -/
theorem low_degree_indegree {incoming out₀ out₁ : Nat}
    (left : incoming + 2*out₀ ≤ 3) (right : incoming + 2*out₁ ≤ 3)
    (outgoing : 0 < out₀ + out₁) : incoming ≤ 1 := by omega

theorem degree_two_no_transit {incoming out₀ out₁ : Nat}
    (left : incoming + 2*out₀ ≤ 2) (right : incoming + 2*out₁ ≤ 2)
    (outgoing : 0 < out₀ + out₁) : incoming = 0 := by omega

/-- Balance the selected outgoing rows of a subcubic orientation. -/
theorem degree_four_encoding {i o : Nat} (h : i + o ≤ 3) :
    i + 2 * (o / 2) ≤ 4 ∧ i + 2 * ((o+1) / 2) ≤ 4 := by omega

/-- DMC contraction merges adjacent-to-either states by OR. A private
neighbor is one loss. These are the three contributions for a row-first
duplication order: one at the first split and two at the second. -/
def privateLoss (a b : Bool) : Nat := if a == b then 0 else 1

def dmcRows (a b c d : Bool) : Nat :=
  privateLoss (a || b) (c || d) + privateLoss a b + privateLoss c d

def bit (b : Mask) (i j : Bool) : Bool := (b &&& cellMask i j) != 0

def dmcCost (first : Bool) (b : Mask) : Nat :=
  let a := bit b false false
  let x := bit b false true
  let y := bit b true false
  let z := bit b true true
  if first then dmcRows a x y z else dmcRows a y x z

theorem dmc_local : ∀ (first : Bool) (b : Mask),
    dmcCost first b = min (dmcCost true b) (dmcCost false b) + penalty first b := by decide

/-- Projecting a chronology to the ordering of the two duplicated genes
charges exactly one loss per stripe, plus one for a reversed preference. -/
theorem dmc_stripe : ∀ d : Bool, dmcCost d 3 = 1 + penalty d 3 := by decide

/-- Additional private-neighbor losses at a fixed gene split when the
opposite live clade is refined into its two children. -/
def excess (a b c d : Bool) : Nat :=
  privateLoss a c + privateLoss b d - privateLoss (a || b) (c || d)

theorem excess_spec : ∀ a b c d : Bool,
    privateLoss a c + privateLoss b d =
    privateLoss (a || b) (c || d) + excess a b c d := by decide

inductive Cut where
  | stop (first second : Bool)
  | split (left right : Cut)

def Cut.occupancy : Cut → Bool × Bool
  | .stop a b => (a,b)
  | .split l r => (l.occupancy.1 || r.occupancy.1, l.occupancy.2 || r.occupancy.2)

def Cut.loss : Cut → Nat
  | .stop a b => privateLoss a b
  | .split l r => l.loss + r.loss

def Cut.corrections : Cut → Nat
  | .stop _ _ => 0
  | .split l r => l.corrections + r.corrections +
    excess l.occupancy.1 r.occupancy.1 l.occupancy.2 r.occupancy.2

theorem frontier_telescope (t : Cut) :
    t.loss = privateLoss t.occupancy.1 t.occupancy.2 + t.corrections := by
  induction t with
  | stop a b => simp [Cut.loss, Cut.occupancy, Cut.corrections]
  | split l r hl hr =>
    have h := excess_spec l.occupancy.1 r.occupancy.1 l.occupancy.2 r.occupancy.2
    simp only [Cut.loss, Cut.occupancy, Cut.corrections]
    omega

def correction (rowFirst : Bool) (b : Mask) : Nat :=
  let a := bit b false false
  let x := bit b false true
  let y := bit b true false
  let z := bit b true true
  if rowFirst then excess a y x z else excess a x y z

def unavoidable (b : Mask) : Nat :=
  if b == 6 || b == 9 then 2
  else if b == 7 || b == 11 || b == 13 || b == 14 then 1
  else 0

theorem correction_table : ∀ (d : Bool) (b : Mask),
    correction d b = unavoidable b + penalty d b := by decide

/-- A cost with known adjacent-swap differences equals its ordering score
up to one constant on every connected component of the swap graph. -/
inductive SwapPath (adj : σ → σ → Prop) : σ → σ → Prop where
  | refl (x) : SwapPath adj x x
  | snoc {x y z} : SwapPath adj x y → adj y z → SwapPath adj x z

theorem swap_potential {adj : σ → σ → Prop} (loss violations : σ → Int)
    (change : ∀ x y, adj x y → loss x - loss y = violations x - violations y)
    {x y : σ} (p : SwapPath adj x y) : loss y = loss x - violations x + violations y := by
  induction p with
  | refl => omega
  | snoc _ h ih =>
    have eqn := change _ _ h
    omega

/-- The algebra used to remove scaffold flips. An undirected flip has
symmetric adjacency matrix uvᵀ + vuᵀ over the field of two elements. -/
def symEntry (ux vx uy vy : Bool) := (ux && vy) ^^ (vx && uy)

def contrast (xy xg gy gg : Bool) := (xy ^^ xg) ^^ (gy ^^ gg)

theorem contrast_flip : ∀ (ux vx uy vy ug vg uh vh : Bool),
    contrast (symEntry ux vx uy vy) (symEntry ux vx uh vh)
      (symEntry ug vg uy vy) (symEntry ug vg uh vh) =
    symEntry (ux ^^ ug) (vx ^^ vg) (uy ^^ uh) (vy ^^ vh) := by decide

theorem contrast_add : ∀ (a b c d e f g h : Bool),
    contrast (a ^^ e) (b ^^ f) (c ^^ g) (d ^^ h) =
    (contrast a b c d ^^ contrast e f g h) := by decide

/-- Each discarded flip pays for at most two touched guard branches. -/
theorem guard_charge {guards incident discarded : Nat}
    (padded : 2*incident ≤ guards) (touches : guards ≤ 2*discarded) :
    incident ≤ discarded := by omega

end MinimumFlips
