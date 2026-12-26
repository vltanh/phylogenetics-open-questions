import Mathlib

namespace CoopInscription

open scoped BigOperators NNReal

noncomputable section

/-- Open clockwise arc in a fixed linear numbering of circle positions.
    Equal ends mean a full turn excluding that point. -/
def onArc (left right point : ℕ) : Prop :=
  if left < right then left < point ∧ point < right else left < point ∨ point < right

instance (left right point : ℕ) : Decidable (onArc left right point) := by
  unfold onArc
  split <;> infer_instance

def consecutive (vertices : Finset ℕ) (left right : ℕ) : Prop :=
  left ∈ vertices ∧ right ∈ vertices ∧
    ∀ other ∈ vertices, ¬ onArc left right other

instance (V : Finset ℕ) (l r : ℕ) : Decidable (consecutive V l r) := by
  unfold consecutive
  infer_instance

structure SplitSystem (m : ℕ) where
  period : ℕ
  taxa : Finset ℕ
  ends : Fin m → ℕ × ℕ
  weight : Fin m → ℝ≥0

variable {m : ℕ}

def SplitSystem.endpoint (S : SplitSystem m) (i : Fin m) (second : Bool) : ℕ :=
  if second then (S.ends i).2 else (S.ends i).1

def SplitSystem.sameGap (S : SplitSystem m) (u v : ℕ) : Prop :=
  ∃ l ∈ S.taxa, ∃ r ∈ S.taxa, consecutive S.taxa l r ∧ onArc l r u ∧ onArc l r v

instance (S : SplitSystem m) (u v : ℕ) : Decidable (S.sameGap u v) := by
  unfold SplitSystem.sameGap
  infer_instance

def SplitSystem.joint (S : SplitSystem m) (i j : Fin m) : Prop :=
  ∃ a b : Bool, S.sameGap (S.endpoint i a) (S.endpoint j b)

instance (S : SplitSystem m) (i j : Fin m) : Decidable (S.joint i j) := by
  unfold SplitSystem.joint
  infer_instance

def SplitSystem.cross (S : SplitSystem m) (i j : Fin m) : Prop :=
  decide (onArc (S.ends i).1 (S.ends i).2 (S.ends j).1) ≠
    decide (onArc (S.ends i).1 (S.ends i).2 (S.ends j).2)

instance (S : SplitSystem m) (i j : Fin m) : Decidable (S.cross i j) := by
  unfold SplitSystem.cross
  infer_instance

def SplitSystem.incident (S : SplitSystem m) (i j : Fin m) : Prop :=
  S.cross i j ∨ S.joint i j

instance (S : SplitSystem m) (i j : Fin m) : Decidable (S.incident i j) := by
  unfold SplitSystem.incident
  infer_instance

def SplitSystem.geometryValid (S : SplitSystem m) : Prop :=
  2 ≤ S.taxa.card ∧
  (∀ x ∈ S.taxa, x < S.period) ∧
  (∀ i b, S.endpoint i b < S.period ∧ S.endpoint i b ∉ S.taxa) ∧
  (∀ i j a b, S.endpoint i a = S.endpoint j b → i = j ∧ a = b) ∧
  (∀ i, ¬ S.sameGap (S.ends i).1 (S.ends i).2) ∧
  (∀ i j, S.joint i j → ¬ S.cross i j)

instance (S : SplitSystem m) : Decidable S.geometryValid := by
  unfold SplitSystem.geometryValid
  infer_instance

def SplitSystem.sep (S : SplitSystem m) (i : Fin m) (x y : ℕ) : Prop :=
  decide (onArc (S.ends i).1 (S.ends i).2 x) ≠ decide (onArc (S.ends i).1 (S.ends i).2 y)

instance (S : SplitSystem m) (i : Fin m) (x y : ℕ) : Decidable (S.sep i x y) := by
  unfold SplitSystem.sep
  infer_instance

def SplitSystem.d (S : SplitSystem m) (x y : ℕ) : ℝ≥0 :=
  ∑ i, if S.sep i x y then S.weight i else 0

def SplitSystem.clockwise (S : SplitSystem m) (x y : ℕ) : ℝ≥0 :=
  if x = y then 0 else
    ∑ i, ((if onArc x y (S.ends i).1 then S.weight i else 0) +
      (if onArc x y (S.ends i).2 then S.weight i else 0))

def SplitSystem.partitionPoints (S : SplitSystem m) (Z : Finset ℕ) : Prop :=
  Z.Nonempty ∧ ∀ v ∈ Z, v < S.period ∧ ∀ i d, v ≠ S.endpoint i d

instance (S : SplitSystem m) (Z : Finset ℕ) : Decidable (S.partitionPoints Z) := by
  unfold SplitSystem.partitionPoints
  infer_instance

def SplitSystem.cliqueArcs (S : SplitSystem m) (Z : Finset ℕ) : Prop :=
  ∀ l ∈ Z, ∀ r ∈ Z, consecutive Z l r → ∀ i j : Fin m, i ≠ j →
    ∀ a b : Bool, onArc l r (S.endpoint i a) → onArc l r (S.endpoint j b) → S.incident i j

instance (S : SplitSystem m) (Z : Finset ℕ) : Decidable (S.cliqueArcs Z) := by
  unfold SplitSystem.cliqueArcs
  infer_instance

abbrev WeightedEdges := ℕ → ℕ → ℝ≥0 → Prop

def WeightedEdges.union (E F : WeightedEdges) : WeightedEdges :=
  fun u v w => E u v w ∨ F u v w

inductive WalkWeight (E : WeightedEdges) : ℕ → ℕ → ℝ≥0 → Prop
  | nil (x : ℕ) : WalkWeight E x x 0
  | cons {x y z : ℕ} {w w' : ℝ≥0} :
      E x y w → WalkWeight E y z w' → WalkWeight E x z (w + w')

def IsDistance (E : WeightedEdges) (x y : ℕ) (w : ℝ≥0) : Prop :=
  IsLeast {c | WalkWeight E x y c} w

def SplitSystem.boundary (S : SplitSystem m) (Z : Finset ℕ) : WeightedEdges :=
  fun x y w => x ≠ y ∧
    ((consecutive (S.taxa ∪ Z) x y ∧ w = S.clockwise x y) ∨
      (consecutive (S.taxa ∪ Z) y x ∧ w = S.clockwise y x))

def SplitSystem.realizesOn (S : SplitSystem m) (Z : Finset ℕ) (H : WeightedEdges) :
    Prop :=
  ∀ x ∈ Z, ∀ y ∈ Z, IsDistance H x y (S.d x y)

def witness (weights : Fin 4 → ℝ≥0) : SplitSystem 4 where
  period := 16
  taxa := {0, 4, 6, 8, 12, 14}
  ends := ![(3, 7), (1, 9), (5, 13), (11, 15)]
  weight := weights

def witnessPartition : Finset ℕ := {2, 10}

def witnessInterior (weights : Fin 4 → ℝ≥0) : WeightedEdges :=
  fun x y w => ((x = 2 ∧ y = 10) ∨ (x = 10 ∧ y = 2)) ∧
    w = weights 1 + weights 2

def endpointLabels : Fin 8 → Fin 4 := ![1, 0, 2, 0, 1, 3, 2, 3]

def labelAt (n : ℕ) : Fin 4 := endpointLabels ⟨n % 8, Nat.mod_lt _ (by decide)⟩

def greedyCuts (weights : Fin 4 → ℝ≥0) : List ℕ :=
  ((List.range 8).foldl (fun (state : List ℕ × List (Fin 4)) k =>
    let j := k + 1
    let next := labelAt j
    if state.2.any (fun i => decide (¬ (witness weights).incident i next)) then
      (state.1 ++ [(j - 1) % 8], [next])
    else
      (state.1, next :: state.2)) ([0], [])).1

theorem witness_branch (weights : Fin 4 → ℝ≥0) :
    (witness weights).geometryValid ∧
    (∀ i j, i ≠ j → (witness weights).cross i j ∨
      ∃ k, (witness weights).cross i k ∧ (witness weights).cross k j) ∧
    ¬ (witness weights).incident 0 3 := by
  refine ⟨?_, ?_, ?_⟩
  · change (witness (fun _ => 0)).geometryValid
    decide +kernel
  · change ∀ i j : Fin 4, i ≠ j → (witness (fun _ => 0)).cross i j ∨
      ∃ k, (witness (fun _ => 0)).cross i k ∧ (witness (fun _ => 0)).cross k j
    decide +kernel
  · change ¬ (witness (fun _ => 0)).incident 0 3
    decide +kernel

theorem witness_admissible (weights : Fin 4 → ℝ≥0) :
    let S := witness weights
    S.partitionPoints witnessPartition ∧ S.cliqueArcs witnessPartition ∧
    (∀ Z, S.partitionPoints Z → S.cliqueArcs Z → witnessPartition.card ≤ Z.card) ∧
    greedyCuts weights = [0, 4] := by
  have hPoints : (witness weights).partitionPoints witnessPartition := by
    change (witness (fun _ => 0)).partitionPoints witnessPartition
    decide +kernel
  have hClique : (witness weights).cliqueArcs witnessPartition := by
    change (witness (fun _ => 0)).cliqueArcs witnessPartition
    decide +kernel
  have hGreedy : greedyCuts weights = [0, 4] := by
    change greedyCuts (fun _ => 0) = [0, 4]
    decide +kernel
  refine ⟨hPoints, hClique, ?_, hGreedy⟩
  intro Z hZ hClique
  have hSize : witnessPartition.card = 2 := by decide
  rw [hSize]
  by_contra! hSmall
  have hPositive := Finset.card_pos.mpr hZ.1
  have hOne : Z.card = 1 := by omega
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hOne
  have hx : x ∈ ({x} : Finset ℕ) := Finset.mem_singleton_self x
  have hConsecutive : consecutive ({x} : Finset ℕ) x x := by simp [consecutive, onArc]
  have covered (i : Fin 4) (b : Bool) : onArc x x ((witness weights).endpoint i b) := by
    have hh := (hZ.2 x hx).2 i b
    simp only [onArc, lt_irrefl, ite_false]
    omega
  exact (witness_branch weights).2.2
    (hClique x hx x hx hConsecutive 0 3 (by decide) false false (covered 0 false) (covered 3 false))

private theorem walk_potential {E : WeightedEdges} (P : ℕ → ℝ≥0)
    (hP : ∀ u v w, E u v w → P v ≤ P u + w)
    {u v w} (h : WalkWeight E u v w) : P v ≤ P u + w := by
  induction h with
  | nil => simp
  | @cons x y z a b edge _ ih =>
    calc
      P z ≤ P y + b := ih
      _ ≤ (P x + a) + b := add_le_add_left (hP x y a edge) b
      _ = P x + (a + b) := add_assoc _ _ _

theorem deletion_does_not_decrease {E F : WeightedEdges}
    (hSub : ∀ x y w, F x y w → E x y w) {x y : ℕ} {w c : ℝ≥0} :
    IsDistance E x y w → WalkWeight F x y c → w ≤ c := by
  intro hDist h
  apply hDist.2
  clear hDist
  induction h with
  | nil => exact .nil _
  | cons he _ ih => exact .cons (hSub _ _ _ he) ih

private theorem walk_append {E : WeightedEdges} {x y z : ℕ} {a b : ℝ≥0}
    (h₁ : WalkWeight E x y a) (h₂ : WalkWeight E y z b) : WalkWeight E x z (a + b) := by
  induction h₁ with
  | nil => simpa using h₂
  | cons he _ ih => simpa only [add_assoc] using WalkWeight.cons he (ih h₂)

/-- Replacing each removed edge by an equally short or shorter walk preserves a distance. -/
theorem replaceable_edges_preserve (E F : WeightedEdges)
    (hSub : ∀ x y w, F x y w → E x y w)
    (hReplace : ∀ x y w, E x y w → ∃ c ≤ w, WalkWeight F x y c)
    (x y : ℕ) (w : ℝ≥0) (hDist : IsDistance E x y w) : IsDistance F x y w := by
  have translate {u v c} (h : WalkWeight E u v c) : ∃ c' ≤ c, WalkWeight F u v c' := by
    induction h with
    | nil => exact ⟨0, le_refl _, .nil _⟩
    | cons he _ ih =>
      obtain ⟨a, ha, hLeft⟩ := hReplace _ _ _ he
      obtain ⟨b, hb, hRight⟩ := ih
      exact ⟨a + b, add_le_add ha hb, walk_append hLeft hRight⟩
  obtain ⟨c, hc, hWalk⟩ := translate hDist.1
  have hEq := le_antisymm hc (deletion_does_not_decrease hSub hDist hWalk)
  exact ⟨hEq ▸ hWalk, fun _ h => deletion_does_not_decrease hSub hDist h⟩

def obstructionCycle (a b c d : ℝ≥0) : List (ℕ × ℕ × ℝ≥0) :=
  [(0, 2, b), (2, 4, a), (4, 6, c), (6, 8, a), (8, 10, b), (10, 12, d),
   (12, 14, c), (14, 0, d)]

def undirected (edges : List (ℕ × ℕ × ℝ≥0)) : WeightedEdges :=
  fun x y w => (x, y, w) ∈ edges ∨ (y, x, w) ∈ edges

def obstructionGraph (a b c d : ℝ≥0) : WeightedEdges :=
  undirected (obstructionCycle a b c d ++ [(2, 10, b + c)])

def obstructionPotential (b c t : ℝ≥0) : ℕ → ℝ≥0
  | 2 => b
  | 4 => b + t
  | 6 => b + c + t
  | 8 => b + c + 2 * t
  | 10 => c + 2 * t
  | 12 => c + t
  | 14 => t
  | _ => 0

private theorem potential_feasible (a b c d t : ℝ≥0)
    (ha : t ≤ a) (hb : t ≤ b) (hd : t ≤ d) :
    ∀ u v w, obstructionGraph a b c d u v w →
      obstructionPotential b c t v ≤ obstructionPotential b c t u + w := by
  have haR : (t : ℝ) ≤ a := ha
  have hbR : (t : ℝ) ≤ b := hb
  have hdR : (t : ℝ) ≤ d := hd
  have nonnegA := NNReal.coe_nonneg a
  have nonnegB := NNReal.coe_nonneg b
  have nonnegC := NNReal.coe_nonneg c
  have nonnegD := NNReal.coe_nonneg d
  have nonnegT := NNReal.coe_nonneg t
  intro u v w edge
  simp only [obstructionGraph, obstructionCycle, undirected, List.cons_append, List.nil_append,
    List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at edge
  rcases edge with
    ((⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩) |
     (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩))
  all_goals norm_num [obstructionPotential]
  all_goals
    rw [← NNReal.coe_le_coe]
    push_cast
    linarith only [haR, hbR, hdR, nonnegA, nonnegB, nonnegC, nonnegD, nonnegT]

private theorem clockwise_walk (a b c d : ℝ≥0) :
    WalkWeight (obstructionGraph a b c d) 0 8 (b + c + 2 * a) := by
  have h := WalkWeight.cons (E := obstructionGraph a b c d) (x := 0) (y := 2) (w := b)
    (by simp [obstructionGraph, undirected, obstructionCycle])
    (WalkWeight.cons (y := 4) (w := a) (by simp [obstructionGraph, undirected, obstructionCycle])
      (WalkWeight.cons (y := 6) (w := c) (by simp [obstructionGraph, undirected, obstructionCycle])
        (WalkWeight.cons (y := 8) (w := a) (by simp [obstructionGraph, undirected, obstructionCycle])
          (.nil 8))))
  convert h using 1
  ring

private theorem middle_walk (a b c d : ℝ≥0) :
    WalkWeight (obstructionGraph a b c d) 0 8 (b + c + 2 * b) := by
  have h := WalkWeight.cons (E := obstructionGraph a b c d) (x := 0) (y := 2) (w := b)
    (by simp [obstructionGraph, undirected, obstructionCycle])
    (WalkWeight.cons (y := 10) (w := b + c)
      (by simp [obstructionGraph, undirected, obstructionCycle])
      (WalkWeight.cons (y := 8) (w := b) (by simp [obstructionGraph, undirected, obstructionCycle])
        (.nil 8)))
  convert h using 1
  ring

private theorem counterclockwise_walk (a b c d : ℝ≥0) :
    WalkWeight (obstructionGraph a b c d) 0 8 (b + c + 2 * d) := by
  have h := WalkWeight.cons (E := obstructionGraph a b c d) (x := 0) (y := 14) (w := d)
    (by simp [obstructionGraph, undirected, obstructionCycle])
    (WalkWeight.cons (y := 12) (w := c) (by simp [obstructionGraph, undirected, obstructionCycle])
      (WalkWeight.cons (y := 10) (w := d) (by simp [obstructionGraph, undirected, obstructionCycle])
        (WalkWeight.cons (y := 8) (w := b) (by simp [obstructionGraph, undirected, obstructionCycle])
          (.nil 8))))
  convert h using 1
  ring

theorem obstruction_distance (a b c d : ℝ≥0) :
    IsDistance (obstructionGraph a b c d) 0 8 (b + c + 2 * min a (min b d)) := by
  let t := min a (min b d)
  have hLow := potential_feasible a b c d t (min_le_left _ _)
    ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_right _ _))
  constructor
  · change WalkWeight (obstructionGraph a b c d) 0 8 (b + c + 2 * t)
    obtain ht | ht := min_choice a (min b d)
    · rw [show t = a from ht]
      exact clockwise_walk a b c d
    · rw [show t = min b d from ht]
      obtain hbd | hbd := min_choice b d
      · rw [hbd]
        exact middle_walk a b c d
      · rw [hbd]
        exact counterclockwise_walk a b c d
  · intro z walk
    simpa [obstructionPotential, t] using walk_potential (obstructionPotential b c t) hLow walk

def witnessArcs : List ((ℕ × ℕ) × Fin 4) :=
  [((0, 2), 1), ((2, 4), 0), ((4, 6), 2), ((6, 8), 0), ((8, 10), 1),
   ((10, 12), 3), ((12, 14), 2), ((14, 0), 3)]

private theorem witness_consecutive_iff (weights : Fin 4 → ℝ≥0) (x y : ℕ) :
    consecutive ((witness weights).taxa ∪ witnessPartition) x y ↔
      ∃ i, ((x, y), i) ∈ witnessArcs := by
  have closed : ∀ l r : Fin 16,
      consecutive ((witness (fun _ => 0)).taxa ∪ witnessPartition) l.val r.val ↔
        ∃ i, ((l.val, r.val), i) ∈ witnessArcs := by decide +kernel
  have boundedL (v : ℕ) (h : v ∈ (witness weights).taxa ∪ witnessPartition) : v < 16 := by
    simp only [witness, witnessPartition, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at h
    omega
  have boundedR (u v : ℕ) {i} (h : ((u, v), i) ∈ witnessArcs) : u < 16 ∧ v < 16 := by
    simp only [witnessArcs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    omega
  constructor
  · intro h
    exact (closed ⟨x, boundedL x h.1⟩ ⟨y, boundedL y h.2.1⟩).mp h
  · rintro ⟨i, hi⟩
    exact (closed ⟨x, (boundedR x y hi).1⟩ ⟨y, (boundedR x y hi).2⟩).mpr ⟨i, hi⟩

private theorem witness_arc_cost (weights : Fin 4 → ℝ≥0) {x y i}
    (e : ((x, y), i) ∈ witnessArcs) :
    x ≠ y ∧ (witness weights).clockwise x y = weights i := by
  simp only [witnessArcs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at e
  rcases e with ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩ |
    ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩ |
    ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩
  all_goals norm_num [SplitSystem.clockwise, witness, onArc, Fin.sum_univ_succ]

private theorem witness_forward_iff (weights : Fin 4 → ℝ≥0) (x y : ℕ) (w : ℝ≥0) :
    (x, y, w) ∈ obstructionCycle (weights 0) (weights 1) (weights 2) (weights 3) ↔
    ∃ i, ((x, y), i) ∈ witnessArcs ∧ w = weights i := by
  change (x, y, w) ∈ witnessArcs.map (fun e => (e.1.1, e.1.2, weights e.2)) ↔ _
  simp only [List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨⟨a, b⟩, i⟩, he, rfl, rfl, rfl⟩
    exact ⟨i, he, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨((x, y), i), hi, rfl, rfl, rfl⟩

theorem witness_boundary_and_inner (weights : Fin 4 → ℝ≥0) :
    ((witness weights).boundary witnessPartition).union (witnessInterior weights) =
      obstructionGraph (weights 0) (weights 1) (weights 2) (weights 3) := by
  have forward (x y : ℕ) (w : ℝ≥0) :
      (x, y, w) ∈ obstructionCycle (weights 0) (weights 1) (weights 2) (weights 3) ↔
      consecutive ((witness weights).taxa ∪ witnessPartition) x y ∧
        w = (witness weights).clockwise x y := by
    rw [witness_forward_iff, witness_consecutive_iff]
    constructor
    · rintro ⟨i, h, rfl⟩
      exact ⟨⟨i, h⟩, (witness_arc_cost weights h).2.symm⟩
    · rintro ⟨⟨i, hi⟩, hw⟩
      exact ⟨i, hi, hw.trans (witness_arc_cost weights hi).2⟩
  funext x y w
  apply propext
  simp only [WeightedEdges.union, SplitSystem.boundary, obstructionGraph, undirected,
    List.mem_append, List.mem_singleton, Prod.mk.injEq, forward, witnessInterior]
  constructor
  · rintro (⟨_, h | h⟩ | ⟨h | h, rfl⟩)
    · exact .inl (.inl h)
    · exact .inr (.inl h)
    · exact .inl (.inr ⟨h.1, h.2, rfl⟩)
    · exact .inr (.inr ⟨h.2, h.1, rfl⟩)
  · rintro ((h | ⟨rfl, rfl, rfl⟩) | (h | ⟨rfl, rfl, rfl⟩))
    · obtain ⟨i, hi⟩ := (witness_consecutive_iff weights x y).mp h.1
      exact .inl ⟨(witness_arc_cost weights hi).1, .inl h⟩
    · exact .inr ⟨.inl ⟨rfl, rfl⟩, rfl⟩
    · obtain ⟨i, hi⟩ := (witness_consecutive_iff weights y x).mp h.1
      exact .inl ⟨(witness_arc_cost weights hi).1.symm, .inr h⟩
    · exact .inr ⟨.inr ⟨rfl, rfl⟩, rfl⟩

theorem witness_projection (weights : Fin 4 → ℝ≥0) :
    (witness weights).realizesOn witnessPartition (witnessInterior weights) ∧
    (witness weights).d 0 8 = weights 1 + weights 2 := by
  have projected :
      (witness weights).d 2 10 = weights 1 + weights 2 ∧
      (witness weights).d 10 2 = weights 1 + weights 2 ∧
      (witness weights).d 0 8 = weights 1 + weights 2 := by
    norm_num [SplitSystem.d, SplitSystem.sep, witness, onArc, Fin.sum_univ_succ]
  have inner (x y : ℕ) (hxy : witnessInterior weights x y (weights 1 + weights 2))
      (hne : x ≠ y) : IsDistance (witnessInterior weights) x y (weights 1 + weights 2) := by
    let P : ℕ → ℝ≥0 := fun v => if v = x then 0 else weights 1 + weights 2
    have hP : ∀ u v w, witnessInterior weights u v w → P v ≤ P u + w := by
      rintro u v w ⟨_, rfl⟩
      unfold P
      split <;> split <;> simp
    refine ⟨?_, ?_⟩
    · change WalkWeight (witnessInterior weights) x y (weights 1 + weights 2)
      simpa only [add_zero] using WalkWeight.cons hxy (.nil y)
    · intro z walk
      simpa [P, hne.symm] using walk_potential P hP walk
  refine ⟨?_, projected.2.2⟩
  intro x hx y hy
  simp only [witnessPartition, Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · have hZero : (witness weights).d 2 2 = 0 := by simp [SplitSystem.d, SplitSystem.sep]
    rw [hZero]
    exact ⟨.nil _, fun _ _ => zero_le⟩
  · rw [projected.1]
    exact inner 2 10 ⟨.inl ⟨rfl, rfl⟩, rfl⟩ (by decide)
  · rw [projected.2.1]
    exact inner 10 2 ⟨.inr ⟨rfl, rfl⟩, rfl⟩ (by decide)
  · have hZero : (witness weights).d 10 10 = 0 := by simp [SplitSystem.d, SplitSystem.sep]
    rw [hZero]
    exact ⟨.nil _, fun _ _ => zero_le⟩

theorem witness_distance (weights : Fin 4 → ℝ≥0) :
    let S := witness weights
    IsDistance ((S.boundary witnessPartition).union (witnessInterior weights)) 0 8
      (S.d 0 8 + 2 * min (weights 0) (min (weights 1) (weights 3))) := by
  dsimp only
  rw [witness_boundary_and_inner, (witness_projection weights).2]
  exact obstruction_distance (weights 0) (weights 1) (weights 2) (weights 3)

theorem witness_strict_gap (weights : Fin 4 → ℝ≥0) (hPos : ∀ i, 0 < weights i) :
    ∀ w, IsDistance (((witness weights).boundary witnessPartition).union (witnessInterior weights))
      0 8 w → (witness weights).d 0 8 < w := by
  intro w hw
  have hActual := witness_distance weights
  have hEq := le_antisymm (hw.2 hActual.1) (hActual.2 hw.1)
  rw [hEq]
  have hMin := lt_min (hPos 0) (lt_min (hPos 1) (hPos 3))
  exact lt_add_of_pos_right _ (mul_pos (by norm_num) hMin)

theorem witness_endpoint_order (weights : Fin 4 → ℝ≥0) :
    (∀ j : Fin 8, ∃ b : Bool, (witness weights).endpoint (endpointLabels j) b = 2 * j.val + 1) ∧
    ((greedyCuts weights).map (fun j => (2 * j + 2) % 16)).toFinset = witnessPartition := by
  change (∀ j : Fin 8, ∃ b : Bool,
    (witness (fun _ => 0)).endpoint (endpointLabels j) b = 2 * j.val + 1) ∧
    ((greedyCuts (fun _ => 0)).map (fun j => (2 * j + 2) % 16)).toFinset = witnessPartition
  decide +kernel

theorem witness_metric_positive (weights : Fin 4 → ℝ≥0) (hPos : ∀ i, 0 < weights i)
    (x y : ℕ) (hx : x ∈ (witness weights).taxa) (hy : y ∈ (witness weights).taxa)
    (hne : x ≠ y) : 0 < (witness weights).d x y := by
  have closed : ∀ u v : Fin 16,
      u.val ∈ (witness (fun _ => 0)).taxa → v.val ∈ (witness (fun _ => 0)).taxa →
      u.val ≠ v.val → ∃ i, (witness (fun _ => 0)).sep i u.val v.val := by decide +kernel
  have bound : ∀ z ∈ (witness weights).taxa, z < 16 := by
    change ∀ z ∈ (witness (fun _ => 0)).taxa, z < 16
    decide +kernel
  obtain ⟨i, hi⟩ := closed ⟨x, bound x hx⟩ ⟨y, bound y hy⟩ hx hy hne
  calc
    0 < weights i := hPos i
    _ = (if (witness weights).sep i x y then weights i else 0) := (ite_eq_left hi).symm
    _ ≤ (witness weights).d x y :=
      Finset.single_le_sum
        (f := fun j => if (witness weights).sep j x y then weights j else 0)
        (fun _ _ => zero_le) (Finset.mem_univ i)

theorem witness_gap_after_deletion (weights : Fin 4 → ℝ≥0) (hPos : ∀ i, 0 < weights i)
    (F : WeightedEdges) (hSub : ∀ x y w, F x y w →
      (((witness weights).boundary witnessPartition).union (witnessInterior weights)) x y w)
    (cost : ℝ≥0) (hWalk : WalkWeight F 0 8 cost) : (witness weights).d 0 8 < cost :=
  (witness_strict_gap weights hPos _ (witness_distance weights)).trans_le
    (deletion_does_not_decrease hSub (witness_distance weights) hWalk)

end

end CoopInscription
