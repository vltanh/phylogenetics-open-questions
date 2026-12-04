module

public import Mathlib

@[expose] public section

namespace SankoffLoopsChallenge

open scoped BigOperators

noncomputable section

abbrev Cost := WithTop ℝ
abbrev Positions (r : ℕ) := Fin r → ℕ
abbrev Column (r : ℕ) := Fin r → Option ℕ

structure Arc where
  left : ℕ
  right : ℕ
deriving DecidableEq

def inside (inner outer : Arc) : Prop :=
  outer.left < inner.left ∧ inner.left < inner.right ∧ inner.right < outer.right

def nestedIn (inner outer : Arc) : Prop := inner = outer ∨ inside inner outer

def validArc (length : ℕ) (p : Arc) : Prop :=
  1 ≤ p.left ∧ p.left < p.right ∧ p.right ≤ length

structure Model (r : ℕ) where
  length : Positions r
  symbol : Fin r → ℕ → Fin 4
  hairpin : Fin r → Arc → Cost
  unary : Fin r → Arc → Arc → Cost
  initiation : Fin r → Arc → Cost
  childCharge : Fin r → Arc → Cost
  gapCharge : Fin r → ℕ → ℕ → Cost
  columnCost : (Fin r → Option (Fin 4)) → ℝ

def columnValue {r : ℕ} (m : Model r) (col : Column r) : Cost :=
  (m.columnCost (fun t => (col t).map (m.symbol t)) : Cost)

def anchorValue {r : ℕ} (m : Model r) (p : Positions r) : Cost :=
  columnValue m (fun t => some (p t))

def validFold (length : ℕ) (f : List Arc) : Prop :=
  (∀ p ∈ f, validArc length p) ∧
  f.Pairwise (fun p q => p.left < q.left ∧ (p.right < q.left ∨ q.right < p.right))

def directChild (f : List Arc) (parent child : Arc) : Prop :=
  child ∈ f ∧ inside child parent ∧
  ¬ ∃ middle ∈ f, inside child middle ∧ inside middle parent

def children (f : List Arc) (p : Arc) : List Arc := by
  classical
  exact f.filter (fun c => decide (directChild f p c))

def marked (f : List Arc) : List Arc := by
  classical
  exact f.filter (fun p => decide
    ((¬ ∃ q ∈ f, inside p q) ∨
      ∃ q ∈ f, directChild f q p ∧ 2 ≤ (children f q).length))

def endpoints (f : List Arc) : List ℕ :=
  ((marked f).flatMap (fun p => [p.left, p.right])).mergeSort (fun a b => decide (a ≤ b))

def shape (f : List Arc) : List (ℕ × ℕ) :=
  (marked f).map (fun p =>
    (((endpoints f).filter (fun a => decide (a < p.left))).length,
      ((endpoints f).filter (fun a => decide (a < p.right))).length))

def gapEnergy {r : ℕ} (m : Model r) (t : Fin r) (previous closing : ℕ) :
    List Arc → Cost
  | [] => m.gapCharge t (previous + 1) (closing - 1)
  | c :: cs =>
    m.gapCharge t (previous + 1) (c.left - 1) + gapEnergy m t c.right closing cs

def loopEnergy {r : ℕ} (m : Model r) (t : Fin r) (f : List Arc) (p : Arc) : Cost :=
  match children f p with
  | [] => m.hairpin t p
  | [c] => m.unary t p c
  | c :: d :: more =>
    m.initiation t p + ((c :: d :: more).map (m.childCharge t)).sum +
      gapEnergy m t p.left p.right (c :: d :: more)

def foldEnergy {r : ℕ} (m : Model r) (t : Fin r) (f : List Arc) : Cost :=
  (f.map (loopEnergy m t f)).sum

def interval (a b : ℕ) : List ℕ := (List.range (b + 1 - a)).map (a + ·)

def alignedBox {r : ℕ} (a b : Positions r) (alignment : List (Column r)) : Prop :=
  (∀ t, (alignment.filterMap (fun col => col t)) = interval (a t) (b t)) ∧
  ∀ col ∈ alignment, ∃ t p, col t = some p

def admissible {r : ℕ} (m : Model r) (folds : Fin r → List Arc)
    (alignment : List (Column r)) : Prop :=
  (∀ t, validFold (m.length t) (folds t)) ∧
  (∀ t u, shape (folds t) = shape (folds u)) ∧
  alignedBox (fun _ => 1) m.length alignment ∧
  ∀ t k, k < (endpoints (folds t)).length →
    ∃ col ∈ alignment, ∀ u, col u = (endpoints (folds u))[k]?

def jointValue {r : ℕ} (m : Model r) (folds : Fin r → List Arc)
    (alignment : List (Column r)) : Cost :=
  (∑ t, foldEnergy m t (folds t)) + (alignment.map (columnValue m)).sum

def least (choices : Set Cost) (value : Cost) : Prop :=
  IsLeast (insert ⊤ choices) value

def shiftUp {r : ℕ} (v : Positions r) : Positions r := fun t => v t + 1
def shiftDown {r : ℕ} (v : Positions r) : Positions r := fun t => v t - 1

def validBox {r : ℕ} (m : Model r) (a b : Positions r) : Prop :=
  ∀ t, 1 ≤ a t ∧ a t ≤ b t + 1 ∧ b t ≤ m.length t

def arcBox {r : ℕ} (m : Model r) (a b : Positions r) : Prop :=
  ∀ t, validArc (m.length t) ⟨a t, b t⟩

structure Tables (r : ℕ) where
  D : Positions r → Positions r → Cost
  chain : Fin r → Arc → Arc → Cost
  hairpin : Fin r → Arc → Cost
  wrapper : Fin r → Arc → ℕ → ℕ → Cost
  G1 : Positions r → Positions r → Cost
  G2 : Positions r → Positions r → Cost
  F : Positions r → Positions r → Cost
  exterior : Positions r → Cost

def editChoices {r : ℕ} (m : Model r) (v : Tables r) (a b : Positions r) : Set Cost :=
  { z | ((∀ t, b t < a t) ∧ z = 0) ∨
    ∃ move : Fin r → Bool, (∃ t, move t = true) ∧
      (∀ t, move t = true → a t ≤ b t) ∧
      z = columnValue m (fun t => if move t then some (a t) else none) +
        v.D (fun t => if move t then a t + 1 else a t) b }

def chainChoices {r : ℕ} (m : Model r) (v : Tables r)
    (t : Fin r) (P U : Arc) : Set Cost :=
  {z | (U = P ∧ z = 0) ∨
    ∃ C, inside C P ∧ nestedIn U C ∧ z = m.unary t P C + v.chain t C U}

def terminalChoices {r : ℕ} (m : Model r) (v : Tables r)
    (t : Fin r) (P : Arc) : Set Cost :=
  {z | ∃ U, nestedIn U P ∧ z = v.chain t P U + m.hairpin t U}

def wrapperChoices {r : ℕ} (m : Model r) (v : Tables r)
    (t : Fin r) (P : Arc) (i j : ℕ) : Set Cost :=
  {z | ∃ U, nestedIn U P ∧ U.left < i ∧ j < U.right ∧
    z = v.chain t P U + m.initiation t U +
      m.gapCharge t (U.left + 1) (i - 1) + m.gapCharge t (j + 1) (U.right - 1)}

def childWeight {r : ℕ} (m : Model r) (v : Tables r) (a b : Positions r) : Cost :=
  v.F a b + ∑ t, m.childCharge t ⟨a t, b t⟩

def groupChoices {r : ℕ} (m : Model r) (v : Tables r) (i j : Positions r) : Set Cost :=
  {z | ∃ (previous following : Positions r),
    (∀ t, i t < previous t ∧ previous t < following t ∧ following t < j t) ∧
    z = v.G1 i previous + v.D (shiftUp previous) (shiftDown following) +
      (∑ t, m.gapCharge t (previous t + 1) (following t - 1)) +
      childWeight m v following j }

def foldChoices {r : ℕ} (m : Model r) (v : Tables r) (a b : Positions r) : Set Cost :=
  insert
    (anchorValue m a + anchorValue m b +
      (∑ t, v.hairpin t ⟨a t, b t⟩) + v.D (shiftUp a) (shiftDown b))
    {z | ∃ (i j : Positions r), (∀ t, a t < i t ∧ i t < j t ∧ j t < b t) ∧
      z = anchorValue m a + anchorValue m b + v.G2 i j +
        v.D (shiftUp a) (shiftDown i) + v.D (shiftUp j) (shiftDown b) +
        (∑ t, v.wrapper t ⟨a t, b t⟩ (i t) (j t))}

def exteriorChoices {r : ℕ} (m : Model r) (v : Tables r) (e : Positions r) : Set Cost :=
  insert (v.D (shiftUp e) m.length)
    {z | ∃ (a b : Positions r), (∀ t, e t < a t ∧ a t < b t ∧ b t ≤ m.length t) ∧
      z = v.D (shiftUp e) (shiftDown a) + v.F a b + v.exterior b}

def recurrences {r : ℕ} (m : Model r) (v : Tables r) : Prop :=
  (∀ a b, validBox m a b → least (editChoices m v a b) (v.D a b)) ∧
  (∀ t P U, validArc (m.length t) P → nestedIn U P →
    least (chainChoices m v t P U) (v.chain t P U)) ∧
  (∀ t P, validArc (m.length t) P →
    least (terminalChoices m v t P) (v.hairpin t P)) ∧
  (∀ t P i j, validArc (m.length t) P → P.left < i → i ≤ j → j < P.right →
    least (wrapperChoices m v t P i j) (v.wrapper t P i j)) ∧
  (∀ i j, arcBox m i j → least (groupChoices m v i j) (v.G2 i j)) ∧
  (∀ i j, arcBox m i j → least {childWeight m v i j, v.G2 i j} (v.G1 i j)) ∧
  (∀ a b, arcBox m a b → least (foldChoices m v a b) (v.F a b)) ∧
  ∀ e, (∀ t, e t ≤ m.length t) →
    least (exteriorChoices m v e) (v.exterior e)

private def advance {r : ℕ} (a : Positions r) (move : Fin r → Bool) : Positions r :=
  fun t => if move t then a t + 1 else a t

private def moveColumn {r : ℕ} (a : Positions r) (move : Fin r → Bool) : Column r :=
  fun t => if move t then some (a t) else none

def width {r : ℕ} (a b : Positions r) : ℕ :=
  ∑ t, (b t + 1 - a t)

private theorem interval_empty {a b : ℕ} : interval a b = [] ↔ b < a := by
  rw [← List.length_eq_zero_iff, interval, List.length_map, List.length_range]
  omega

private theorem interval_cons {a b : ℕ} (hab : a ≤ b) :
    interval a b = a :: interval (a + 1) b := by
  have h : b + 1 - a = (b + 1 - (a + 1)) + 1 := by omega
  unfold interval
  rw [h, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]
  congr 1
  apply List.map_congr_left
  intro n _
  simp [Nat.succ_eq_add_one, Nat.add_right_comm, Nat.add_assoc]

private theorem mem_interval_bounds {i a b : ℕ} (h : i ∈ interval a b) :
    a ≤ i ∧ i ≤ b := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
  have hr := List.mem_range.mp hj
  omega

private theorem interval_split {a p b : ℕ} (ha : 1 ≤ a) (hap : a ≤ p) (hpb : p ≤ b) :
    interval a b = interval a (p - 1) ++ p :: interval (p + 1) b := by
  induction hw : p - a using Nat.strong_induction_on generalizing a with
  | ind w ih =>
    by_cases he : a = p
    · subst a
      rw [interval_cons hpb, interval_empty.mpr (by omega : p - 1 < p)]
      rfl
    · have hlt : a < p := hap.lt_of_ne he
      have hpre : a ≤ p - 1 := by omega
      have hw' : p - (a + 1) < w := by omega
      have hs := ih (p - (a + 1)) hw' (a := a + 1) (by omega) (by omega) rfl
      rw [interval_cons (hap.trans hpb), interval_cons hpre, List.cons_append, hs]

/-- A required full column separates consecutive row substrings in both directions. -/
theorem alignment_anchor_split {r : ℕ} (row : Fin r) (a p b : Positions r)
    (h : ∀ t, 1 ≤ a t ∧ a t ≤ p t ∧ p t ≤ b t) (pre post : List (Column r)) :
    alignedBox a b (pre ++ (fun t => some (p t)) :: post) ↔
      alignedBox a (shiftDown p) pre ∧ alignedBox (shiftUp p) b post := by
  constructor
  · intro hf
    have hsplit (t : Fin r) :
        pre.filterMap (fun col => col t) = interval (a t) (p t - 1) ∧
          post.filterMap (fun col => col t) = interval (p t + 1) (b t) := by
      have hrow : pre.filterMap (fun col => col t) ++ p t ::
          post.filterMap (fun col => col t) = interval (a t) (b t) := by
        simpa only [List.filterMap_append, List.filterMap_cons] using hf.1 t
      obtain ⟨ha, hp, hb⟩ := h t
      rw [interval_split ha hp hb] at hrow
      have hnotL : p t ∉ interval (a t) (p t - 1) := by
        intro hmem
        have hi := (mem_interval_bounds hmem).2
        omega
      have hnotR : p t ∉ interval (p t + 1) (b t) := by
        intro hmem
        have hi := (mem_interval_bounds hmem).1
        omega
      obtain ⟨hl, _, hr⟩ := (List.append_cons_inj_of_notMem hnotL hnotR).mp hrow.symm
      exact ⟨hl.symm, hr.symm⟩
    exact ⟨⟨fun t => (hsplit t).1, fun col hc => hf.2 col (List.mem_append_left _ hc)⟩,
      ⟨fun t => (hsplit t).2, fun col hc => hf.2 col
        (List.mem_append_right _ (List.mem_cons_of_mem _ hc))⟩⟩
  · rintro ⟨hp, hs⟩
    constructor
    · intro t
      obtain ⟨ha, hb, hc⟩ := h t
      have hl : pre.filterMap (fun col => col t) = interval (a t) (p t - 1) := hp.1 t
      have hr : post.filterMap (fun col => col t) = interval (p t + 1) (b t) := hs.1 t
      simp only [List.filterMap_append, List.filterMap_cons, hl, hr, interval_split ha hb hc]
    · intro col hcol
      rcases List.mem_append.mp hcol with hpre | hrest
      · exact hp.2 col hpre
      · rcases List.mem_cons.mp hrest with rfl | hpost
        · exact ⟨row, p row, rfl⟩
        · exact hs.2 col hpost

def fullColumn {r : ℕ} (a : Positions r) : Column r := fun t => some (a t)

theorem aligned_position_in_box {r : ℕ} {a b : Positions r} {alignment : List (Column r)}
    (h : alignedBox a b alignment) {col : Column r} (hc : col ∈ alignment)
    {t : Fin r} {k : ℕ} (hk : col t = some k) : a t ≤ k ∧ k ≤ b t := by
  apply mem_interval_bounds
  rw [← h.1 t]
  exact List.mem_filterMap.mpr ⟨col, hc, hk⟩

/-- Two full anchor columns, whose positions increase in every row, split an alignment in order. -/
theorem alignment_two_anchor_split {r : ℕ} (row : Fin r) {a p q b : Positions r}
    (h : ∀ t, 1 ≤ a t ∧ a t ≤ p t ∧ p t < q t ∧ q t ≤ b t)
    {alignment : List (Column r)} (ha : alignedBox a b alignment)
    (hp : fullColumn p ∈ alignment) (hq : fullColumn q ∈ alignment) :
    ∃ pre middle post, alignment = pre ++ fullColumn p :: (middle ++ fullColumn q :: post) ∧
      alignedBox a (shiftDown p) pre ∧ alignedBox (shiftUp p) (shiftDown q) middle ∧
      alignedBox (shiftUp q) b post := by
  obtain ⟨pre, rest, rfl⟩ := List.mem_iff_append.mp hp
  have hb₁ (t : Fin r) : 1 ≤ a t ∧ a t ≤ p t ∧ p t ≤ b t :=
    ⟨(h t).1, (h t).2.1, (h t).2.2.1.le.trans (h t).2.2.2⟩
  obtain ⟨hpre, hrest⟩ := (alignment_anchor_split row a p b hb₁ pre rest).1 ha
  have hqr : fullColumn q ∈ rest := by
    rcases List.mem_append.mp hq with hqpre | hqpost
    · have hl := (aligned_position_in_box hpre hqpre (t := row) rfl).2
      have hlt := (h row).2.2.1
      dsimp [shiftDown] at hl
      omega
    · rcases List.mem_cons.mp hqpost with he | hmem
      · have he' : q row = p row := Option.some.inj (congrFun he row)
        exact ((h row).2.2.1.ne he'.symm).elim
      · exact hmem
  obtain ⟨middle, post, rfl⟩ := List.mem_iff_append.mp hqr
  have hb₂ (t : Fin r) : 1 ≤ shiftUp p t ∧ shiftUp p t ≤ q t ∧ q t ≤ b t :=
    ⟨by simp [shiftUp], (h t).2.2.1, (h t).2.2.2⟩
  obtain ⟨hmiddle, hpost⟩ :=
    (alignment_anchor_split row (shiftUp p) q b hb₂ middle post).1 hrest
  exact ⟨pre, middle, post, rfl, hpre, hmiddle, hpost⟩

theorem alignment_anchor_block {r : ℕ} (row : Fin r) {a b : Positions r}
    (h : ∀ t, 1 ≤ a t ∧ a t < b t) (middle : List (Column r)) :
    alignedBox a b (fullColumn a :: (middle ++ [fullColumn b])) ↔
      alignedBox (shiftUp a) (shiftDown b) middle := by
  have begin : ∀ t, 1 ≤ a t ∧ a t ≤ a t ∧ a t ≤ b t :=
    fun t => ⟨(h t).1, le_rfl, (h t).2.le⟩
  have endBounds : ∀ t, 1 ≤ shiftUp a t ∧ shiftUp a t ≤ b t ∧ b t ≤ b t :=
    fun t => ⟨by simp [shiftUp], (h t).2, le_rfl⟩
  have pre : alignedBox a (shiftDown a) [] := by
    refine ⟨?_, by simp⟩
    intro t
    have ht := (h t).1
    exact (interval_empty.mpr (by simp only [shiftDown]; omega)).symm
  have post : alignedBox (shiftUp b) b [] := by
    refine ⟨?_, by simp⟩
    intro t
    exact (interval_empty.mpr (by simp [shiftUp])).symm
  have h₁ := alignment_anchor_split row a a b begin [] (middle ++ [fullColumn b])
  have h₂ := alignment_anchor_split row (shiftUp a) b b endBounds middle []
  constructor
  · intro hh
    exact (h₂.mp (h₁.mp hh).2).1
  · intro hh
    exact h₁.mpr ⟨pre, h₂.mpr ⟨hh, post⟩⟩

private theorem interval_concat {a b c : ℕ} (ha : a ≤ b + 1) (hc : b ≤ c) :
    interval a b ++ interval (b + 1) c = interval a c := by
  induction hw : b + 1 - a using Nat.strong_induction_on generalizing a with
  | ind n ih =>
    by_cases h : a ≤ b
    · have hnext : b + 1 - (a + 1) < n := by omega
      rw [interval_cons h, interval_cons (h.trans hc), List.cons_append,
        ih _ hnext (a := a + 1) (by omega) rfl]
    · have he : a = b + 1 := by omega
      rw [interval_empty.mpr (Nat.lt_of_not_ge h), List.nil_append, he]

/-- Alignment concatenation over consecutive boxes preserves the projections. -/
theorem aligned_concat {r : ℕ} {a b c : Positions r} {f g : List (Column r)}
    (ha : ∀ t, a t ≤ b t + 1) (hc : ∀ t, b t ≤ c t)
    (hf : alignedBox a b f) (hg : alignedBox (shiftUp b) c g) : alignedBox a c (f ++ g) := by
  constructor
  · intro t
    rw [List.filterMap_append, hf.1 t, hg.1 t]
    exact interval_concat (ha t) (hc t)
  · intro col h
    rcases List.mem_append.mp h with hl | hr
    · exact hf.2 col hl
    · exact hg.2 col hr

private theorem valid_advance {r : ℕ} {m : Model r} {a b : Positions r}
    (hv : validBox m a b) {move : Fin r → Bool} (hm : ∀ t, move t = true → a t ≤ b t) :
    validBox m (advance a move) b := by
  intro t
  obtain ⟨ha, hab, hb⟩ := hv t
  cases he : move t
  · simpa [advance, he] using hv t
  · have htt := hm t he
    simp only [advance, he, ite_true]
    omega

private theorem width_advance {r : ℕ} {a b : Positions r} {move : Fin r → Bool}
    (hm : ∀ t, move t = true → a t ≤ b t) (hmove : ∃ t, move t = true) :
    width (advance a move) b < width a b := by
  unfold width
  apply Finset.sum_lt_sum
  · intro t _
    by_cases h : move t = true
    · simp only [advance, h, ite_true]
      omega
    · simp [advance, h]
  · obtain ⟨t, ht⟩ := hmove
    refine ⟨t, Finset.mem_univ _, ?_⟩
    have htt := hm t ht
    simp only [advance, ht, ite_true]
    omega

private theorem alignment_nil {r : ℕ} {a b : Positions r} :
    alignedBox a b [] ↔ ∀ t, b t < a t := by
  simp only [alignedBox, List.filterMap_nil, List.not_mem_nil, false_implies, implies_true, and_true]
  exact forall_congr' (fun _ => eq_comm.trans interval_empty)

private theorem alignment_cons {r : ℕ} {a b : Positions r} {col : Column r}
    {rest : List (Column r)} :
    alignedBox a b (col :: rest) ↔
      ∃ move : Fin r → Bool, (∃ t, move t = true) ∧
        (∀ t, move t = true → a t ≤ b t) ∧ col = moveColumn a move ∧
        alignedBox (advance a move) b rest := by
  constructor
  · intro h
    let move := fun t => (col t).isSome
    have hp {t : Fin r} {p : ℕ} (hcol : col t = some p) :
        a t ≤ b t ∧ p = a t ∧
          rest.filterMap (fun c => c t) = interval (a t + 1) (b t) := by
      have hrow : p :: rest.filterMap (fun c => c t) = interval (a t) (b t) := by
        simpa [hcol] using h.1 t
      have hab : a t ≤ b t := by
        by_contra! hlt
        rw [interval_empty.2 hlt] at hrow
        contradiction
      rw [interval_cons hab] at hrow
      exact ⟨hab, (List.cons.inj hrow).1, (List.cons.inj hrow).2⟩
    refine ⟨move, ?_, ?_, ?_, ?_⟩
    · obtain ⟨t, p, ht⟩ := h.2 col (by simp)
      exact ⟨t, by simp [move, ht]⟩
    · intro t ht
      cases hh : col t with
      | none => simp [move, hh] at ht
      | some p => exact (hp hh).1
    · funext t
      cases hh : col t with
      | none => simp [moveColumn, move, hh]
      | some p => simp [moveColumn, move, hh, (hp hh).2.1]
    · refine ⟨?_, ?_⟩
      · intro t
        cases hh : col t with
        | none => simpa [advance, move, hh] using h.1 t
        | some p => simpa [advance, move, hh] using (hp hh).2.2
      · intro c hc
        exact h.2 c (List.mem_cons_of_mem _ hc)
  · rintro ⟨move, hmove, hvalid, rfl, hrest⟩
    refine ⟨?_, ?_⟩
    · intro t
      by_cases ht : move t = true
      · simpa [moveColumn, ht, interval_cons (hvalid t ht), advance] using hrest.1 t
      · simpa [moveColumn, ht, advance] using hrest.1 t
    · intro c hc
      rcases List.mem_cons.mp hc with e | hm
      · subst c
        obtain ⟨t, ht⟩ := hmove
        exact ⟨t, a t, by simp [moveColumn, ht]⟩
      · exact hrest.2 _ hm

/-- The column recurrence gives the least feasible score of each valid edit box. -/
theorem edit_table_correct {r : ℕ} (m : Model r) (v : Tables r)
    (hv : ∀ a b, validBox m a b → least (editChoices m v a b) (v.D a b))
    (a b : Positions r) (hab : validBox m a b) :
    least {z | ∃ alignment, alignedBox a b alignment ∧
      z = (alignment.map (columnValue m)).sum} (v.D a b) := by
  induction hw : width a b using Nat.strong_induction_on generalizing a with
  | ind w ih =>
    have hrec := hv a b hab
    have next {move : Fin r → Bool} (hm : ∀ t, move t = true → a t ≤ b t)
        (hmove : ∃ t, move t = true) :=
      ih (width (advance a move) b) (hw ▸ width_advance hm hmove)
        (advance a move) (valid_advance hab hm) rfl
    constructor
    · rcases Set.mem_insert_iff.mp hrec.1 with htop | hstep
      · exact Set.mem_insert_iff.mpr (.inl htop)
      · rcases hstep with ⟨hempty, hz⟩ | ⟨move, hmove, hm, hz⟩
        · exact Set.mem_insert_iff.mpr (.inr ⟨[], alignment_nil.mpr hempty, hz⟩)
        · change v.D a b = columnValue m (moveColumn a move) + v.D (advance a move) b at hz
          rcases Set.mem_insert_iff.mp (next hm hmove).1 with htop | ⟨rest, hr, hrest⟩
          · exact Set.mem_insert_iff.mpr (.inl (by simp [hz, htop]))
          · refine Set.mem_insert_iff.mpr (.inr ⟨moveColumn a move :: rest, ?_, ?_⟩)
            · exact alignment_cons.mpr ⟨move, hmove, hm, rfl, hr⟩
            · simpa [hrest] using hz
    · intro z hz
      rcases Set.mem_insert_iff.mp hz with rfl | ⟨alignment, ha, rfl⟩
      · exact le_top
      · cases alignment with
        | nil => exact hrec.2 (Set.mem_insert_of_mem _ (.inl ⟨alignment_nil.mp ha, rfl⟩))
        | cons col rest =>
          obtain ⟨move, hmove, hm, rfl, hr⟩ := alignment_cons.mp ha
          have hstep : columnValue m (moveColumn a move) + v.D (advance a move) b ∈
              editChoices m v a b := .inr ⟨move, hmove, hm, rfl⟩
          have htail := (next hm hmove).2 (Set.mem_insert_of_mem _
            ⟨rest, hr, rfl⟩)
          apply (hrec.2 (Set.mem_insert_of_mem _ hstep)).trans
          simpa only [List.map_cons, List.sum_cons, add_comm] using
            (add_le_add_left htail (columnValue m (moveColumn a move)))

/-- Real column scores give a finite optimum on every valid edit box. -/
theorem edit_table_finite {r : ℕ} (m : Model r) (v : Tables r)
    (hv : ∀ a b, validBox m a b → least (editChoices m v a b) (v.D a b))
    (a b : Positions r) (hab : validBox m a b) :
    v.D a b ≠ ⊤ := by
  classical
  induction hw : width a b using Nat.strong_induction_on generalizing a with
  | ind w ih =>
    have hrec := hv a b hab
    by_cases hempty : ∀ t, b t < a t
    · have hzero : (0 : Cost) ∈ editChoices m v a b := .inl ⟨hempty, rfl⟩
      exact ne_of_lt ((hrec.2 (Set.mem_insert_of_mem _ hzero)).trans_lt (by simp))
    · simp only [not_forall, not_lt] at hempty
      obtain ⟨row, hrow⟩ := hempty
      let move (t : Fin r) := decide (t = row)
      have hmove : ∃ t, move t = true := ⟨row, by simp [move]⟩
      have hdone (t : Fin r) (hm : move t = true) : a t ≤ b t := by
        have he : t = row := by simpa [move] using hm
        simpa [he] using hrow
      have hw' := hw ▸ width_advance hdone hmove
      have hnext := ih _ hw' _ (valid_advance hab hdone) rfl
      have hcost : columnValue m (moveColumn a move) ≠ ⊤ := by simp [columnValue]
      have hn := WithTop.add_ne_top.2 ⟨hcost, hnext⟩
      have hc : columnValue m (moveColumn a move) + v.D (advance a move) b ∈
          editChoices m v a b := .inr ⟨move, hmove, hdone, rfl⟩
      exact ne_of_lt ((hrec.2 (Set.mem_insert_of_mem _ hc)).trans_lt (lt_top_iff_ne_top.2 hn))

private theorem inside_trans {a b c : Arc} (h₁ : inside a b) (h₂ : inside b c) :
    inside a c := by
  obtain ⟨h₁a, h₁b, h₁c⟩ := h₁
  obtain ⟨h₂a, h₂b, h₂c⟩ := h₂
  exact ⟨h₂a.trans h₁a, h₁b, h₁c.trans h₂c⟩

private theorem valid_inside {a b : Arc} {n : ℕ}
    (h : inside a b) (hb : validArc n b) : validArc n a :=
  ⟨hb.1.trans h.1.le, h.2.1, h.2.2.le.trans hb.2.2⟩

/-- A valid fold splits after its first exterior component. -/
theorem first_root_split {n : ℕ} {p : Arc} {rest : List Arc} (h : validFold n (p :: rest)) :
    ∃ inner outer, rest = inner ++ outer ∧ validFold n inner ∧ validFold n outer ∧
      (∀ q ∈ inner, inside q p) ∧ (∀ q ∈ outer, p.right < q.left) := by
  induction rest with
  | nil => exact ⟨[], [], rfl, by simp [validFold], by simp [validFold], by simp, by simp⟩
  | cons q rest ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp h.2
    have hpair := hhead q (by simp)
    rcases hpair.2 with hd | hi
    · have hvalid : validFold n (q :: rest) :=
        ⟨fun a ha => h.1 a (List.mem_cons_of_mem p ha), htail⟩
      refine ⟨[], q :: rest, rfl, by simp [validFold], hvalid, by simp, ?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | hb
      · exact hd
      · exact hd.trans (((List.pairwise_cons.mp htail).1 a hb).1)
    · have hdrop : validFold n (p :: rest) := by
        constructor
        · intro a ha
          rcases List.mem_cons.mp ha with rfl | ha
          · exact h.1 _ (by simp)
          · exact h.1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha))
        · exact List.pairwise_cons.mpr
            ⟨fun a ha => hhead a (List.mem_cons_of_mem _ ha), (List.pairwise_cons.mp htail).2⟩
      obtain ⟨inner, outer, he, hinner, houter, hn, ho⟩ := ih hdrop
      have hnode : inside q p := ⟨hpair.1, (h.1 q (by simp)).2.1, hi⟩
      refine ⟨q :: inner, outer, by rw [he]; rfl, ?_, houter, ?_, ho⟩
      · constructor
        · intro a ha
          rcases List.mem_cons.mp ha with rfl | ha
          · exact h.1 _ (by simp)
          · exact hinner.1 a ha
        · exact List.pairwise_cons.mpr
            ⟨fun a ha => (List.pairwise_cons.mp htail).1 a
              (he ▸ List.mem_append_left outer ha), hinner.2⟩
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact hnode
        · exact hn a ha

/-- A root with nested arcs can be prepended to a disjoint valid exterior forest. -/
theorem first_root_join {n : ℕ} {p : Arc} {inner outer : List Arc}
    (hp : validArc n p) (hi : validFold n inner) (ho : validFold n outer)
    (hn : ∀ q ∈ inner, inside q p) (hs : ∀ q ∈ outer, p.right < q.left) :
    validFold n (p :: (inner ++ outer)) := by
  constructor
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hp
    rcases List.mem_append.mp ha with h | h
    · exact hi.1 a h
    · exact ho.1 a h
  · apply List.pairwise_cons.mpr
    refine ⟨?_, List.pairwise_append.mpr ⟨hi.2, ho.2, ?_⟩⟩
    · intro a ha
      rcases List.mem_append.mp ha with h | h
      · exact ⟨(hn _ h).1, .inr (hn _ h).2.2⟩
      · exact ⟨hp.2.1.trans (hs _ h), .inl (hs _ h)⟩
    · intro a ha b hb
      have hsep := (hn a ha).2.2.trans (hs b hb)
      exact ⟨(hi.1 a ha).2.1.trans hsep, .inl hsep⟩

private theorem direct_child_congr {f g : List Arc} {p c : Arc}
    (h : ∀ x, inside x p → (x ∈ f ↔ x ∈ g)) : directChild f p c ↔ directChild g p c := by
  constructor
  · rintro ⟨hc, hi, hn⟩
    refine ⟨(h c hi).1 hc, hi, ?_⟩
    rintro ⟨middle, hm, hcm, hmp⟩
    exact hn ⟨middle, (h middle hmp).2 hm, hcm, hmp⟩
  · rintro ⟨hc, hi, hn⟩
    refine ⟨(h c hi).2 hc, hi, ?_⟩
    rintro ⟨middle, hm, hcm, hmp⟩
    exact hn ⟨middle, (h middle hmp).1 hm, hcm, hmp⟩

private theorem children_ignore_suffix {f g : List Arc} {p : Arc}
    (h : ∀ q ∈ g, ¬ inside q p) : children (f ++ g) p = children f p := by
  classical
  have hagree (q : Arc) (hq : inside q p) : q ∈ f ++ g ↔ q ∈ f := by
    simp only [List.mem_append]
    constructor
    · rintro (hmem | hmem)
      · exact hmem
      · exact (h q hmem hq).elim
    · exact Or.inl
  have hchild (q : Arc) : directChild (f ++ g) p q = directChild f p q :=
    propext (direct_child_congr hagree)
  unfold children
  simp_rw [hchild]
  have hempty : g.filter (fun q => decide (directChild f p q)) = [] := by
    apply List.filter_eq_nil_iff.2
    intro q hq hd
    exact h q hq (of_decide_eq_true hd).2.1
  rw [List.filter_append, hempty, List.append_nil]

private theorem children_ignore_prefix {f g : List Arc} {p : Arc}
    (h : ∀ q ∈ f, ¬ inside q p) : children (f ++ g) p = children g p := by
  classical
  have hagree (q : Arc) (hq : inside q p) : q ∈ f ++ g ↔ q ∈ g := by
    simp only [List.mem_append]
    constructor
    · rintro (hmem | hmem)
      · exact (h q hmem hq).elim
      · exact hmem
    · exact Or.inr
  have hchild (q : Arc) : directChild (f ++ g) p q = directChild g p q :=
    propext (direct_child_congr hagree)
  unfold children
  simp_rw [hchild]
  have hempty : f.filter (fun q => decide (directChild g p q)) = [] := by
    apply List.filter_eq_nil_iff.2
    intro q hq hd
    exact h q hq (of_decide_eq_true hd).2.1
  rw [List.filter_append, hempty, List.nil_append]

/-- Disjoint sequential fold components contribute independently to fold energy. -/
theorem fold_energy_append {r : ℕ} (m : Model r) (t : Fin r) (f g : List Arc)
    (h : ∀ p ∈ f, ∀ q ∈ g, p.right < q.left) :
    foldEnergy m t (f ++ g) = foldEnergy m t f + foldEnergy m t g := by
  have hl : f.map (loopEnergy m t (f ++ g)) = f.map (loopEnergy m t f) := by
    apply List.map_congr_left
    intro p hp
    have hs (q : Arc) (hq : q ∈ g) : ¬ inside q p := by
      intro hi
      exact (not_lt_of_ge (hi.2.1.le.trans hi.2.2.le)) (h p hp q hq)
    unfold loopEnergy
    rw [children_ignore_suffix hs]
  have hr : g.map (loopEnergy m t (f ++ g)) = g.map (loopEnergy m t g) := by
    apply List.map_congr_left
    intro q hq
    have hs (p : Arc) (hp : p ∈ f) : ¬ inside p q := by
      intro hi
      exact (not_lt_of_ge (hi.1.le.trans hi.2.1.le)) (h p hp q hq)
    unfold loopEnergy
    rw [children_ignore_prefix hs]
  simp [foldEnergy, List.sum_append, hl, hr]

private theorem arc_order_in_fold {n : ℕ} {f : List Arc} (hf : validFold n f)
    {p q : Arc} (hp : p ∈ f) (hq : q ∈ f) (hne : p ≠ q) :
    (p.left < q.left ∧ (p.right < q.left ∨ q.right < p.right)) ∨
    (q.left < p.left ∧ (q.right < p.left ∨ p.right < q.right)) := by
  obtain ⟨i, hi, he₁⟩ := List.mem_iff_getElem.mp hp
  obtain ⟨j, hj, he₂⟩ := List.mem_iff_getElem.mp hq
  have hidx : i ≠ j := by
    intro he
    subst j
    exact hne (he₁.symm.trans he₂)
  rcases lt_or_gt_of_ne hidx with hij | hji
  · exact .inl (by simpa [he₁, he₂] using List.pairwise_iff_getElem.mp hf.2 i j hi hj hij)
  · exact .inr (by simpa [he₁, he₂] using List.pairwise_iff_getElem.mp hf.2 j i hj hi hji)

/-- Distinct children of a closing pair occupy disjoint ordered intervals. -/
theorem direct_children_disjoint {n : ℕ} {f : List Arc} (hf : validFold n f)
    {p q parent : Arc} (hp : directChild f parent p) (hq : directChild f parent q)
    (hne : p ≠ q) : p.right < q.left ∨ q.right < p.left := by
  rcases arc_order_in_fold hf hp.1 hq.1 hne with ⟨hle, hleft | hnest⟩ | ⟨hle, hright | hnest⟩
  · exact .inl hleft
  · exact (hq.2.2 ⟨p, hp.1, ⟨hle, hq.2.1.2.1, hnest⟩, hp.2.1⟩).elim
  · exact .inr hright
  · exact (hp.2.2 ⟨q, hq.1, ⟨hle, hp.2.1.2.1, hnest⟩, hq.2.1⟩).elim

/-- A pair in a valid fold has at most one immediate parent. -/
theorem direct_parent_unique {n : ℕ} {f : List Arc} (hf : validFold n f)
    {p q c : Arc} (hp : p ∈ f) (hq : q ∈ f)
    (hpc : directChild f p c) (hqc : directChild f q c) : p = q := by
  by_contra hne
  rcases arc_order_in_fold hf hp hq hne with ⟨hle, hleft | hnest⟩ | ⟨hle, hright | hnest⟩
  · have hi := hpc.2.1
    have hj := hqc.2.1
    exact (not_lt_of_ge (hj.1.le.trans (hi.2.1.le.trans hi.2.2.le))) hleft
  · exact hpc.2.2 ⟨q, hq, hqc.2.1, ⟨hle, (hf.1 q hq).2.1, hnest⟩⟩
  · have hi := hpc.2.1
    have hj := hqc.2.1
    exact (not_lt_of_ge (hi.1.le.trans (hj.2.1.le.trans hj.2.2.le))) hright
  · exact hqc.2.2 ⟨p, hp, hpc.2.1, ⟨hle, (hf.1 p hp).2.1, hnest⟩⟩

private theorem mem_children {f : List Arc} {p c : Arc} :
    c ∈ children f p ↔ directChild f p c := by
  classical
  simp [children, directChild]

/-- Every strictly nested arc lies in an immediate child's subtree. -/
theorem descendant_under_child {f : List Arc} {p c : Arc} (hc : c ∈ f) (hi : inside c p) :
    ∃ d, directChild f p d ∧ nestedIn c d := by
  classical
  induction hw : p.right - c.right using Nat.strong_induction_on generalizing c with
  | ind w ih =>
    by_cases h : ∃ middle ∈ f, inside c middle ∧ inside middle p
    · obtain ⟨q, hq, hqc, hqp⟩ := h
      have hw' : p.right - q.right < w := by
        have h₁ := hqc.2.2
        have h₂ := hqp.2.2
        omega
      obtain ⟨d, hd, hqd⟩ := ih _ hw' hq hqp rfl
      refine ⟨d, hd, .inr ?_⟩
      rcases hqd with rfl | hqd
      · exact hqc
      · exact inside_trans hqc hqd
    · exact ⟨c, ⟨hc, hi, h⟩, .inl rfl⟩

theorem no_children_iff {f : List Arc} {p : Arc} :
    children f p = [] ↔ ∀ c ∈ f, ¬ inside c p := by
  classical
  constructor
  · intro he c hc hi
    obtain ⟨d, hd, _⟩ := descendant_under_child hc hi
    exact List.not_mem_nil (he ▸ mem_children.mpr hd)
  · intro h
    unfold children
    apply List.filter_eq_nil_iff.2
    intro c hc hd
    exact h c hc (of_decide_eq_true hd).2.1

theorem sole_child_covers {f : List Arc} {p d : Arc} (h : children f p = [d]) :
    directChild f p d ∧ ∀ c ∈ f, inside c p → nestedIn c d := by
  refine ⟨mem_children.mp (by rw [h]; simp), ?_⟩
  intro c hc hi
  obtain ⟨q, hq, hn⟩ := descendant_under_child hc hi
  have hm := mem_children.mpr hq
  rw [h] at hm
  exact (List.mem_singleton.mp hm) ▸ hn

/-- A unary chain records the child at each transition and includes its final pair. -/
inductive UnaryPath : Arc → Arc → List Arc → Prop where
  | stop (p : Arc) : UnaryPath p p []
  | step {p c u : Arc} {rest : List Arc} :
      inside c p → UnaryPath c u rest → UnaryPath p u (c :: rest)

private theorem unaryPath_nested {p u : Arc} {rest : List Arc}
    (h : UnaryPath p u rest) : nestedIn u p := by
  induction h with
  | stop => exact .inl rfl
  | step hc _ ih =>
    rcases ih with h | h
    · exact .inr (h.symm ▸ hc)
    · exact .inr (inside_trans h hc)

private theorem mem_marked {f : List Arc} {p : Arc} :
    p ∈ marked f ↔ p ∈ f ∧
      ((¬ ∃ q ∈ f, inside p q) ∨
        ∃ q ∈ f, directChild f q p ∧ 2 ≤ (children f q).length) := by
  classical
  simp [marked]

private theorem sole_child_unmarked {n : ℕ} {f : List Arc} (hf : validFold n f)
    {p c : Arc} (hp : p ∈ f) (hchildren : children f p = [c]) :
    c ∉ marked f := by
  intro hmark
  have hchild := (sole_child_covers hchildren).1
  rcases (mem_marked.mp hmark).2 with hroot | ⟨q, hq, hqc, hbranch⟩
  · exact hroot ⟨p, hp, hchild.2.1⟩
  · have he := direct_parent_unique hf hp hq hchild hqc
    subst q
    simp [hchildren] at hbranch

/-- An actual chain in a fold stops at the first pair without exactly one child. -/
inductive HiddenChain (f : List Arc) : Arc → Arc → List Arc → Prop where
  | stop (p : Arc) : (children f p).length ≠ 1 → HiddenChain f p p []
  | step {p c u : Arc} {rest : List Arc} :
      children f p = [c] → HiddenChain f c u rest → HiddenChain f p u (c :: rest)

theorem hidden_chain_exists (f : List Arc) (p : Arc) :
    ∃ u path, HiddenChain f p u path := by
  induction hw : p.right - p.left using Nat.strong_induction_on generalizing p with
  | ind w ih =>
    cases h : children f p with
    | nil => exact ⟨p, [], .stop p (by simp [h])⟩
    | cons c cs =>
      cases cs with
      | nil =>
        have ⟨h₁, h₂, h₃⟩ := (sole_child_covers h).1.2.1
        have hlt : c.right - c.left < w := by omega
        obtain ⟨u, path, hu⟩ := ih _ hlt c rfl
        exact ⟨u, c :: path, .step h hu⟩
      | cons d ds => exact ⟨p, [], .stop p (by simp [h])⟩

private theorem HiddenChain.toUnaryPath {f : List Arc} {p u : Arc} {path : List Arc}
    (h : HiddenChain f p u path) : UnaryPath p u path := by
  induction h with
  | stop p _ => exact .stop p
  | step h _ ih => exact .step (sole_child_covers h).1.2.1 ih

private theorem HiddenChain.end_mem {f : List Arc} {p u : Arc} {path : List Arc}
    (h : HiddenChain f p u path) (hp : p ∈ f) : u ∈ f := by
  induction h with
  | stop => exact hp
  | step h _ ih => exact ih (sole_child_covers h).1.1

private theorem HiddenChain.ends_nonunary {f : List Arc} {p u : Arc} {path : List Arc}
    (h : HiddenChain f p u path) : (children f u).length ≠ 1 := by
  induction h with
  | stop _ h => exact h
  | step _ _ ih => exact ih

private theorem HiddenChain.descendants {f : List Arc} {p u : Arc} {path : List Arc}
    (h : HiddenChain f p u path) {c : Arc} (hc : c ∈ f) (hp : inside c p) :
    c ∈ path ∨ inside c u := by
  induction h with
  | stop => exact .inr hp
  | @step p d u rest h _ ih =>
    rcases (sole_child_covers h).2 c hc hp with rfl | hcd
    · exact .inl (List.mem_cons_self)
    · rcases ih hcd with hmem | hi
      · exact .inl (List.mem_cons_of_mem _ hmem)
      · exact .inr hi

private theorem HiddenChain.unmarked {n : ℕ} {f : List Arc} {p u : Arc} {path : List Arc}
    (h : HiddenChain f p u path) (hf : validFold n f) (hp : p ∈ f) :
    ∀ c ∈ path, c ∉ marked f := by
  induction h with
  | stop => simp
  | step hc _ ih =>
    intro c hmem
    rcases List.mem_cons.mp hmem with rfl | hr
    · exact sole_child_unmarked hf hp hc
    · exact ih (sole_child_covers hc).1.1 c hr

private theorem HiddenChain.end_inside_prefix {f : List Arc} {p u : Arc} {path : List Arc}
    (h : HiddenChain f p u path) :
    ∀ q ∈ p :: path, nestedIn u q := by
  induction h with
  | stop p _ =>
    intro q hq
    have hq' : q = p := List.mem_singleton.mp hq
    exact .inl hq'.symm
  | step hchild hchain ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact unaryPath_nested (.step (sole_child_covers hchild).1.2.1 hchain.toUnaryPath)
    · exact ih q hq

private theorem HiddenChain.prefix_not_inside {f : List Arc} {p u : Arc} {path : List Arc}
    (h : HiddenChain f p u path) {q : Arc} (hq : inside q u) :
    ∀ a ∈ p :: path, ¬ inside a q := by
  intro a ha haq
  rcases h.end_inside_prefix a ha with hh | hh
  · exact lt_asymm (hh ▸ hq.1) haq.1
  · exact (lt_irrefl _) ((hh.1.trans hq.1).trans haq.1)

/-- The actual sole-child chain is a contiguous prefix of its component. -/
theorem hidden_chain_prefix {n : ℕ} {f : List Arc} {p u : Arc} {path xs : List Arc}
    (h : HiddenChain f p u path) (hv : validFold n (p :: xs))
    (hx : ∀ q, q ∈ xs ↔ q ∈ f ∧ inside q p) :
    ∃ tail, xs = path ++ tail ∧ ∀ q, q ∈ tail ↔ q ∈ f ∧ inside q u := by
  induction h generalizing xs with
  | stop => exact ⟨xs, rfl, hx⟩
  | @step p c u path hc hrest ih =>
    have hchild := (sole_child_covers hc).1
    have hmem : c ∈ xs := (hx c).2 ⟨hchild.1, hchild.2.1⟩
    cases xs with
    | nil => contradiction
    | cons q rest =>
      have htail := (List.pairwise_cons.mp hv.2).2
      have hhead : q = c := by
        rcases List.mem_cons.mp hmem with he | hm
        · exact he.symm
        · obtain ⟨hq, hqp⟩ := (hx q).1 (List.mem_cons_self)
          rcases (sole_child_covers hc).2 q hq hqp with he | hqc
          · exact he
          · exact (lt_asymm hqc.1 ((List.pairwise_cons.mp htail).1 c hm).1).elim
      subst q
      have hv' : validFold n (c :: rest) :=
        ⟨fun q hq => hv.1 q (List.mem_cons_of_mem _ hq), htail⟩
      have hrest' (q : Arc) : q ∈ rest ↔ q ∈ f ∧ inside q c := by
        constructor
        · intro hm
          obtain ⟨hq, hqp⟩ := (hx q).1 (List.mem_cons_of_mem _ hm)
          refine ⟨hq, ?_⟩
          rcases (sole_child_covers hc).2 q hq hqp with rfl | hi
          · exact (lt_irrefl _ ((List.pairwise_cons.mp htail).1 _ hm).1).elim
          · exact hi
        · rintro ⟨hq, hqc⟩
          have hmem := (hx q).2 ⟨hq, inside_trans hqc hchild.2.1⟩
          rcases List.mem_cons.mp hmem with rfl | hm
          · exact (lt_irrefl _ hqc.1).elim
          · exact hm
      obtain ⟨tail, he, hmemTail⟩ := ih hv' hrest'
      exact ⟨tail, congrArg (List.cons c) he, hmemTail⟩

/-- Immediate marked descendants are the final branch's actual children. -/
theorem marked_children_of_chain {n : ℕ} {f : List Arc} (hf : validFold n f)
    {p u : Arc} {path : List Arc} (hp : p ∈ f) (hchain : HiddenChain f p u path)
    (c : Arc) : directChild (marked f) p c ↔
      2 ≤ (children f u).length ∧ c ∈ children f u := by
  have hinside {d : Arc} (hd : inside d u) : inside d p := by
    rcases unaryPath_nested hchain.toUnaryPath with h | h
    · rwa [h] at hd
    · exact inside_trans hd h
  have hends (d : Arc) (hm : d ∈ marked f) (hin : inside d p) : inside d u := by
    rcases hchain.descendants (mem_marked.mp hm).1 hin with hpath | hin
    · exact (hchain.unmarked hf hp d hpath hm).elim
    · exact hin
  have hmarked (d : Arc) (hcount : 2 ≤ (children f u).length) (hd : directChild f u d) :
      d ∈ marked f :=
    mem_marked.mpr ⟨hd.1, .inr ⟨u, hchain.end_mem hp, hd, hcount⟩⟩
  constructor
  · rintro ⟨hc, hcp, hno⟩
    have hcu := hends c hc hcp
    obtain ⟨d, hd, hcd⟩ := descendant_under_child (mem_marked.mp hc).1 hcu
    have hmem := mem_children.mpr hd
    have hnum : 0 < (children f u).length := List.length_pos_of_mem hmem
    have hne := hchain.ends_nonunary
    have hcount : 2 ≤ (children f u).length := by omega
    rcases hcd with rfl | hin
    · exact ⟨hcount, hmem⟩
    · exact (hno ⟨d, hmarked d hcount hd, hin, hinside hd.2.1⟩).elim
  · rintro ⟨hcount, hc⟩
    have hchild := mem_children.mp hc
    refine ⟨hmarked c hcount hchild, hinside hchild.2.1, ?_⟩
    rintro ⟨d, hd, hin, hdp⟩
    exact hchild.2.2 ⟨d, (mem_marked.mp hd).1, hin, hends d hd hdp⟩

private theorem marked_valid {n : ℕ} {f : List Arc} (hf : validFold n f) :
    validFold n (marked f) := by
  refine ⟨fun p hp => hf.1 p (mem_marked.mp hp).1, hf.2.sublist ?_⟩
  exact List.filter_sublist

private theorem fold_endpoints_nodup {n : ℕ} {f : List Arc} (h : validFold n f) :
    (f.flatMap (fun p => [p.left, p.right])).Nodup := by
  induction f with
  | nil => simp
  | cons p f ih =>
    have hp := (h.1 p (by simp)).2.1
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp h.2
    simp only [List.flatMap_cons]
    apply List.Nodup.append (by simp [hp.ne]) (ih ⟨fun q hq => h.1 q (List.mem_cons_of_mem _ hq), htail⟩)
    intro x hx hy
    obtain ⟨q, hq, hxq⟩ := List.mem_flatMap.mp hy
    have hq' := (h.1 q (List.mem_cons_of_mem _ hq)).2.1
    have ⟨hleft, horder⟩ := hhead q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hxq
    rcases hx with h₁ | h₁ <;> rcases hxq with h₂ | h₂ <;> rcases horder with h₃ | h₃ <;> omega

private theorem endpoints_sorted {n : ℕ} {f : List Arc} (h : validFold n f) :
    (endpoints f).Pairwise (· < ·) := by
  let raw := (marked f).flatMap (fun p => [p.left, p.right])
  have hp : (endpoints f).Perm raw := List.mergeSort_perm _ _
  have hn := hp.nodup_iff.mpr (fold_endpoints_nodup (marked_valid h))
  have hs : (endpoints f).Pairwise (· ≤ ·) := List.pairwise_mergeSort' (· ≤ ·) raw
  exact (hs.and hn).imp (fun h => lt_of_le_of_ne h.1 h.2)

private theorem endpoint_mem_of_marked {f : List Arc} {p : Arc} (hp : p ∈ marked f) :
    p.left ∈ endpoints f ∧ p.right ∈ endpoints f := by
  let raw := (marked f).flatMap (fun q => [q.left, q.right])
  have hperm : (endpoints f).Perm raw := List.mergeSort_perm _ _
  exact ⟨hperm.mem_iff.mpr (List.mem_flatMap.mpr ⟨p, hp, by simp⟩),
         hperm.mem_iff.mpr (List.mem_flatMap.mpr ⟨p, hp, by simp⟩)⟩

private theorem filter_lt_at_index {xs : List ℕ} (hs : xs.Pairwise (· < ·)) {k : ℕ}
    (hk : k < xs.length) :
    (xs.filter (fun x => decide (x < xs[k]))).length = k := by
  let test (x : ℕ) := decide (x < xs[k])
  have ht : (xs.take k).filter test = xs.take k := by
    apply List.filter_eq_self.2
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    have hj' : j < k := by simp only [List.length_take] at hj; omega
    simp only [test, List.getElem_take, decide_eq_true_eq]
    exact List.pairwise_iff_getElem.mp hs j k _ _ hj'
  have hd : (xs.drop k).filter test = [] := by
    apply List.filter_eq_nil_iff.2
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    simp only [test, List.getElem_drop, decide_eq_true_eq]
    by_cases he : j = 0
    · subst j
      simp
    · have hlt : k < k + j := by omega
      have hj' : k + j < xs.length := by simp only [List.length_drop] at hj; omega
      have hh := List.pairwise_iff_getElem.mp hs k (k+j) hk hj' hlt
      omega
  have heq : xs.filter test = xs.take k := by
    calc
      _ = (xs.take k ++ xs.drop k).filter test := by rw [List.take_append_drop]
      _ = _ := by rw [List.filter_append, ht, hd, List.append_nil]
  change (xs.filter test).length = k
  simp [heq, Nat.min_eq_left hk.le]

/-- The endpoint rank used in shape is its actual index in the sorted anchors. -/
theorem rank_get_endpoint {n : ℕ} {f : List Arc} (hf : validFold n f) {x : ℕ}
    (hx : x ∈ endpoints f) :
    (endpoints f)[((endpoints f).filter (fun a => decide (a < x))).length]? = some x := by
  obtain ⟨k, hk, hex⟩ := List.mem_iff_getElem.mp hx
  rw [← hex, filter_lt_at_index (endpoints_sorted hf) hk, List.getElem?_eq_getElem hk]

/-- Equal shapes pair each marked arc with the same indexed endpoint pair. -/
theorem shape_pairs {f g : List Arc} (same : shape f = shape g) :
    List.Forall₂ (fun p q =>
      ((endpoints f).filter (fun a => decide (a < p.left))).length =
        ((endpoints g).filter (fun a => decide (a < q.left))).length ∧
      ((endpoints f).filter (fun a => decide (a < p.right))).length =
        ((endpoints g).filter (fun a => decide (a < q.right))).length)
      (marked f) (marked g) := by
  have rel : List.Forall₂ (· = ·) (shape f) (shape g) := by
    simpa only [List.forall₂_eq_eq_eq] using same
  unfold shape at rel
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff] at rel
  simpa only [Prod.mk.injEq] using rel

def separated (f g : List Arc) : Prop :=
  ∀ p ∈ f, ∀ q ∈ g, p.right < q.left

private theorem separated_not_inside_left {f g : List Arc} (h : separated f g)
    {p q : Arc} (hp : p ∈ f) (hq : q ∈ g) : ¬ inside q p := by
  intro hi
  exact (not_lt_of_ge (hi.2.1.le.trans hi.2.2.le)) (h p hp q hq)

private theorem separated_not_inside_right {f g : List Arc} (h : separated f g)
    {p q : Arc} (hp : p ∈ f) (hq : q ∈ g) : ¬ inside p q := by
  intro hi
  exact (not_lt_of_ge (hi.1.le.trans hi.2.1.le)) (h p hp q hq)

private theorem inside_append_left {f g : List Arc} (h : separated f g)
    {p c : Arc} (hp : p ∈ f) (hc : inside c p) : c ∈ f ++ g ↔ c ∈ f := by
  constructor
  · intro hm
    rcases List.mem_append.mp hm with hl | hr
    · exact hl
    · exact (separated_not_inside_left h hp hr hc).elim
  · exact List.mem_append_left _

private theorem inside_append_right {f g : List Arc} (h : separated f g)
    {p c : Arc} (hp : p ∈ g) (hc : inside c p) : c ∈ f ++ g ↔ c ∈ g := by
  constructor
  · intro hm
    rcases List.mem_append.mp hm with hl | hr
    · exact (separated_not_inside_right h hl hp hc).elim
    · exact hr
  · exact List.mem_append_right _

private def markTest (f : List Arc) (p : Arc) : Prop :=
  (¬ ∃ q ∈ f, inside p q) ∨ ∃ q ∈ f, directChild f q p ∧ 2 ≤ (children f q).length

private theorem mark_test_congr {f g : List Arc} {p : Arc}
    (anc : ∀ q, inside p q → (q ∈ f ↔ q ∈ g))
    (localData : ∀ q ∈ g, inside p q →
      (directChild f q p ↔ directChild g q p) ∧ children f q = children g q) :
    markTest f p ↔ markTest g p := by
  constructor
  · rintro (hr | ⟨q, hq, hchild, hnum⟩)
    · exact .inl (fun ⟨q, hq, hpq⟩ => hr ⟨q, (anc q hpq).2 hq, hpq⟩)
    · have hpq := hchild.2.1
      have hq' := (anc q hpq).1 hq
      obtain ⟨hc, he⟩ := localData q hq' hpq
      exact .inr ⟨q, hq', hc.mp hchild, he ▸ hnum⟩
  · rintro (hr | ⟨q, hq, hchild, hnum⟩)
    · exact .inl (fun ⟨q, hq, hpq⟩ => hr ⟨q, (anc q hpq).1 hq, hpq⟩)
    · have hpq := hchild.2.1
      obtain ⟨hc, he⟩ := localData q hq hpq
      exact .inr ⟨q, (anc q hpq).2 hq, hc.mpr hchild, he.symm ▸ hnum⟩

private theorem hidden_chain_tail_mark {f : List Arc} {p u c : Arc} {path tail : List Arc}
    (h : HiddenChain f p u path) (he : f = (p :: path) ++ tail)
    (ht : ∀ q, q ∈ tail ↔ q ∈ f ∧ inside q u)
    (hc : c ∈ tail) (hcount : 2 ≤ (children f u).length) : markTest f c ↔ markTest tail c := by
  have hp : p ∈ f := by rw [he]; simp
  have hu := h.end_mem hp
  obtain ⟨hcf, hcu⟩ := (ht c).1 hc
  have hchild (a : Arc) (ha : a ∈ tail) : directChild f a c ↔ directChild tail a c := by
    apply direct_child_congr
    intro q hqa
    constructor
    · intro hq
      exact (ht q).2 ⟨hq, inside_trans hqa ((ht a).1 ha).2⟩
    · exact fun hq => ((ht q).1 hq).1
  have hchildren (a : Arc) (ha : a ∈ tail) : children f a = children tail a := by
    have hn := h.prefix_not_inside ((ht a).1 ha).2
    exact (congrArg (fun xs => children xs a) he).trans (children_ignore_prefix hn)
  have root_of_tail :
      (¬ ∃ a ∈ tail, inside c a) ↔ directChild f u c := by
    constructor
    · intro hr
      refine ⟨hcf, hcu, ?_⟩
      rintro ⟨a, ha, hca, hau⟩
      exact hr ⟨a, (ht a).2 ⟨ha, hau⟩, hca⟩
    · intro hd
      rintro ⟨a, ha, hca⟩
      obtain ⟨haf, hau⟩ := (ht a).1 ha
      exact hd.2.2 ⟨a, haf, hca, hau⟩
  constructor
  · rintro (hroot | ⟨a, ha, hd, hn⟩)
    · exact (hroot ⟨u, hu, hcu⟩).elim
    · rw [he, List.mem_append] at ha
      rcases ha with hprefix | htail
      · rcases h.end_inside_prefix a hprefix with rfl | hau
        · exact .inl (root_of_tail.2 hd)
        · exact (hd.2.2 ⟨u, hu, hcu, hau⟩).elim
      · exact .inr ⟨a, htail, (hchild a htail).1 hd, hchildren a htail ▸ hn⟩
  · rintro (hroot | ⟨a, ha, hd, hn⟩)
    · exact .inr ⟨u, hu, root_of_tail.1 hroot, hcount⟩
    · exact .inr ⟨a, ((ht a).1 ha).1, (hchild a ha).2 hd, (hchildren a ha).symm ▸ hn⟩

/-- The chain is invisible in the marked forest, and the branching tail retains its own marks. -/
theorem marked_hidden_chain {n : ℕ} {f : List Arc} {p u : Arc} {path tail : List Arc}
    (hf : validFold n f) (h : HiddenChain f p u path)
    (he : f = (p :: path) ++ tail) (ht : ∀ q, q ∈ tail ↔ q ∈ f ∧ inside q u) :
    marked f = p :: marked tail := by
  classical
  let keep (q : Arc) : Bool := decide
    ((¬ ∃ a ∈ f, inside q a) ∨ ∃ a ∈ f, directChild f a q ∧ 2 ≤ (children f a).length)
  have hp : p ∈ f := by rw [he]; simp
  have hroot : ¬ ∃ q ∈ f, inside p q := by
    have hf' : validFold n (p :: (path ++ tail)) := by rw [← List.cons_append, ← he]; exact hf
    rintro ⟨q, hq, hpq⟩
    rw [he, List.cons_append] at hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact (lt_irrefl _) hpq.1
    · exact lt_asymm hpq.1 ((List.pairwise_cons.mp hf'.2).1 _ hq).1
  have hkeep : keep p = true := decide_eq_true (.inl hroot)
  have hskip : path.filter keep = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro q hq hk
    have hmark : q ∈ marked f := by
      apply mem_marked.mpr
      exact ⟨by rw [he]; simp [hq], of_decide_eq_true hk⟩
    exact h.unmarked hf hp q hq hmark
  have htail : tail.filter keep = marked tail := by
    unfold marked
    apply List.filter_congr
    intro q hq
    have hcount : 2 ≤ (children f u).length := by
      obtain ⟨a, ha, _⟩ := descendant_under_child ((ht q).1 hq).1 ((ht q).1 hq).2
      have hn := List.length_pos_of_mem (mem_children.mpr ha)
      have hne := h.ends_nonunary
      omega
    apply Bool.eq_iff_iff.mpr
    simpa only [keep, decide_eq_true_eq, markTest] using hidden_chain_tail_mark h he ht hq hcount
  calc
    marked f = f.filter keep := rfl
    _ = ((p :: path) ++ tail).filter keep := congrArg (fun xs => xs.filter keep) he
    _ = _ := by simp [List.filter_append, hkeep, hskip, htail]

private theorem mark_test_append_left {f g : List Arc} (h : separated f g)
    {p : Arc} (hp : p ∈ f) : markTest (f ++ g) p ↔ markTest f p := by
  apply mark_test_congr
  · intro q hpq
    constructor
    · intro hm
      rcases List.mem_append.mp hm with hl | hr
      · exact hl
      · exact (separated_not_inside_right h hp hr hpq).elim
    · exact List.mem_append_left _
  · intro q hq _
    exact ⟨direct_child_congr (fun _ => inside_append_left h hq),
      children_ignore_suffix (fun _ ht => separated_not_inside_left h hq ht)⟩

private theorem mark_test_append_right {f g : List Arc} (h : separated f g)
    {p : Arc} (hp : p ∈ g) : markTest (f ++ g) p ↔ markTest g p := by
  apply mark_test_congr
  · intro q hpq
    constructor
    · intro hm
      rcases List.mem_append.mp hm with hl | hr
      · exact (separated_not_inside_left h hl hp hpq).elim
      · exact hr
    · exact List.mem_append_right _
  · intro q hq _
    exact ⟨direct_child_congr (fun _ => inside_append_right h hq),
      children_ignore_prefix (fun _ ht => separated_not_inside_right h ht hq)⟩

/-- Marking exterior components commutes with disjoint sequential concatenation. -/
theorem marked_append {f g : List Arc} (h : separated f g) :
    marked (f ++ g) = marked f ++ marked g := by
  classical
  unfold marked
  rw [List.filter_append]
  congr 1
  · apply List.filter_congr
    intro p hp
    apply Bool.eq_iff_iff.mpr
    simpa only [markTest, decide_eq_true_eq] using mark_test_append_left h hp
  · apply List.filter_congr
    intro p hp
    apply Bool.eq_iff_iff.mpr
    simpa only [markTest, decide_eq_true_eq] using mark_test_append_right h hp

def exteriorRoots (f : List Arc) : List Arc := by
  classical
  exact f.filter fun p => decide (¬ ∃ q ∈ f, inside p q)

theorem exterior_roots_append {f g : List Arc} (h : separated f g) :
    exteriorRoots (f ++ g) = exteriorRoots f ++ exteriorRoots g := by
  classical
  unfold exteriorRoots
  rw [List.filter_append]
  congr 1
  · apply List.filter_congr
    intro p hp
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    apply not_congr
    constructor
    · rintro ⟨q, hq, hinside⟩
      rcases List.mem_append.mp hq with hl | hr
      · exact ⟨q, hl, hinside⟩
      · exact (separated_not_inside_right h hp hr hinside).elim
    · rintro ⟨q, hq, hinside⟩
      exact ⟨q, List.mem_append_left _ hq, hinside⟩
  · apply List.filter_congr
    intro p hp
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    apply not_congr
    constructor
    · rintro ⟨q, hq, hinside⟩
      rcases List.mem_append.mp hq with hl | hr
      · exact (separated_not_inside_left h hl hp hinside).elim
      · exact ⟨q, hr, hinside⟩
    · rintro ⟨q, hq, hinside⟩
      exact ⟨q, List.mem_append_right _ hq, hinside⟩

theorem exterior_roots_of_enclosed {p : Arc} {f : List Arc}
    (h : ∀ q ∈ f, inside q p) : exteriorRoots (p :: f) = [p] := by
  classical
  have none : ¬∃ q ∈ p :: f, inside p q := by
    rintro ⟨q, hq, hpq⟩
    rcases List.mem_cons.mp hq with rfl | hm
    · exact (lt_irrefl _) hpq.1
    · exact lt_asymm hpq.1 (h q hm).1
  have hEmpty : f.filter (fun q => decide (¬ ∃ a ∈ p :: f, inside q a)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro q hq hkeep
    exact (of_decide_eq_true hkeep) ⟨p, List.mem_cons_self, h q hq⟩
  unfold exteriorRoots
  rw [List.filter_cons]
  have htrue : (decide (¬ ∃ q ∈ p :: f, inside p q)) = true := decide_eq_true none
  rw [htrue, ite_eq_left (rfl : true = true), hEmpty]

theorem children_of_enclosed {p : Arc} {f : List Arc}
    (h : ∀ q ∈ f, inside q p) : children (p :: f) p = exteriorRoots f := by
  classical
  have hnone : ¬ directChild (p :: f) p p := fun hx => (lt_irrefl _) hx.2.1.1
  unfold children exteriorRoots
  simp only [List.filter_cons, hnone, decide_false, Bool.false_eq_true, ite_false]
  apply List.filter_congr
  intro q hq
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · intro hchild
    rintro ⟨a, ha, hqa⟩
    exact hchild.2.2 ⟨a, List.mem_cons_of_mem _ ha, hqa, h a ha⟩
  · intro hroot
    refine ⟨List.mem_cons_of_mem _ hq, h q hq, ?_⟩
    rintro ⟨a, ha, hqa, hap⟩
    rcases List.mem_cons.mp ha with rfl | ha
    · exact (lt_irrefl _) hap.1
    · exact hroot ⟨a, ha, hqa⟩

private theorem mem_endpoints_iff {f : List Arc} {e : ℕ} :
    e ∈ endpoints f ↔ ∃ p ∈ marked f, e = p.left ∨ e = p.right := by
  have hp : (endpoints f).Perm ((marked f).flatMap (fun p => [p.left, p.right])) :=
    List.mergeSort_perm _ _
  rw [hp.mem_iff]
  simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]

private theorem endpoints_separated {n : ℕ} {f g : List Arc}
    (hf : validFold n f) (hg : validFold n g) (h : separated f g) :
    ∀ a ∈ endpoints f, ∀ b ∈ endpoints g, a < b := by
  intro a ha b hb
  obtain ⟨p, hp, hpends⟩ := mem_endpoints_iff.mp ha
  obtain ⟨q, hq, hqends⟩ := mem_endpoints_iff.mp hb
  have hpf := (mem_marked.mp hp).1
  have hqg := (mem_marked.mp hq).1
  have hs := h p hpf q hqg
  have hpr := (hf.1 p hpf).2.1
  have hqr := (hg.1 q hqg).2.1
  rcases hpends with rfl | rfl <;> rcases hqends with rfl | rfl <;> omega

theorem endpoints_append {n : ℕ} {f g : List Arc}
    (hf : validFold n f) (hg : validFold n g) (h : separated f g) :
    endpoints (f ++ g) = endpoints f ++ endpoints g := by
  let raw (f : List Arc) := (marked f).flatMap (fun p => [p.left, p.right])
  have hraw : raw (f ++ g) = raw f ++ raw g := by simp [raw, marked_append h]
  have hperm (f : List Arc) : (endpoints f).Perm (raw f) := List.mergeSort_perm _ _
  have hperm' : (endpoints (f ++ g)).Perm (endpoints f ++ endpoints g) :=
    (hperm (f ++ g)).trans (hraw ▸ (hperm f).symm.append (hperm g).symm)
  have hsort (f : List Arc) : (endpoints f).Pairwise (· ≤ ·) :=
    List.pairwise_mergeSort' (· ≤ ·) (raw f)
  apply hperm'.eq_of_pairwise' (r := (· ≤ ·)) (hsort _)
  exact List.pairwise_append.mpr ⟨hsort _, hsort _, fun a ha b hb => (endpoints_separated hf hg h a ha b hb).le⟩

def offsetRanks (k : ℕ) : ℕ × ℕ → ℕ × ℕ := fun i => (k + i.1, k + i.2)

/-- The rank offset is the only change to the second forest's shape. -/
theorem shape_append {n : ℕ} {f g : List Arc}
    (hf : validFold n f) (hg : validFold n g) (h : separated f g) :
    shape (f ++ g) = shape f ++ (shape g).map (offsetRanks (endpoints f).length) := by
  have hsep := endpoints_separated hf hg h
  have left_rank (e : ℕ) (he : e ∈ endpoints f) :
      ((endpoints (f ++ g)).filter (fun a => decide (a < e))).length =
        ((endpoints f).filter (fun a => decide (a < e))).length := by
    rw [endpoints_append hf hg h, List.filter_append]
    have hnone : (endpoints g).filter (fun a => decide (a < e)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro a ha
      simpa using (not_lt_of_ge (hsep e he a ha).le)
    simp [hnone]
  have right_rank (e : ℕ) (he : e ∈ endpoints g) :
      ((endpoints (f ++ g)).filter (fun a => decide (a < e))).length =
        (endpoints f).length + ((endpoints g).filter (fun a => decide (a < e))).length := by
    rw [endpoints_append hf hg h, List.filter_append, List.length_append]
    have hall : (endpoints f).filter (fun a => decide (a < e)) = endpoints f := by
      apply List.filter_eq_self.mpr
      intro a ha
      simpa using hsep a ha e he
    rw [hall]
  unfold shape
  rw [marked_append h, List.map_append, List.map_map]
  congr 1
  · apply List.map_congr_left
    intro p hp
    have hs := endpoint_mem_of_marked hp
    rw [left_rank p.left hs.1, left_rank p.right hs.2]
  · apply List.map_congr_left
    intro p hp
    have hs := endpoint_mem_of_marked hp
    rw [right_rank p.left hs.1, right_rank p.right hs.2]
    rfl

private theorem endpoints_length (f : List Arc) :
    (endpoints f).length = 2 * (shape f).length := by
  let raw := (marked f).flatMap (fun p => [p.left, p.right])
  have hperm : (endpoints f).Perm raw := List.mergeSort_perm _ _
  rw [hperm.length_eq]
  simp only [raw, shape, List.length_map]
  induction marked f with
  | nil => simp
  | cons p rest ih => simp [ih]; omega

private theorem marked_head_of_enclosed {p : Arc} {xs : List Arc}
    (hs : ∀ q ∈ xs, inside q p) :
    (marked (p :: xs)).head? = some p := by
  have hroot : ¬ ∃ q ∈ p :: xs, inside p q := by
    rintro ⟨q, hq, hpq⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact (lt_irrefl _) hpq.1
    · exact (lt_asymm hpq.1 (hs q hq).1)
  have ht : (¬ ∃ q ∈ p :: xs, inside p q) ∨
      ∃ q ∈ p :: xs, directChild (p :: xs) q p ∧ 2 ≤ (children (p :: xs) q).length :=
    .inl hroot
  simp only [marked, List.filter_cons, ht, decide_true, ite_true, List.head?_cons]

private theorem last_rank {xs : List ℕ} (hs : xs.Pairwise (· < ·)) {e : ℕ}
    (he : e ∈ xs) (hb : ∀ x ∈ xs, x ≤ e) :
    (xs.filter (fun a => decide (a < e))).length = xs.length - 1 := by
  obtain ⟨k, hk, hval⟩ := List.mem_iff_getElem.mp he
  rw [← hval, filter_lt_at_index hs hk]
  by_contra! hn
  have hnext : k + 1 < xs.length := by omega
  have hlt := List.pairwise_iff_getElem.mp hs k (k+1) hk hnext (by omega)
  have hle := hb _ (List.getElem_mem hnext)
  omega

private theorem enclosed_root_shape {n : ℕ} {p : Arc} {xs : List Arc}
    (hf : validFold n (p :: xs)) (hs : ∀ q ∈ xs, inside q p) :
    (shape (p :: xs)).head?.map Prod.snd = some (2 * (shape (p :: xs)).length - 1) := by
  have hhead := marked_head_of_enclosed hs
  have hmem : p ∈ marked (p :: xs) := by
    cases he : marked (p :: xs) with
    | nil => simp [he] at hhead
    | cons first rest =>
      simp only [he, List.head?_cons, Option.some.injEq] at hhead
      simp [hhead]
  have hlast : ∀ e ∈ endpoints (p :: xs), e ≤ p.right := by
    intro e he
    obtain ⟨q, hq, hends⟩ := mem_endpoints_iff.mp he
    have hq' := (mem_marked.mp hq).1
    have hright : q.right ≤ p.right := by
      rcases List.mem_cons.mp hq' with rfl | hin
      · exact le_rfl
      · exact (hs q hin).2.2.le
    rcases hends with rfl | rfl
    · exact (hf.1 q hq').2.1.le.trans hright
    · exact hright
  have hrank := last_rank (endpoints_sorted hf) (endpoint_mem_of_marked hmem).2 hlast
  rw [endpoints_length] at hrank
  have hh :
      (shape (p :: xs)).head?.map Prod.snd =
        some (((endpoints (p :: xs)).filter (fun a => decide (a < p.right))).length) := by
    simp only [shape, List.head?_map, hhead, Option.map_some]
  exact hh.trans (congrArg some hrank)

private theorem shape_head_keep (x y : List (ℕ × ℕ)) (hx : x.head?.map Prod.snd ≠ none) :
    (x ++ y).head?.map Prod.snd = x.head?.map Prod.snd := by
  cases x with
  | nil => contradiction
  | cons a rest => rfl

private theorem offset_rank_injective (k : ℕ) : Function.Injective (offsetRanks k) := by
  intro a b h
  have h₁ : k + a.1 = k + b.1 := congrArg Prod.fst h
  have h₂ : k + a.2 = k + b.2 := congrArg Prod.snd h
  exact Prod.ext (by omega) (by omega)

/-- Equal marked shapes have equal first-root shapes and equal exterior suffix shapes. -/
theorem same_shape_root_split {n m : ℕ} {p q : Arc} {inner outer inner' outer' : List Arc}
    (h₁ : validFold n (p :: inner)) (h₂ : validFold n outer)
    (h₃ : validFold m (q :: inner')) (h₄ : validFold m outer')
    (hn₁ : ∀ a ∈ inner, inside a p) (hn₂ : ∀ a ∈ inner', inside a q)
    (hs₁ : separated (p :: inner) outer) (hs₂ : separated (q :: inner') outer')
    (he : shape ((p :: inner) ++ outer) = shape ((q :: inner') ++ outer')) :
    shape (p :: inner) = shape (q :: inner') ∧ shape outer = shape outer' := by
  have hh₁ := enclosed_root_shape h₁ hn₁
  have hh₂ := enclosed_root_shape h₃ hn₂
  have hpos₁ : 0 < (shape (p :: inner)).length := by
    by_contra! h
    have hnil := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    simp [hnil] at hh₁
  have hpos₂ : 0 < (shape (q :: inner')).length := by
    by_contra! h
    have hnil := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    simp [hnil] at hh₂
  rw [shape_append h₁ h₂ hs₁, shape_append h₃ h₄ hs₂] at he
  have hhead := congrArg (fun (l : List (ℕ × ℕ)) => l.head?.map Prod.snd) he
  rw [shape_head_keep _ _ (by simp [hh₁]), shape_head_keep _ _ (by simp [hh₂]), hh₁, hh₂] at hhead
  have hlen : (shape (p :: inner)).length = (shape (q :: inner')).length := by
    have hn := Option.some.inj hhead
    omega
  obtain ⟨he₁, he₂⟩ := List.append_inj he hlen
  rw [endpoints_length, endpoints_length, hlen] at he₂
  exact ⟨he₁, List.map_injective_iff.mpr (offset_rank_injective _) he₂⟩

private theorem marked_head_first {n : ℕ} {p : Arc} {xs : List Arc}
    (hf : validFold n (p :: xs)) : (marked (p :: xs)).head? = some p := by
  have hroot : ¬ ∃ q ∈ p :: xs, inside p q := by
    rintro ⟨q, hq, hpq⟩
    rcases List.mem_cons.mp hq with rfl | hr
    · exact (lt_irrefl _) hpq.1
    · exact lt_asymm hpq.1 ((List.pairwise_cons.mp hf.2).1 q hr).1
  have ht : (¬ ∃ q ∈ p :: xs, inside p q) ∨
      ∃ q ∈ p :: xs, directChild (p :: xs) q p ∧ 2 ≤ (children (p :: xs) q).length :=
    .inl hroot
  simp only [marked, List.filter_cons, ht, decide_true, ite_true, List.head?_cons]

private theorem shape_empty_iff {n : ℕ} {f : List Arc} (hf : validFold n f) :
    shape f = [] ↔ f = [] := by
  cases f with
  | nil => simp [shape, marked]
  | cons p rest =>
    have hh := marked_head_first hf
    have hne : marked (p :: rest) ≠ [] := by
      intro h
      simp [h] at hh
    simp [shape, hne]

def SameShape {r : ℕ} (folds : Fin r → List Arc) : Prop :=
  ∀ t u, shape (folds t) = shape (folds u)

def AnchorsPresent {r : ℕ} (folds : Fin r → List Arc) (alignment : List (Column r)) : Prop :=
  ∀ t k, k < (endpoints (folds t)).length →
    ∃ col ∈ alignment, ∀ u, col u = (endpoints (folds u))[k]?

theorem join_separated_anchors {r : ℕ} {n : Positions r}
    {f g : Fin r → List Arc} (hvf : ∀ t, validFold (n t) (f t))
    (hvg : ∀ t, validFold (n t) (g t)) (hs : ∀ t, separated (f t) (g t))
    (hshape : SameShape f) {al gap other : List (Column r)}
    (hf : AnchorsPresent f al) (hg : AnchorsPresent g other) :
    AnchorsPresent (fun t => f t ++ g t) (al ++ (gap ++ other)) := by
  intro t k hk
  let off := (endpoints (f t)).length
  have hlen (u : Fin r) : (endpoints (f u)).length = off := by
    unfold off
    rw [endpoints_length, endpoints_length, hshape u t]
  have hends (u : Fin r) : endpoints ((fun t => f t ++ g t) u) =
      endpoints (f u) ++ endpoints (g u) := endpoints_append (hvf u) (hvg u) (hs u)
  by_cases he : k < off
  · obtain ⟨col, hc, hcol⟩ := hf t k he
    refine ⟨col, List.mem_append_left _ hc, fun u => ?_⟩
    rw [hcol, hends, List.getElem?_append_left ((hlen u).symm ▸ he)]
  · have hle : off ≤ k := by omega
    have hidx : k - off < (endpoints (g t)).length := by
      rw [hends, List.length_append] at hk
      omega
    obtain ⟨col, hc, hcol⟩ := hg t (k - off) hidx
    refine ⟨col, List.mem_append_right _ (List.mem_append_right _ hc), fun u => ?_⟩
    rw [hcol, hends, List.getElem?_append_right ((hlen u).symm ▸ hle), hlen]

/-- The first exterior component of each row and the rest of the forest. -/
structure FirstRootDecomposition {r : ℕ} (n : Positions r) (folds : Fin r → List Arc) where
  root : Fin r → Arc
  inner : Fin r → List Arc
  outside : Fin r → List Arc
  join : ∀ t, folds t = (root t :: inner t) ++ outside t
  validFirst : ∀ t, validFold (n t) (root t :: inner t)
  validOutside : ∀ t, validFold (n t) (outside t)
  enclosed : ∀ t, ∀ p ∈ inner t, inside p (root t)
  disjoint : ∀ t, separated (root t :: inner t) (outside t)
  firstShape : SameShape (fun t => root t :: inner t)
  outsideShape : SameShape outside

/-- Equal marked forests have either no roots in every row or a common first component. -/
theorem first_root_decomposition {r : ℕ} (row : Fin r) {n : Positions r}
    {folds : Fin r → List Arc} (hvalid : ∀ t, validFold (n t) (folds t)) (hshape : SameShape folds)
    (hnonempty : folds row ≠ []) : Nonempty (FirstRootDecomposition n folds) := by
  have hne (t : Fin r) : folds t ≠ [] := by
    intro he
    have ht := (shape_empty_iff (hvalid t)).2 he
    exact hnonempty ((shape_empty_iff (hvalid row)).1 ((hshape row t).trans ht))
  have one (t : Fin r) : ∃ p inner outside,
      folds t = (p :: inner) ++ outside ∧ validFold (n t) (p :: inner) ∧
      validFold (n t) outside ∧ (∀ q ∈ inner, inside q p) ∧ separated (p :: inner) outside := by
    cases ht : folds t with
    | nil => exact (hne t ht).elim
    | cons p rest =>
      have hv : validFold (n t) (p :: rest) := ht ▸ hvalid t
      obtain ⟨inner, outside, he, hi, ho, hn, hs⟩ := first_root_split hv
      have hvf : validFold (n t) (p :: inner) := by
        simpa using first_root_join (outer := []) (hv.1 _ (by simp)) hi
          (by simp [validFold]) hn (by simp)
      refine ⟨p, inner, outside, by rw [he]; rfl, hvf, ho, hn, ?_⟩
      intro a ha b hb
      rcases List.mem_cons.mp ha with rfl | hh
      · exact hs b hb
      · exact (hn a hh).2.2.trans (hs b hb)
  choose roots inner outside hjoin hfirst houtside henclosed hsep using one
  have hparts (t u : Fin r) :
      shape (roots t :: inner t) = shape (roots u :: inner u) ∧
        shape (outside t) = shape (outside u) :=
    same_shape_root_split (hfirst t) (houtside t) (hfirst u) (houtside u)
      (henclosed t) (henclosed u) (hsep t) (hsep u) (by simpa only [← hjoin t, ← hjoin u] using hshape t u)
  exact ⟨⟨roots, inner, outside, hjoin, hfirst, houtside, henclosed, hsep,
    fun t u => (hparts t u).1, fun t u => (hparts t u).2⟩⟩

private theorem FirstRootDecomposition.root_marked {r : ℕ} {n : Positions r}
    {folds : Fin r → List Arc} (d : FirstRootDecomposition n folds)
    (hvalid : ∀ t, validFold (n t) (folds t)) (t : Fin r) :
    d.root t ∈ marked (folds t) := by
  have ht : validFold (n t) (d.root t :: (d.inner t ++ d.outside t)) := by
    rw [← List.cons_append, ← d.join t]
    exact hvalid t
  have hh : (marked (folds t)).head? = some (d.root t) := by
    rw [d.join t, List.cons_append]
    exact marked_head_first ht
  cases he : marked (folds t) with
  | nil => simp [he] at hh
  | cons first rest =>
    simp only [he, List.head?_cons, Option.some.injEq] at hh
    simp [hh]

private theorem FirstRootDecomposition.shape_head {r : ℕ} {n : Positions r}
    {folds : Fin r → List Arc} (d : FirstRootDecomposition n folds)
    (hvalid : ∀ t, validFold (n t) (folds t)) (t : Fin r) :
    (shape (folds t)).head? = some
      (((endpoints (folds t)).filter (fun a => decide (a < (d.root t).left))).length,
       ((endpoints (folds t)).filter (fun a => decide (a < (d.root t).right))).length) := by
  have ht : validFold (n t) (d.root t :: (d.inner t ++ d.outside t)) := by
    rw [← List.cons_append, ← d.join t]
    exact hvalid t
  have hh : (marked (folds t)).head? = some (d.root t) := by
    rw [d.join t, List.cons_append]
    exact marked_head_first ht
  simp only [shape, List.head?_map, hh, Option.map_some]

/-- Both endpoints of the corresponding exterior roots occur as full columns. -/
theorem FirstRootDecomposition.root_anchors {r : ℕ} (row : Fin r) {n : Positions r}
    {folds : Fin r → List Arc} (d : FirstRootDecomposition n folds)
    (hvalid : ∀ t, validFold (n t) (folds t)) (hshape : SameShape folds)
    {alignment : List (Column r)} (ha : AnchorsPresent folds alignment) :
    fullColumn (fun t => (d.root t).left) ∈ alignment ∧
      fullColumn (fun t => (d.root t).right) ∈ alignment := by
  let kL (t : Fin r) := ((endpoints (folds t)).filter (fun a => decide (a < (d.root t).left))).length
  let kR (t : Fin r) := ((endpoints (folds t)).filter (fun a => decide (a < (d.root t).right))).length
  have hEq (t : Fin r) : kL t = kL row ∧ kR t = kR row := by
    have hhead := congrArg List.head? (hshape t row)
    rw [d.shape_head hvalid t, d.shape_head hvalid row] at hhead
    exact ⟨congrArg Prod.fst (Option.some.inj hhead), congrArg Prod.snd (Option.some.inj hhead)⟩
  have getL (t : Fin r) : (endpoints (folds t))[kL t]? = some (d.root t).left :=
    rank_get_endpoint (hvalid t) (endpoint_mem_of_marked (d.root_marked hvalid t)).1
  have getR (t : Fin r) : (endpoints (folds t))[kR t]? = some (d.root t).right :=
    rank_get_endpoint (hvalid t) (endpoint_mem_of_marked (d.root_marked hvalid t)).2
  have hkL := (List.getElem?_eq_some_iff.mp (getL row)).choose
  have hkR := (List.getElem?_eq_some_iff.mp (getR row)).choose
  obtain ⟨left, hl, hleft⟩ := ha row (kL row) hkL
  obtain ⟨right, hr, hright⟩ := ha row (kR row) hkR
  have leq : left = fullColumn (fun t => (d.root t).left) := by
    funext t
    rw [hleft, ← (hEq t).1, getL]
    rfl
  have req : right = fullColumn (fun t => (d.root t).right) := by
    funext t
    rw [hright, ← (hEq t).2, getR]
    rfl
  exact ⟨leq ▸ hl, req ▸ hr⟩

def FirstRootDecomposition.first {r : ℕ} {n : Positions r} {folds : Fin r → List Arc}
    (d : FirstRootDecomposition n folds) : Fin r → List Arc :=
  fun t => d.root t :: d.inner t

def FirstRootDecomposition.opens {r : ℕ} {n : Positions r} {folds : Fin r → List Arc}
    (d : FirstRootDecomposition n folds) : Positions r := fun t => (d.root t).left

def FirstRootDecomposition.closes {r : ℕ} {n : Positions r} {folds : Fin r → List Arc}
    (d : FirstRootDecomposition n folds) : Positions r := fun t => (d.root t).right

private theorem FirstRootDecomposition.endpoints_join {r : ℕ} {n : Positions r}
    {folds : Fin r → List Arc} (d : FirstRootDecomposition n folds) (t : Fin r) :
    endpoints (folds t) = endpoints (d.first t) ++ endpoints (d.outside t) := by
  rw [d.join t]
  exact endpoints_append (d.validFirst t) (d.validOutside t) (d.disjoint t)

private theorem FirstRootDecomposition.first_endpoint_length {r : ℕ} {n : Positions r}
    {folds : Fin r → List Arc} (d : FirstRootDecomposition n folds) (t u : Fin r) :
    (endpoints (d.first t)).length = (endpoints (d.first u)).length := by
  have hs : shape (d.first t) = shape (d.first u) := d.firstShape t u
  rw [endpoints_length, endpoints_length, hs]

private theorem FirstRootDecomposition.first_endpoint_bounds {r : ℕ} {n : Positions r}
    {folds : Fin r → List Arc} (d : FirstRootDecomposition n folds) (t : Fin r) {k : ℕ}
    (hk : k ∈ endpoints (d.first t)) : d.opens t ≤ k ∧ k ≤ d.closes t := by
  obtain ⟨p, hp', he⟩ := mem_endpoints_iff.mp hk
  have hp := (mem_marked.mp hp').1
  have hvalid := (d.validFirst t).1 p hp
  have h : d.opens t ≤ p.left ∧ p.right ≤ d.closes t := by
    rcases List.mem_cons.mp hp with rfl | hin
    · exact ⟨le_rfl, le_rfl⟩
    · exact ⟨(d.enclosed t p hin).1.le, (d.enclosed t p hin).2.2.le⟩
  rcases he with rfl | rfl
  · exact ⟨h.1, hvalid.2.1.le.trans h.2⟩
  · exact ⟨h.1.trans hvalid.2.1.le, h.2⟩

private theorem FirstRootDecomposition.outside_endpoint_bounds {r : ℕ} {n : Positions r}
    {folds : Fin r → List Arc} (d : FirstRootDecomposition n folds) (t : Fin r) {k : ℕ}
    (hk : k ∈ endpoints (d.outside t)) : d.closes t < k := by
  obtain ⟨p, hp', he⟩ := mem_endpoints_iff.mp hk
  have hp := (mem_marked.mp hp').1
  have hs := d.disjoint t (d.root t) (by simp) p hp
  rcases he with rfl | rfl
  · exact hs
  · exact hs.trans ((d.validOutside t).1 p hp).2.1

/-- Required anchors localize to the first component and the exterior suffix. -/
theorem FirstRootDecomposition.restrict_anchors {r : ℕ} (row : Fin r) {n : Positions r}
    {folds : Fin r → List Arc} (d : FirstRootDecomposition n folds)
    (a b : Positions r) (pre block post : List (Column r))
    (hpre : alignedBox a (shiftDown d.opens) pre)
    (hblock : alignedBox d.opens d.closes block) (hpost : alignedBox (shiftUp d.closes) b post)
    (ha : AnchorsPresent folds (pre ++ (block ++ post))) :
    AnchorsPresent d.first block ∧ AnchorsPresent d.outside post := by
  constructor
  · intro t k hk
    have hkAll : k < (endpoints (folds t)).length := by
      rw [d.endpoints_join, List.length_append]
      omega
    obtain ⟨col, hcol, hvalues⟩ := ha t k hkAll
    have hvalues' (u : Fin r) : col u = (endpoints (d.first u))[k]? := by
      have hku : k < (endpoints (d.first u)).length := d.first_endpoint_length t u ▸ hk
      rw [hvalues, d.endpoints_join, List.getElem?_append_left hku]
    have hkr : k < (endpoints (d.first row)).length := d.first_endpoint_length t row ▸ hk
    have hr : col row = some (endpoints (d.first row))[k] := by
      rw [hvalues', List.getElem?_eq_getElem hkr]
    have hb := d.first_endpoint_bounds row (List.getElem_mem hkr)
    have hmem : col ∈ block := by
      rcases List.mem_append.mp hcol with hcPre | hcAfter
      · have hz := (aligned_position_in_box hpre hcPre hr).2
        have hroot := (d.validFirst row).1 (d.root row) (by simp)
        have hpos : 1 ≤ d.opens row := hroot.1
        dsimp only [shiftDown] at hz
        omega
      · rcases List.mem_append.mp hcAfter with hc | hcPost
        · exact hc
        · have hz := (aligned_position_in_box hpost hcPost hr).1
          dsimp only [shiftUp] at hz
          omega
    exact ⟨col, hmem, hvalues'⟩
  · intro t k hk
    let offset := (endpoints (d.first t)).length
    have hkAll : offset + k < (endpoints (folds t)).length := by
      rw [d.endpoints_join, List.length_append]
      exact Nat.add_lt_add_left hk _
    obtain ⟨col, hcol, hvalues⟩ := ha t (offset + k) hkAll
    have hvalues' (u : Fin r) : col u = (endpoints (d.outside u))[k]? := by
      have he : (endpoints (d.first u)).length = offset := d.first_endpoint_length u t
      have hle : (endpoints (d.first u)).length ≤ offset + k := by omega
      rw [hvalues, d.endpoints_join, List.getElem?_append_right hle, he, Nat.add_sub_cancel_left]
    have hr : col t = some (endpoints (d.outside t))[k] := by
      rw [hvalues', List.getElem?_eq_getElem hk]
    have hb := d.outside_endpoint_bounds t (List.getElem_mem hk)
    have hmem : col ∈ post := by
      rcases List.mem_append.mp hcol with hcPre | hcAfter
      · have hz := (aligned_position_in_box hpre hcPre hr).2
        have hroot := (d.validFirst t).1 (d.root t) (by simp)
        have hlt : d.opens t < d.closes t := hroot.2.1
        dsimp only [shiftDown] at hz
        omega
      · rcases List.mem_append.mp hcAfter with hcBlock | hc
        · exact (not_lt_of_ge (aligned_position_in_box hblock hcBlock hr).2 hb).elim
        · exact hc
    exact ⟨col, hmem, hvalues'⟩

/-- Concatenation with an exterior prefix combines the corresponding anchor columns. -/
theorem FirstRootDecomposition.join_anchors {r : ℕ} {n : Positions r}
    {folds : Fin r → List Arc} (d : FirstRootDecomposition n folds)
    (pre block post : List (Column r))
    (hf : AnchorsPresent d.first block) (ho : AnchorsPresent d.outside post) :
    AnchorsPresent folds (pre ++ (block ++ post)) := by
  intro t k hk
  let offset := (endpoints (d.first t)).length
  by_cases he : k < offset
  · obtain ⟨col, hc, hvalues⟩ := hf t k he
    refine ⟨col, List.mem_append_right _ (List.mem_append_left _ hc), fun u => ?_⟩
    have hku : k < (endpoints (d.first u)).length := d.first_endpoint_length t u ▸ he
    rw [hvalues, d.endpoints_join, List.getElem?_append_left hku]
  · have hle : offset ≤ k := by omega
    have hh : k - offset < (endpoints (d.outside t)).length := by
      rw [d.endpoints_join, List.length_append] at hk
      omega
    obtain ⟨col, hc, hvalues⟩ := ho t (k - offset) hh
    refine ⟨col, List.mem_append_right _ (List.mem_append_right _ hc), fun u => ?_⟩
    have hu : (endpoints (d.first u)).length = offset := d.first_endpoint_length u t
    have hku : (endpoints (d.first u)).length ≤ k := hu.symm ▸ hle
    rw [hvalues, d.endpoints_join, List.getElem?_append_right hku, hu]

private theorem validFold_suffix {n : ℕ} {f tail : List Arc}
    (hf : validFold n f) (hs : ∃ front, f = front ++ tail) : validFold n tail := by
  obtain ⟨front, rfl⟩ := hs
  exact ⟨fun p hp => hf.1 p (List.mem_append_right _ hp), (List.pairwise_append.mp hf.2).2.1⟩

private theorem hidden_endpoints_internal {f : List Arc} {p u : Arc} {path tail : List Arc}
    (h : HiddenChain f p u path) (ht : ∀ q, q ∈ tail ↔ q ∈ f ∧ inside q u) :
    ∀ e ∈ endpoints tail, p.left < e ∧ e < p.right := by
  intro e he
  obtain ⟨q, hq, hside⟩ := mem_endpoints_iff.mp he
  have hqu := ((ht q).1 (mem_marked.mp hq).1).2
  have hqp : inside q p := by
    rcases unaryPath_nested h.toUnaryPath with hh | hh
    · rwa [hh] at hqu
    · exact inside_trans hqu hh
  rcases hside with rfl | rfl
  · exact ⟨hqp.1, hqp.2.1.trans hqp.2.2⟩
  · exact ⟨hqp.1.trans hqp.2.1, hqp.2.2⟩

/-- The marked endpoints below a hidden chain lie between its outer anchors. -/
theorem endpoints_hidden_chain {n : ℕ} {f : List Arc} {p u : Arc} {path tail : List Arc}
    (hf : validFold n f) (h : HiddenChain f p u path)
    (he : f = (p :: path) ++ tail) (ht : ∀ q, q ∈ tail ↔ q ∈ f ∧ inside q u) :
    endpoints f = p.left :: (endpoints tail ++ [p.right]) := by
  let raw (f : List Arc) := (marked f).flatMap (fun q => [q.left, q.right])
  have hmark := marked_hidden_chain hf h he ht
  have hraw : raw f = p.left :: p.right :: raw tail := by simp [raw, hmark]
  have hperm (f : List Arc) : (endpoints f).Perm (raw f) := List.mergeSort_perm _ _
  have hperm' : (endpoints f).Perm (p.left :: (endpoints tail ++ [p.right])) := by
    apply (hperm f).trans
    rw [hraw]
    apply List.Perm.cons
    exact (((hperm tail).symm).cons p.right).trans
      (List.perm_append_singleton p.right (endpoints tail)).symm
  have hs := hidden_endpoints_internal h ht
  have hp := (hf.1 p (by rw [he]; simp)).2.1
  have hsorted : (endpoints f).Pairwise (· ≤ ·) := (endpoints_sorted hf).imp fun h => h.le
  apply hperm'.eq_of_pairwise' (r := fun a b : ℕ => a ≤ b) hsorted
  apply List.pairwise_cons.mpr
  constructor
  · intro e hmem
    rcases List.mem_append.mp hmem with hmem | hmem
    · exact (hs e hmem).1.le
    · obtain rfl := List.mem_singleton.mp hmem
      exact hp.le
  · apply List.pairwise_append.mpr
    refine ⟨(endpoints_sorted (validFold_suffix hf ⟨p :: path, he⟩)).imp (fun h => h.le),
      by simp, ?_⟩
    intro a ha b hb
    obtain rfl := List.mem_singleton.mp hb
    exact (hs a ha).2.le

/-- Removing the outer marked pair subtracts one from each remaining endpoint rank. -/
theorem shape_hidden_chain {n : ℕ} {f : List Arc} {p u : Arc} {path tail : List Arc}
    (hf : validFold n f) (h : HiddenChain f p u path)
    (he : f = (p :: path) ++ tail) (ht : ∀ q, q ∈ tail ↔ q ∈ f ∧ inside q u) :
    shape f = (0, (endpoints tail).length + 1) :: (shape tail).map (offsetRanks 1) := by
  have hmark := marked_hidden_chain hf h he ht
  have hends := endpoints_hidden_chain hf h he ht
  have hs := hidden_endpoints_internal h ht
  have hp := (hf.1 p (by rw [he]; simp)).2.1
  have hleft : ((endpoints f).filter (fun a => decide (a < p.left))).length = 0 := by
    have hnil : (endpoints tail).filter (fun a => decide (a < p.left)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro a ha
      simpa using (not_lt_of_ge (hs a ha).1.le)
    simp [hends, List.filter_append, hnil, hp.le]
  have hright : ((endpoints f).filter (fun a => decide (a < p.right))).length =
      (endpoints tail).length + 1 := by
    have hall : (endpoints tail).filter (fun a => decide (a < p.right)) = endpoints tail := by
      apply List.filter_eq_self.mpr
      intro a ha
      simpa using (hs a ha).2
    simp [hends, List.filter_append, hall, hp]
  have hmid (e : ℕ) (he : e ∈ endpoints tail) :
      ((endpoints f).filter (fun a => decide (a < e))).length =
        1 + ((endpoints tail).filter (fun a => decide (a < e))).length := by
    simp [hends, List.filter_append, (hs e he).1, (hs e he).2.le, Nat.add_comm]
  unfold shape
  rw [hmark, List.map_cons, hleft, hright, List.map_map]
  congr 1
  apply List.map_congr_left
  intro q hq
  obtain ⟨hl, hr⟩ := endpoint_mem_of_marked hq
  rw [hmid q.left hl, hmid q.right hr]
  rfl

private theorem UnaryPath.members_inside {p u : Arc} {path : List Arc} (h : UnaryPath p u path) :
    ∀ q ∈ path, inside q p := by
  induction h with
  | stop => simp
  | step hc _ ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hc
    · exact inside_trans (ih q hq) hc

private theorem children_of_sole_root {p c : Arc} {rest : List Arc}
    (hc : inside c p) (hr : ∀ q ∈ rest, inside q c) :
    children (p :: c :: rest) p = [c] := by
  classical
  let f := p :: c :: rest
  have one : directChild f p c := by
    refine ⟨by simp [f], hc, ?_⟩
    rintro ⟨q, hq, hqc, hqp⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact (lt_irrefl _) hqp.1
    · rcases List.mem_cons.mp hq with rfl | hq
      · exact (lt_irrefl _) hqc.1
      · exact lt_asymm (hr q hq).1 hqc.1
  have none : rest.filter (fun q => decide (directChild f p q)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro q hq h
    exact (of_decide_eq_true h).2.2 ⟨c, by simp [f], hr q hq, hc⟩
  have hp : ¬ directChild f p p := fun h => (lt_irrefl _) h.2.1.1
  change children f p = [c]
  unfold children
  change (p :: c :: rest).filter (fun q => decide (directChild f p q)) = [c]
  simp only [List.filter_cons, hp, one, decide_false, decide_true, Bool.false_eq_true, ite_false,
    ite_true, none]

private theorem HiddenChain.transfer {f g : List Arc} {p u : Arc} {path : List Arc}
    (h : HiddenChain f p u path) (he : ∀ a ∈ p :: path, children f a = children g a) :
    HiddenChain g p u path := by
  induction h with
  | stop p h =>
    exact .stop p (he p (by simp) ▸ h)
  | @step p c u rest h _ ih =>
    exact .step (he p (List.mem_cons_self) ▸ h) (ih (fun a ha => he a (List.mem_cons_of_mem _ ha)))

/-- A chosen unary path can be wrapped around any valid nonunary terminal subtree. -/
theorem realize_unary_path {n : ℕ} {p u : Arc} {path tail : List Arc}
    (h : UnaryPath p u path) (hp : validArc n p) (ht : validFold n tail)
    (hi : ∀ q ∈ tail, inside q u) (hEnd : (children (u :: tail) u).length ≠ 1) :
    validFold n ((p :: path) ++ tail) ∧ HiddenChain ((p :: path) ++ tail) p u path := by
  induction h with
  | stop p =>
    have hf : validFold n (p :: tail) := by
      simpa using first_root_join (outer := []) hp ht (by simp [validFold]) hi (by simp)
    exact ⟨hf, .stop p hEnd⟩
  | @step p c u rest hc hrest ih =>
    obtain ⟨hv, hchain⟩ := ih (valid_inside hc hp) hi hEnd
    have hall (q : Arc) (hq : q ∈ rest ++ tail) : inside q c := by
      rcases List.mem_append.mp hq with hq | hq
      · exact hrest.members_inside q hq
      · have hqu := hi q hq
        rcases unaryPath_nested hrest with h | h
        · rwa [h] at hqu
        · exact inside_trans hqu h
    have hstrict (q : Arc) (hq : q ∈ (c :: rest) ++ tail) : inside q p := by
      rw [List.cons_append] at hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hc
      · exact inside_trans (hall q hq) hc
    have hf : validFold n (p :: ((c :: rest) ++ tail)) := by
      simpa using first_root_join (outer := []) hp hv (by simp [validFold]) hstrict (by simp)
    have hsole : children (p :: c :: (rest ++ tail)) p = [c] := children_of_sole_root hc hall
    have hmove : HiddenChain (p :: c :: (rest ++ tail)) c u rest := by
      apply hchain.transfer
      intro a ha
      have hs := hstrict a (List.mem_append_left _ ha)
      have hn (q : Arc) (hq : q ∈ [p]) : ¬ inside q a := by
        have he := List.mem_singleton.mp hq
        subst q
        intro ha'
        exact lt_asymm hs.1 ha'.1
      exact (children_ignore_prefix (f := [p]) (g := (c :: rest) ++ tail) hn).symm
    exact ⟨hf, .step hsole hmove⟩

/-- The chain cost excludes the loop closed by the final pair. -/
def unaryPathEnergy {r : ℕ} (m : Model r) (t : Fin r) (p : Arc) : List Arc → Cost
  | [] => 0
  | c :: rest => m.unary t p c + unaryPathEnergy m t c rest

private theorem hidden_chain_prefix_energy {r : ℕ} (m : Model r) (t : Fin r)
    {f : List Arc} {p u : Arc} {path : List Arc} (h : HiddenChain f p u path) :
    ((p :: path).map (loopEnergy m t f)).sum =
      unaryPathEnergy m t p path + loopEnergy m t f u := by
  induction h with
  | stop => simp [unaryPathEnergy]
  | @step p c u rest hc _ ih =>
    change loopEnergy m t f p + ((c :: rest).map (loopEnergy m t f)).sum = _
    rw [ih]
    simp only [loopEnergy, hc, unaryPathEnergy, add_assoc]

/-- A component's chain, terminal loop, and remaining descendant arcs contribute once each. -/
theorem hidden_chain_fold_energy {r : ℕ} (m : Model r) (t : Fin r)
    {f : List Arc} {p u : Arc} {path tail : List Arc} (h : HiddenChain f p u path)
    (he : f = (p :: path) ++ tail) (ht : ∀ q ∈ tail, inside q u) :
    foldEnergy m t f = unaryPathEnergy m t p path + loopEnergy m t f u + foldEnergy m t tail := by
  have hcost : tail.map (loopEnergy m t f) = tail.map (loopEnergy m t tail) := by
    apply List.map_congr_left
    intro q hq
    have hignore := h.prefix_not_inside (ht q hq)
    have he' : children f q = children tail q :=
      (congrArg (fun xs => children xs q) he).trans (children_ignore_prefix hignore)
    unfold loopEnergy
    rw [he']
  calc
    foldEnergy m t f = (((p :: path) ++ tail).map (loopEnergy m t f)).sum := by
      exact congrArg (fun xs => (xs.map (loopEnergy m t f)).sum) he
    _ = _ := by rw [List.map_append, List.sum_append, hidden_chain_prefix_energy m t h, hcost]; rfl

/-- The unary table recurrence minimizes over actual chains. -/
theorem chain_table_correct {r : ℕ} (m : Model r) (v : Tables r)
    (hv : ∀ t P U, validArc (m.length t) P → nestedIn U P →
      least (chainChoices m v t P U) (v.chain t P U))
    (t : Fin r) (p u : Arc) (hp : validArc (m.length t) p) (hu : nestedIn u p) :
    least {z | ∃ path, UnaryPath p u path ∧ z = unaryPathEnergy m t p path} (v.chain t p u) := by
  induction hw : p.right - p.left using Nat.strong_induction_on generalizing p with
  | ind w ih =>
    have hrec := hv t p u hp hu
    have next {c : Arc} (hc : inside c p) (huc : nestedIn u c) :=
      ih (c.right - c.left) (by obtain ⟨hl, hr, hr'⟩ := hc; omega)
        c (valid_inside hc hp) huc rfl
    constructor
    · rcases Set.mem_insert_iff.mp hrec.1 with htop | hstep
      · exact Set.mem_insert_iff.mpr (.inl htop)
      · rcases hstep with ⟨rfl, hz⟩ | ⟨c, hc, huc, hz⟩
        · exact Set.mem_insert_iff.mpr (.inr ⟨[], .stop u, hz⟩)
        · rcases Set.mem_insert_iff.mp (next hc huc).1 with htop | ⟨rest, hr, he⟩
          · exact Set.mem_insert_iff.mpr (.inl (by simp [hz, htop]))
          · exact Set.mem_insert_iff.mpr
              (.inr ⟨c :: rest, .step hc hr, by simpa [unaryPathEnergy, he] using hz⟩)
    · intro z hz
      rcases Set.mem_insert_iff.mp hz with rfl | ⟨path, hpath, rfl⟩
      · exact le_top
      cases hpath with
      | stop => exact hrec.2 (Set.mem_insert_of_mem _ (.inl ⟨rfl, rfl⟩))
      | @step p c u rest hc hr =>
        have hpref : m.unary t p c + v.chain t c u ∈ chainChoices m v t p u :=
          .inr ⟨c, hc, unaryPath_nested hr, rfl⟩
        have htail := (next hc (unaryPath_nested hr)).2 (Set.mem_insert_of_mem _
          ⟨rest, hr, rfl⟩)
        apply (hrec.2 (Set.mem_insert_of_mem _ hpref)).trans
        simpa only [unaryPathEnergy, add_comm] using (add_le_add_left htail (m.unary t p c))

/-- The terminal table minimizes over unary chains and the final hairpin. -/
theorem terminal_table_correct {r : ℕ} (m : Model r) (v : Tables r)
    (hc : ∀ t p u, validArc (m.length t) p → nestedIn u p →
      least (chainChoices m v t p u) (v.chain t p u))
    (hh : ∀ t p, validArc (m.length t) p → least (terminalChoices m v t p) (v.hairpin t p))
    (t : Fin r) (p : Arc) (hp : validArc (m.length t) p) :
    least {z | ∃ u path, UnaryPath p u path ∧ z = unaryPathEnergy m t p path + m.hairpin t u}
      (v.hairpin t p) := by
  have hrec := hh t p hp
  have hchain (u : Arc) (hu : nestedIn u p) := chain_table_correct m v hc t p u hp hu
  constructor
  · rcases Set.mem_insert_iff.mp hrec.1 with htop | ⟨u, hu, hz⟩
    · exact Set.mem_insert_iff.mpr (.inl htop)
    · rcases Set.mem_insert_iff.mp (hchain u hu).1 with htop | ⟨path, hui, he⟩
      · exact Set.mem_insert_iff.mpr (.inl (by simp [hz, htop]))
      · exact Set.mem_insert_iff.mpr (.inr ⟨u, path, hui, by simpa [he] using hz⟩)
  · intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | ⟨u, path, hu, rfl⟩
    · exact le_top
    · have hn := unaryPath_nested hu
      have hchoice : v.chain t p u + m.hairpin t u ∈ terminalChoices m v t p := ⟨u, hn, rfl⟩
      have htail := (hchain u hn).2 (Set.mem_insert_of_mem _ ⟨path, hu, rfl⟩)
      exact (hrec.2 (Set.mem_insert_of_mem _ hchoice)).trans (add_le_add_left htail _)

/-- The wrapper table minimizes chain and multiloop flank costs over valid endpoints. -/
theorem wrapper_table_correct {r : ℕ} (m : Model r) (v : Tables r)
    (hc : ∀ t p u, validArc (m.length t) p → nestedIn u p →
      least (chainChoices m v t p u) (v.chain t p u))
    (hw : ∀ t p i j, validArc (m.length t) p → p.left < i → i ≤ j → j < p.right →
      least (wrapperChoices m v t p i j) (v.wrapper t p i j))
    (t : Fin r) (p : Arc) (i j : ℕ) (hp : validArc (m.length t) p)
    (hi : p.left < i) (hij : i ≤ j) (hj : j < p.right) :
    least {z | ∃ u path, UnaryPath p u path ∧ u.left < i ∧ j < u.right ∧
      z = unaryPathEnergy m t p path + m.initiation t u +
        m.gapCharge t (u.left + 1) (i - 1) + m.gapCharge t (j + 1) (u.right - 1)}
      (v.wrapper t p i j) := by
  have hrec := hw t p i j hp hi hij hj
  have hchain (u : Arc) (hu : nestedIn u p) := chain_table_correct m v hc t p u hp hu
  constructor
  · rcases Set.mem_insert_iff.mp hrec.1 with htop | ⟨u, hu, hlu, hru, hz⟩
    · exact Set.mem_insert_iff.mpr (.inl htop)
    · rcases Set.mem_insert_iff.mp (hchain u hu).1 with htop | ⟨path, hui, he⟩
      · exact Set.mem_insert_iff.mpr (.inl (by simp [hz, htop]))
      · exact Set.mem_insert_iff.mpr (.inr ⟨u, path, hui, hlu, hru, by simpa [he] using hz⟩)
  · intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | ⟨u, path, hu, hlu, hru, rfl⟩
    · exact le_top
    · have hn := unaryPath_nested hu
      have hchoice : v.chain t p u + m.initiation t u +
          m.gapCharge t (u.left + 1) (i - 1) + m.gapCharge t (j + 1) (u.right - 1)
          ∈ wrapperChoices m v t p i j := ⟨u, hn, hlu, hru, rfl⟩
      have htail := (hchain u hn).2 (Set.mem_insert_of_mem _ ⟨path, hu, rfl⟩)
      exact (hrec.2 (Set.mem_insert_of_mem _ hchoice)).trans
        (add_le_add_left (add_le_add_left (add_le_add_left htail _) _) _)

private theorem least_of_finite (choices : Set Cost) (h : choices.Finite) :
    ∃ value, least choices value := by
  let vals := (h.insert ⊤).toFinset
  have htop : ⊤ ∈ vals := (h.insert ⊤).mem_toFinset.2 (Set.mem_insert _ _)
  have hne : vals.Nonempty := ⟨⊤, htop⟩
  refine ⟨vals.min' hne, (h.insert ⊤).mem_toFinset.1 (Finset.min'_mem _ _), ?_⟩
  intro z hz
  exact Finset.min'_le _ _ ((h.insert ⊤).mem_toFinset.2 hz)

private theorem ranked_table {Index : Type} (rank : Index → ℕ) (valid : Index → Prop)
    (choices : (Index → Cost) → Index → Set Cost)
    (hfinite : ∀ vals i, valid i → (choices vals i).Finite)
    (hdepends : ∀ x y i, valid i →
      (∀ j, valid j → rank j < rank i → x j = y j) → choices x i = choices y i) :
    ∃ vals, ∀ i, valid i → least (choices vals i) (vals i) := by
  classical
  let wf : WellFounded (fun j i => rank j < rank i) := (measure rank).wf
  let step (i : Index) (smaller : ∀ j, rank j < rank i → Cost) : Cost :=
    if hv : valid i then
      (least_of_finite _ (hfinite (fun j =>
        if h : rank j < rank i then smaller j h else ⊤) i hv)).choose
    else ⊤
  let vals : Index → Cost := wf.fix step
  refine ⟨vals, fun i hv => ?_⟩
  let known : Index → Cost := fun j => if rank j < rank i then vals j else ⊤
  have hchoice : choices known i = choices vals i := by
    apply hdepends known vals i hv
    intro j _ hj
    simp [known, hj]
  have hfix : vals i = step i (fun j _ => vals j) := wf.fix_eq step i
  rw [← hchoice, hfix]
  unfold step
  rw [dite_eq_left hv]
  exact (least_of_finite _ (hfinite known i hv)).choose_spec

/-- Valid edit boxes admit a table that satisfies the column recurrence. -/
theorem edit_table_exists {r : ℕ} (m : Model r) (seed : Tables r) :
    ∃ d : Positions r → Positions r → Cost,
      ∀ a b, validBox m a b → least (editChoices m {seed with D := d} a b) (d a b) := by
  let E (vals : Positions r × Positions r → Cost) (ab : Positions r × Positions r) :=
    editChoices m {seed with D := fun a b => vals (a, b)} ab.1 ab.2
  have hfinite (vals : Positions r × Positions r → Cost) (ab : Positions r × Positions r)
      (_ : validBox m ab.1 ab.2) : (E vals ab).Finite := by
    let candidate (move : Fin r → Bool) :=
      columnValue m (moveColumn ab.1 move) + vals (advance ab.1 move, ab.2)
    apply ((Set.finite_range candidate).insert 0).subset
    rintro z (⟨_, rfl⟩ | ⟨move, _, _, rfl⟩)
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨move, rfl⟩
  have hdepends (x y : Positions r × Positions r → Cost) (ab : Positions r × Positions r)
      (hv : validBox m ab.1 ab.2) (ha : ∀ j : Positions r × Positions r, validBox m j.1 j.2 →
        width j.1 j.2 < width ab.1 ab.2 → x j = y j) : E x ab = E y ab := by
    ext z
    have hcancel (move : Fin r → Bool) (hmove : ∃ t, move t = true)
        (hm : ∀ t, move t = true → ab.1 t ≤ ab.2 t) :
        x (advance ab.1 move, ab.2) = y (advance ab.1 move, ab.2) :=
      ha _ (valid_advance hv hm) (width_advance hm hmove)
    constructor
    · rintro (hz | ⟨move, hmove, hm, hz⟩)
      · exact .inl hz
      · change z = columnValue m (moveColumn ab.1 move) + x (advance ab.1 move, ab.2) at hz
        rw [hcancel move hmove hm] at hz
        exact .inr ⟨move, hmove, hm, hz⟩
    · rintro (hz | ⟨move, hmove, hm, hz⟩)
      · exact .inl hz
      · change z = columnValue m (moveColumn ab.1 move) + y (advance ab.1 move, ab.2) at hz
        rw [← hcancel move hmove hm] at hz
        exact .inr ⟨move, hmove, hm, hz⟩
  obtain ⟨vals, hvals⟩ :=
    ranked_table (fun ab => width ab.1 ab.2) (fun ab => validBox m ab.1 ab.2) E hfinite hdepends
  exact ⟨fun a b => vals (a, b), fun a b hab => hvals (a, b) hab⟩

private def boundedArcs (n : ℕ) : Set Arc := {p | p.left ≤ n ∧ p.right ≤ n}

private theorem boundedArcs_finite (n : ℕ) : (boundedArcs n).Finite := by
  let make (ends : Fin (n + 1) × Fin (n + 1)) : Arc := ⟨ends.1, ends.2⟩
  apply (Set.finite_range make).subset
  rintro ⟨l, r⟩ ⟨hl, hr⟩
  exact ⟨(⟨l, Nat.lt_succ_of_le hl⟩, ⟨r, Nat.lt_succ_of_le hr⟩), rfl⟩

private theorem inside_bounded {c p : Arc} (hc : inside c p) : c ∈ boundedArcs p.right :=
  ⟨hc.2.1.le.trans hc.2.2.le, hc.2.2.le⟩

/-- Valid nested pairs admit a table that satisfies the unary chain recurrence. -/
theorem chain_table_exists {r : ℕ} (m : Model r) (seed : Tables r) :
    ∃ c : Fin r → Arc → Arc → Cost,
      ∀ t p u, validArc (m.length t) p → nestedIn u p →
        least (chainChoices m {seed with chain := c} t p u) (c t p u) := by
  let Index := Fin r × Arc × Arc
  let valid (i : Index) := validArc (m.length i.1) i.2.1 ∧ nestedIn i.2.2 i.2.1
  let rank (i : Index) := i.2.1.right - i.2.1.left
  let C (vals : Index → Cost) (i : Index) :=
    chainChoices m {seed with chain := fun t p u => vals (t, p, u)} i.1 i.2.1 i.2.2
  have hfinite (vals : Index → Cost) (i : Index) (_ : valid i) : (C vals i).Finite := by
    let candidate (c : Arc) := m.unary i.1 i.2.1 c + vals (i.1, c, i.2.2)
    apply (((boundedArcs_finite i.2.1.right).image candidate).insert 0).subset
    rintro z (⟨_, rfl⟩ | ⟨c, hc, _, rfl⟩)
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨c, inside_bounded hc, rfl⟩
  have hdepends (x y : Index → Cost) (i : Index) (hi : valid i)
      (ha : ∀ j : Index, valid j → rank j < rank i → x j = y j) : C x i = C y i := by
    ext z
    have hcancel (c : Arc) (hc : inside c i.2.1) (huc : nestedIn i.2.2 c) :
        x (i.1, c, i.2.2) = y (i.1, c, i.2.2) := by
      apply ha (i.1, c, i.2.2) ⟨valid_inside hc hi.1, huc⟩
      have ⟨hl, hm, hr⟩ := hc
      change c.right - c.left < i.2.1.right - i.2.1.left
      omega
    constructor
    · rintro (hz | ⟨c, hc, huc, hz⟩)
      · exact .inl hz
      · change z = m.unary i.1 i.2.1 c + x (i.1, c, i.2.2) at hz
        rw [hcancel c hc huc] at hz
        exact .inr ⟨c, hc, huc, hz⟩
    · rintro (hz | ⟨c, hc, huc, hz⟩)
      · exact .inl hz
      · change z = m.unary i.1 i.2.1 c + y (i.1, c, i.2.2) at hz
        rw [← hcancel c hc huc] at hz
        exact .inr ⟨c, hc, huc, hz⟩
  obtain ⟨vals, hvals⟩ := ranked_table rank valid C hfinite hdepends
  exact ⟨fun t p u => vals (t, p, u), fun t p u hp hu => hvals (t, p, u) ⟨hp, hu⟩⟩

private theorem nested_bounded {u p : Arc} {n : ℕ}
    (hp : validArc n p) (h : nestedIn u p) : u ∈ boundedArcs p.right := by
  rcases h with rfl | hi
  · exact ⟨hp.2.1.le, le_rfl⟩
  · exact inside_bounded hi

private theorem terminal_finite {r : ℕ} (m : Model r) (v : Tables r) (t : Fin r) (p : Arc)
    (hp : validArc (m.length t) p) : (terminalChoices m v t p).Finite := by
  let candidate (u : Arc) := v.chain t p u + m.hairpin t u
  apply ((boundedArcs_finite p.right).image candidate).subset
  rintro z ⟨u, hu, rfl⟩
  exact ⟨u, nested_bounded hp hu, rfl⟩

private theorem wrapper_finite {r : ℕ} (m : Model r) (v : Tables r) (t : Fin r)
    (p : Arc) (i j : ℕ) (hp : validArc (m.length t) p) :
    (wrapperChoices m v t p i j).Finite := by
  let candidate (u : Arc) := v.chain t p u + m.initiation t u +
    m.gapCharge t (u.left + 1) (i - 1) + m.gapCharge t (j + 1) (u.right - 1)
  apply ((boundedArcs_finite p.right).image candidate).subset
  rintro z ⟨u, hu, _, _, rfl⟩
  exact ⟨u, nested_bounded hp hu, rfl⟩

private def boundedPositions (r n : ℕ) : Set (Positions r) := {a | ∀ t, a t ≤ n}

private theorem boundedPositions_finite (r n : ℕ) : (boundedPositions r n).Finite := by
  let make (a : Fin r → Fin (n + 1)) : Positions r := fun t => a t
  apply (Set.finite_range make).subset
  intro a ha
  exact ⟨fun t => ⟨a t, Nat.lt_succ_of_le (ha t)⟩, rfl⟩

private theorem length_le_total {r : ℕ} (m : Model r) (t : Fin r) :
    m.length t ≤ ∑ u, m.length u :=
  Finset.single_le_sum (fun u _ => Nat.zero_le (m.length u)) (Finset.mem_univ t)

private theorem arcBox_narrower {r : ℕ} {m : Model r} {a b c d : Positions r}
    (hv : arcBox m a b) (hi : ∀ t, a t ≤ c t ∧ c t < d t ∧ d t ≤ b t) :
    arcBox m c d := by
  intro t
  exact ⟨(hv t).1.trans (hi t).1, (hi t).2.1, (hi t).2.2.trans (hv t).2.2⟩

private theorem width_narrower {r : ℕ} {a b c d : Positions r}
    (hi : ∀ t, a t ≤ c t ∧ c t < d t ∧ d t ≤ b t)
    (hs : ∃ t, a t < c t ∨ d t < b t) :
    width c d < width a b := by
  unfold width
  apply Finset.sum_lt_sum
  · intro t _
    obtain ⟨h₁, h₂, h₃⟩ := hi t
    omega
  · obtain ⟨t, ht⟩ := hs
    obtain ⟨h₁, h₂, h₃⟩ := hi t
    exact ⟨t, Finset.mem_univ _, by omega⟩

private inductive JointKind where
  | g1 | g2 | fold

private structure JointIndex (r : ℕ) where
  kind : JointKind
  left : Positions r
  right : Positions r

private def jointRank {r : ℕ} (i : JointIndex r) : ℕ :=
  2 * width i.left i.right + (match i.kind with | .g1 => 1 | _ => 0)

private def jointTables {r : ℕ} (v : Tables r) (x : JointIndex r → Cost) : Tables r :=
  { v with
    G1 := fun a b => x ⟨.g1, a, b⟩
    G2 := fun a b => x ⟨.g2, a, b⟩
    F := fun a b => x ⟨.fold, a, b⟩ }

private def jointChoices {r : ℕ} (m : Model r) (v : Tables r)
    (x : JointIndex r → Cost) (i : JointIndex r) : Set Cost :=
  let v' := jointTables v x
  match i.kind with
  | .g1 => {childWeight m v' i.left i.right, v'.G2 i.left i.right}
  | .g2 => groupChoices m v' i.left i.right
  | .fold => foldChoices m v' i.left i.right

private theorem jointChoices_finite {r : ℕ} (m : Model r) (v : Tables r)
    (x : JointIndex r → Cost) (i : JointIndex r) (hi : arcBox m i.left i.right) :
    (jointChoices m v x i).Finite := by
  let n := ∑ t, m.length t
  let S := boundedPositions r n
  have hS : S.Finite := boundedPositions_finite r n
  have hr (t : Fin r) : i.right t ≤ n := (hi t).2.2.trans (length_le_total m t)
  let v' := jointTables v x
  cases hk : i.kind with
  | g1 =>
    simp only [jointChoices, hk]
    exact (Set.finite_singleton _).insert _
  | g2 =>
    let f (ends : Positions r × Positions r) :=
      v'.G1 i.left ends.1 + v'.D (shiftUp ends.1) (shiftDown ends.2) +
      (∑ t, m.gapCharge t (ends.1 t + 1) (ends.2 t - 1)) + childWeight m v' ends.2 i.right
    have hfinite := (hS.prod hS).image f
    apply hfinite.subset
    simp only [jointChoices, hk]
    rintro z ⟨a, b, hab, rfl⟩
    exact ⟨(a, b), ⟨fun t => (hab t).2.1.le.trans ((hab t).2.2.le.trans (hr t)),
                    fun t => (hab t).2.2.le.trans (hr t)⟩, rfl⟩
  | fold =>
    let f (ends : Positions r × Positions r) :=
      anchorValue m i.left + anchorValue m i.right + v'.G2 ends.1 ends.2 +
        v'.D (shiftUp i.left) (shiftDown ends.1) + v'.D (shiftUp ends.2) (shiftDown i.right) +
        ∑ t, v'.wrapper t ⟨i.left t, i.right t⟩ (ends.1 t) (ends.2 t)
    have hfinite := ((hS.prod hS).image f).insert (anchorValue m i.left + anchorValue m i.right +
      (∑ t, v'.hairpin t ⟨i.left t, i.right t⟩) + v'.D (shiftUp i.left) (shiftDown i.right))
    apply hfinite.subset
    simp only [jointChoices, hk, foldChoices]
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | ⟨a, b, hab, rfl⟩
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨(a, b),
        ⟨fun t => (hab t).2.1.le.trans ((hab t).2.2.le.trans (hr t)),
         fun t => (hab t).2.2.le.trans (hr t)⟩, rfl⟩

private theorem jointRank_narrower {r : ℕ} {i j : JointIndex r}
    (h : width i.left i.right < width j.left j.right) : jointRank i < jointRank j := by
  let slot : JointKind → ℕ := fun k => match k with | .g1 => 1 | _ => 0
  have hs : slot i.kind ≤ 1 := by cases i.kind <;> decide
  change 2 * width i.left i.right + slot i.kind < 2 * width j.left j.right + slot j.kind
  omega

private theorem jointChoices_depends {r : ℕ} (row : Fin r) (m : Model r) (v : Tables r)
    (x y : JointIndex r → Cost) (idx : JointIndex r) (hi : arcBox m idx.left idx.right)
    (ha : ∀ j, arcBox m j.left j.right → jointRank j < jointRank idx → x j = y j) :
    jointChoices m v x idx = jointChoices m v y idx := by
  rcases idx with ⟨kind, a, b⟩
  let vx := jointTables v x
  let vy := jointTables v y
  have hsmall (k : JointKind) (c d : Positions r)
      (hn : ∀ t, a t ≤ c t ∧ c t < d t ∧ d t ≤ b t)
      (hs : ∀ t, a t < c t ∨ d t < b t) : x ⟨k, c, d⟩ = y ⟨k, c, d⟩ :=
    ha ⟨k, c, d⟩ (arcBox_narrower hi hn)
      (jointRank_narrower (width_narrower hn ⟨row, hs row⟩))
  cases kind with
  | g1 =>
    have hf : vx.F a b = vy.F a b := ha ⟨.fold, a, b⟩ hi (by simp [jointRank])
    have hg : vx.G2 a b = vy.G2 a b := ha ⟨.g2, a, b⟩ hi (by simp [jointRank])
    change ({childWeight m vx a b, vx.G2 a b} : Set Cost) = {childWeight m vy a b, vy.G2 a b}
    unfold childWeight
    rw [hf, hg]
  | g2 =>
    change groupChoices m vx a b = groupChoices m vy a b
    ext z
    simp only [groupChoices, Set.mem_ofPred_eq]
    refine exists_congr (fun c => exists_congr (fun d => and_congr_right (fun h => ?_)))
    have hg : vx.G1 a c = vy.G1 a c := by
      apply hsmall .g1 a c
      · exact fun t => ⟨le_rfl, (h t).1, ((h t).2.1.trans (h t).2.2).le⟩
      · exact fun t => .inr ((h t).2.1.trans (h t).2.2)
    have hf : vx.F d b = vy.F d b := by
      apply hsmall .fold d b
      · exact fun t => ⟨((h t).1.trans (h t).2.1).le, (h t).2.2, le_rfl⟩
      · exact fun t => .inl ((h t).1.trans (h t).2.1)
    unfold childWeight
    rw [hg, hf]
    rfl
  | fold =>
    change foldChoices m vx a b = foldChoices m vy a b
    unfold foldChoices
    congr 1
    ext z
    simp only [Set.mem_ofPred_eq]
    refine exists_congr (fun c => exists_congr (fun d => and_congr_right (fun h => ?_)))
    have hg : vx.G2 c d = vy.G2 c d := by
      apply hsmall .g2 c d
      · exact fun t => ⟨(h t).1.le, (h t).2.1, (h t).2.2.le⟩
      · exact fun t => .inl (h t).1
    rw [hg]
    rfl

private theorem joint_tables_exist {r : ℕ} (row : Fin r) (m : Model r) (v : Tables r) :
    ∃ x : JointIndex r → Cost, ∀ i, arcBox m i.left i.right →
      least (jointChoices m v x i) (x i) :=
  ranked_table jointRank (fun i => arcBox m i.left i.right) (jointChoices m v)
    (jointChoices_finite m v) (jointChoices_depends row m v)

private theorem exterior_choices_finite {r : ℕ} (m : Model r) (v : Tables r) (e : Positions r) :
    (exteriorChoices m v e).Finite := by
  let n := ∑ t, m.length t
  let S := boundedPositions r n
  have hS : S.Finite := boundedPositions_finite r n
  let candidate (ends : Positions r × Positions r) :=
    v.D (shiftUp e) (shiftDown ends.1) + v.F ends.1 ends.2 + v.exterior ends.2
  have hf := ((hS.prod hS).image candidate).insert (v.D (shiftUp e) m.length)
  apply hf.subset
  intro z hz
  rcases Set.mem_insert_iff.mp hz with rfl | ⟨a, b, hab, rfl⟩
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨(a, b),
      ⟨fun t => (hab t).2.1.le.trans ((hab t).2.2.trans (length_le_total m t)),
       fun t => (hab t).2.2.trans (length_le_total m t)⟩, rfl⟩

private theorem exterior_table_exists {r : ℕ} (row : Fin r) (m : Model r) (v : Tables r) :
    ∃ x : Positions r → Cost, ∀ e, (∀ t, e t ≤ m.length t) →
      least (exteriorChoices m {v with exterior := x} e) (x e) := by
  let rank (e : Positions r) : ℕ := ∑ t, (m.length t - e t)
  apply ranked_table rank (fun e => ∀ t, e t ≤ m.length t)
  · exact fun _ e _ => exterior_choices_finite _ _ _
  · intro x y e he ha
    unfold exteriorChoices
    congr 1
    ext z
    simp only [Set.mem_ofPred_eq]
    refine exists_congr (fun a => exists_congr (fun b => and_congr_right (fun h => ?_)))
    have hlt : rank b < rank e := by
      unfold rank
      apply Finset.sum_lt_sum
      · intro t _
        have h1 := (h t).1
        have h2 := (h t).2.1
        have h3 := (h t).2.2
        omega
      · refine ⟨row, Finset.mem_univ _, ?_⟩
        obtain ⟨h1, h2, h3⟩ := h row
        omega
    have hEq : x b = y b := ha b (fun t => (h t).2.2) hlt
    rw [hEq]

/-- Every optimization table in the original statement exists on its valid domain. -/
theorem recurrence_tables_exist {r : ℕ} (rows : 2 ≤ r) (m : Model r) :
    ∃ v, recurrences m v := by
  classical
  let row : Fin r := ⟨0, by omega⟩
  let seed : Tables r := ⟨fun _ _ => ⊤, fun _ _ _ => ⊤, fun _ _ => ⊤, fun _ _ _ _ => ⊤,
    fun _ _ => ⊤, fun _ _ => ⊤, fun _ _ => ⊤, fun _ => ⊤⟩
  obtain ⟨ed, hed⟩ := edit_table_exists m seed
  obtain ⟨ch, hch⟩ := chain_table_exists m seed
  let v0 := {seed with D := ed, chain := ch}
  let vh (t : Fin r) (p : Arc) : Cost :=
    if hp : validArc (m.length t) p then (least_of_finite _ (terminal_finite m v0 t p hp)).choose
    else ⊤
  let vw (t : Fin r) (p : Arc) (i j : ℕ) : Cost :=
    if hp : validArc (m.length t) p then (least_of_finite _ (wrapper_finite m v0 t p i j hp)).choose
    else ⊤
  let v1 := {v0 with hairpin := vh, wrapper := vw}
  obtain ⟨j, hj⟩ := joint_tables_exist row m v1
  let v2 := jointTables v1 j
  obtain ⟨ex, hex⟩ := exterior_table_exists row m v2
  let v := {v2 with exterior := ex}
  refine ⟨v, ?_⟩
  refine ⟨hed, hch, ?_, ?_, ?_, ?_, ?_, hex⟩
  · intro t p hp
    change least (terminalChoices m v0 t p) (vh t p)
    simpa only [vh, dite_eq_left hp] using (least_of_finite _ (terminal_finite m v0 t p hp)).choose_spec
  · intro t p i j hp _ _ _
    change least (wrapperChoices m v0 t p i j) (vw t p i j)
    simpa only [vw, dite_eq_left hp] using (least_of_finite _ (wrapper_finite m v0 t p i j hp)).choose_spec
  · exact fun i j hij => hj ⟨.g2, i, j⟩ hij
  · exact fun i j hij => hj ⟨.g1, i, j⟩ hij
  · exact fun a b hab => hj ⟨.fold, a, b⟩ hab

/-- The exterior table can always choose an alignment with empty folds. -/
theorem exterior_table_finite {r : ℕ} (m : Model r) (v : Tables r) (hv : recurrences m v)
    (e : Positions r) (he : ∀ t, e t ≤ m.length t) : v.exterior e ≠ ⊤ := by
  have hbox : validBox m (shiftUp e) m.length :=
    fun t => ⟨by simp [shiftUp], by simpa [shiftUp] using he t, le_rfl⟩
  have hD := edit_table_finite m v hv.1 _ _ hbox
  have hchoice : v.D (shiftUp e) m.length ∈ exteriorChoices m v e := Set.mem_insert _ _
  have hx := (hv.2.2.2.2.2.2.2 e he).2 (Set.mem_insert_of_mem _ hchoice)
  exact ne_of_lt (hx.trans_lt (lt_top_iff_ne_top.2 hD))

private theorem least_member_of_ne_top {choices : Set Cost} {v : Cost} (h : least choices v)
    (hf : v ≠ ⊤) : v ∈ choices := by
  rcases Set.mem_insert_iff.mp h.1 with htop | hm
  · exact (hf htop).elim
  · exact hm

/-- The original feasibility conditions in the exterior suffix after coordinate `e`. -/
structure ExteriorSolution {r : ℕ} (m : Model r) (e : Positions r)
    (folds : Fin r → List Arc) (alignment : List (Column r)) : Prop where
  valid : ∀ t, validFold (m.length t) (folds t)
  beyond : ∀ t p, p ∈ folds t → e t < p.left
  same : SameShape folds
  box : alignedBox (shiftUp e) m.length alignment
  anchors : AnchorsPresent folds alignment

def componentAlignment {r : ℕ} (a b : Positions r) (mid : List (Column r)) : List (Column r) :=
  fullColumn a :: (mid ++ [fullColumn b])

/-- The semantic problem computed by the table `F(a,b)` for a single pair of anchors. -/
structure FoldComponent {r : ℕ} (m : Model r) (a b : Positions r)
    (folds : Fin r → List Arc) (middle : List (Column r)) : Prop where
  valid : ∀ t, validFold (m.length t) (folds t)
  rooted : ∀ t, ∃ inner, folds t = ⟨a t, b t⟩ :: inner ∧
    ∀ p ∈ inner, inside p ⟨a t, b t⟩
  same : SameShape folds
  box : alignedBox (shiftUp a) (shiftDown b) middle
  anchors : AnchorsPresent folds (componentAlignment a b middle)

def editValue {r : ℕ} (m : Model r) (alignment : List (Column r)) : Cost :=
  (alignment.map (columnValue m)).sum

/-- Every populated component has an actual hidden-chain decomposition in each row. -/
structure ComponentChains {r : ℕ} (n : Positions r) (a b : Positions r)
    (folds : Fin r → List Arc) where
  last : Fin r → Arc
  path : Fin r → List Arc
  tail : Fin r → List Arc
  chain : ∀ t, HiddenChain (folds t) ⟨a t, b t⟩ (last t) (path t)
  join : ∀ t, folds t = (⟨a t, b t⟩ :: path t) ++ tail t
  remaining : ∀ t q, q ∈ tail t ↔ q ∈ folds t ∧ inside q (last t)
  validTail : ∀ t, validFold (n t) (tail t)
  sameTail : SameShape tail

theorem component_chains {r : ℕ} {m : Model r} {a b : Positions r}
    {folds : Fin r → List Arc} {middle : List (Column r)}
    (h : FoldComponent m a b folds middle) : Nonempty (ComponentChains m.length a b folds) := by
  have hn (t : Fin r) : ∃ u path tail,
      HiddenChain (folds t) ⟨a t, b t⟩ u path ∧
      folds t = (⟨a t, b t⟩ :: path) ++ tail ∧
      ∀ q, q ∈ tail ↔ q ∈ folds t ∧ inside q u := by
    obtain ⟨insideRoot, he, hinside⟩ := h.rooted t
    have hvalid : validFold (m.length t) (⟨a t, b t⟩ :: insideRoot) := he ▸ h.valid t
    have hmembers (q : Arc) : q ∈ insideRoot ↔ q ∈ folds t ∧ inside q ⟨a t, b t⟩ := by
      constructor
      · intro hq
        exact ⟨he.symm ▸ List.mem_cons_of_mem _ hq, hinside q hq⟩
      · rintro ⟨hm, hi⟩
        rw [he] at hm
        rcases List.mem_cons.mp hm with rfl | hm
        · exact (lt_irrefl _ hi.1).elim
        · exact hm
    obtain ⟨u, path, hu⟩ := hidden_chain_exists (folds t) ⟨a t, b t⟩
    obtain ⟨tail, hj, ht⟩ := hidden_chain_prefix hu hvalid hmembers
    exact ⟨u, path, tail, hu, he.trans (congrArg (List.cons ⟨a t, b t⟩) hj), ht⟩
  choose roots paths tails hchain hjoin hremaining using hn
  have ht : SameShape tails := by
    intro t u
    have hj := h.same t u
    rw [shape_hidden_chain (h.valid t) (hchain t) (hjoin t) (hremaining t),
      shape_hidden_chain (h.valid u) (hchain u) (hjoin u) (hremaining u)] at hj
    exact List.map_injective_iff.mpr (offset_rank_injective 1) (List.cons.inj hj).2
  exact ⟨⟨roots, paths, tails, hchain, hjoin, hremaining,
    fun t => validFold_suffix (h.valid t) ⟨_, hjoin t⟩, ht⟩⟩

theorem ComponentChains.tails_empty_together {r : ℕ} {n : Positions r} {a b : Positions r}
    {folds : Fin r → List Arc} (d : ComponentChains n a b folds) (row : Fin r)
    (h : d.tail row = []) : ∀ t, d.tail t = [] :=
  fun t => (shape_empty_iff (d.validTail t)).1
    ((d.sameTail t row).trans ((shape_empty_iff (d.validTail row)).2 h))

private theorem component_value_parts {r : ℕ} (m : Model r) (a b : Positions r)
    (folds : Fin r → List Arc) (middle : List (Column r)) :
    jointValue m folds (componentAlignment a b middle) =
      anchorValue m a + anchorValue m b + (∑ t, foldEnergy m t (folds t)) + editValue m middle := by
  simp only [jointValue, componentAlignment, editValue, anchorValue,
    List.map_cons, List.map_append, List.map_nil, List.sum_cons, List.sum_append, List.sum_nil, add_zero]
  ac_rfl

private theorem valid_component_interior {r : ℕ} {m : Model r} {a b : Positions r}
    (h : arcBox m a b) : validBox m (shiftUp a) (shiftDown b) := by
  intro t
  have h₁ : a t < b t := (h t).2.1
  have h₂ : b t ≤ m.length t := (h t).2.2
  simp only [shiftUp, shiftDown]
  omega

private theorem terminal_row_energy {r : ℕ} {m : Model r} {a b : Positions r}
    {folds : Fin r → List Arc} (d : ComponentChains m.length a b folds)
    (t : Fin r) (h : d.tail t = []) :
    foldEnergy m t (folds t) =
      unaryPathEnergy m t ⟨a t, b t⟩ (d.path t) + m.hairpin t (d.last t) := by
  have hn : children (folds t) (d.last t) = [] := by
    apply no_children_iff.2
    intro q hq hi
    have hm := (d.remaining t q).2 ⟨hq, hi⟩
    rw [h] at hm
    contradiction
  rw [hidden_chain_fold_energy m t (d.chain t) (d.join t)
    (fun q hq => ((d.remaining t q).1 hq).2), h]
  simp [loopEnergy, hn, foldEnergy]

/-- The terminal alternative is a lower bound on any corresponding terminal components. -/
theorem terminal_components_lower {r : ℕ} {m : Model r} {v : Tables r}
    (hv : recurrences m v) {a b : Positions r} (hab : arcBox m a b)
    {folds : Fin r → List Arc} {middle : List (Column r)} (h : FoldComponent m a b folds middle)
    (d : ComponentChains m.length a b folds) (ht : ∀ t, d.tail t = []) :
    v.F a b ≤ jointValue m folds (componentAlignment a b middle) := by
  have hrow (t : Fin r) : v.hairpin t ⟨a t, b t⟩ ≤ foldEnergy m t (folds t) := by
    have hf := terminal_table_correct m v hv.2.1 hv.2.2.1 t ⟨a t, b t⟩ (hab t)
    apply hf.2
    exact Set.mem_insert_of_mem _
      ⟨d.last t, d.path t, (d.chain t).toUnaryPath, terminal_row_energy d t (ht t)⟩
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun t _ => hrow t)
  have hD := edit_table_correct m v hv.1 _ _ (valid_component_interior hab)
  have hmed := hD.2 (Set.mem_insert_of_mem _ ⟨middle, h.box, rfl⟩)
  have hrec := hv.2.2.2.2.2.2.1 a b hab
  have hnext :
      anchorValue m a + anchorValue m b + (∑ t, v.hairpin t ⟨a t, b t⟩) +
        v.D (shiftUp a) (shiftDown b) ∈ foldChoices m v a b := Set.mem_insert _ _
  rw [component_value_parts]
  exact (hrec.2 (Set.mem_insert_of_mem _ hnext)).trans (add_le_add (add_le_add_right hh _) hmed)

def terminalAlternative {r : ℕ} (m : Model r) (v : Tables r) (a b : Positions r) : Cost :=
  anchorValue m a + anchorValue m b + (∑ t, v.hairpin t ⟨a t, b t⟩) +
    v.D (shiftUp a) (shiftDown b)

/-- Each finite terminal alternative realizes an actual component with no marked children. -/
theorem realize_terminal_alternative {r : ℕ} {m : Model r} {v : Tables r}
    (hv : recurrences m v) {a b : Positions r} (hab : arcBox m a b)
    (hfinite : terminalAlternative m v a b ≠ ⊤) :
    ∃ folds middle, FoldComponent m a b folds middle ∧
      terminalAlternative m v a b = jointValue m folds (componentAlignment a b middle) := by
  have hsum : (∑ t, v.hairpin t ⟨a t, b t⟩) ≠ ⊤ := by
    intro h
    exact hfinite (by simp [terminalAlternative, h])
  let p (t : Fin r) : Arc := ⟨a t, b t⟩
  have one (t : Fin r) : ∃ u path,
      UnaryPath (p t) u path ∧ v.hairpin t (p t) = unaryPathEnergy m t (p t) path + m.hairpin t u :=
    least_member_of_ne_top (terminal_table_correct m v hv.2.1 hv.2.2.1 t (p t) (hab t))
      (WithTop.sum_ne_top.mp hsum t (Finset.mem_univ t))
  choose u path hpath hprice using one
  let f (t : Fin r) : List Arc := p t :: path t
  have real (t : Fin r) : validFold (m.length t) (f t) ∧ HiddenChain (f t) (p t) (u t) (path t) := by
    have hn : children [u t] (u t) = [] := by simp [children, inside, directChild]
    simpa only [List.append_nil] using
      realize_unary_path (hpath t) (hab t) (tail := []) (by simp [validFold]) (by simp) (by simp [hn])
  have ht (t : Fin r) (q : Arc) : q ∈ ([] : List Arc) ↔ q ∈ f t ∧ inside q (u t) := by
    constructor
    · simp
    · rintro ⟨hq, hi⟩
      rcases (real t).2.end_inside_prefix q hq with he | he
      · have hself : inside q q := he ▸ hi
        exact (lt_irrefl _ hself.1).elim
      · exact (lt_asymm he.1 hi.1).elim
  have hs (t : Fin r) : shape (f t) = [(0, 1)] := by
    have hh := shape_hidden_chain (real t).1 (real t).2
      (tail := []) (by simp [f]) (ht t)
    simpa [shape, marked, endpoints] using hh
  have hends (t : Fin r) : endpoints (f t) = [a t, b t] := by
    have hh := endpoints_hidden_chain (real t).1 (real t).2
      (tail := []) (by simp [f]) (ht t)
    simpa [marked, endpoints, p] using hh
  have hbox := valid_component_interior hab
  obtain ⟨middle, hmiddle, hd⟩ := least_member_of_ne_top (edit_table_correct m v hv.1 _ _ hbox)
    (edit_table_finite m v hv.1 _ _ hbox)
  have hA : AnchorsPresent f (componentAlignment a b middle) := by
    intro t k hk
    simp only [hends, List.length_cons, List.length_nil] at hk
    have hk' : k = 0 ∨ k = 1 := by omega
    rcases hk' with rfl | rfl
    · exact ⟨fullColumn a, by simp [componentAlignment], fun t => by simp [hends, fullColumn]⟩
    · exact ⟨fullColumn b, by simp [componentAlignment], fun t => by simp [hends, fullColumn]⟩
  have hfeas : FoldComponent m a b f middle :=
    ⟨fun t => (real t).1, fun t => ⟨path t, rfl, (hpath t).members_inside⟩,
      fun t s => (hs t).trans (hs s).symm, hmiddle, hA⟩
  have henergy (t : Fin r) : foldEnergy m t (f t) = v.hairpin t (p t) := by
    have hnone : children (f t) (u t) = [] := by
      apply no_children_iff.mpr
      intro q hq hi
      exact List.not_mem_nil ((ht t q).2 ⟨hq, hi⟩)
    rw [hidden_chain_fold_energy m t (real t).2 (tail := []) (by simp [f]) (by simp)]
    simpa [loopEnergy, hnone, foldEnergy] using (hprice t).symm
  refine ⟨f, middle, hfeas, ?_⟩
  rw [component_value_parts]
  have hsum' : (∑ t, foldEnergy m t (f t)) = ∑ t, v.hairpin t ⟨a t, b t⟩ :=
    Finset.sum_congr rfl (fun t _ => henergy t)
  rw [hsum']
  exact congrArg (fun x => anchorValue m a + anchorValue m b +
    (∑ t, v.hairpin t ⟨a t, b t⟩) + x) hd

private theorem exterior_zero_iff {r : ℕ} {m : Model r} {folds : Fin r → List Arc}
    {alignment : List (Column r)} :
    ExteriorSolution m (fun _ => 0) folds alignment ↔ admissible m folds alignment := by
  constructor
  · intro h
    exact ⟨h.valid, h.same, h.box, h.anchors⟩
  · rintro ⟨hv, hs, hb, ha⟩
    exact ⟨hv, fun t p hp => (hv t).1 p hp |>.1, hs, hb, ha⟩

private theorem empty_fold_value {r : ℕ} (m : Model r) {folds : Fin r → List Arc}
    (h : ∀ t, folds t = []) (alignment : List (Column r)) :
    jointValue m folds alignment = editValue m alignment := by
  simp [jointValue, foldEnergy, h, editValue]

private theorem empty_exterior {r : ℕ} (m : Model r) (e : Positions r)
    (alignment : List (Column r)) (h : alignedBox (shiftUp e) m.length alignment) :
    ExteriorSolution m e (fun _ => []) alignment :=
  ⟨by simp [validFold], by simp, fun t u => rfl, h, by simp [AnchorsPresent, endpoints, marked]⟩

private theorem join_fold_valid {n : ℕ} {f g : List Arc}
    (hf : validFold n f) (hg : validFold n g) (hs : separated f g) : validFold n (f ++ g) := by
  constructor
  · intro p hp
    rcases List.mem_append.mp hp with hl | hr
    · exact hf.1 p hl
    · exact hg.1 p hr
  · apply List.pairwise_append.mpr
    refine ⟨hf.2, hg.2, fun p hp q hq => ?_⟩
    exact ⟨(hf.1 p hp).2.1.trans (hs p hp q hq), .inl (hs p hp q hq)⟩

private theorem exterior_cost_split {r : ℕ} (m : Model r)
    (f g : Fin r → List Arc) (pre block post : List (Column r)) (hs : ∀ t, separated (f t) (g t)) :
    jointValue m (fun t => f t ++ g t) (pre ++ (block ++ post)) =
      editValue m pre + jointValue m f block + jointValue m g post := by
  simp only [jointValue, editValue, fun t => fold_energy_append m t (f t) (g t) (hs t),
    Finset.sum_add_distrib, List.map_append, List.sum_append]
  ac_rfl

/-- A nonempty exterior solution decomposes along the first root in every row. -/
structure ExteriorCut {r : ℕ} (m : Model r) (e : Positions r)
    (folds : Fin r → List Arc) (alignment : List (Column r)) where
  opens : Positions r
  closes : Positions r
  first : Fin r → List Arc
  outside : Fin r → List Arc
  pre : List (Column r)
  middle : List (Column r)
  post : List (Column r)
  positions : ∀ t, e t < opens t ∧ opens t < closes t ∧ closes t ≤ m.length t
  beforeBox : alignedBox (shiftUp e) (shiftDown opens) pre
  component : FoldComponent m opens closes first middle
  suffix : ExteriorSolution m closes outside post
  foldsJoin : ∀ t, folds t = first t ++ outside t
  alignmentJoin : alignment = pre ++ (componentAlignment opens closes middle ++ post)
  cost : jointValue m folds alignment =
    editValue m pre + jointValue m first (componentAlignment opens closes middle) +
      jointValue m outside post

theorem split_exterior {r : ℕ} (row : Fin r) {m : Model r} {e : Positions r}
    {folds : Fin r → List Arc} {alignment : List (Column r)}
    (h : ExteriorSolution m e folds alignment) (hn : folds row ≠ []) :
    Nonempty (ExteriorCut m e folds alignment) := by
  obtain ⟨d⟩ := first_root_decomposition row h.valid h.same hn
  have hroot (t : Fin r) : d.root t ∈ folds t := by rw [d.join]; simp
  have hpos (t : Fin r) : e t < d.opens t ∧ d.opens t < d.closes t ∧ d.closes t ≤ m.length t :=
    ⟨h.beyond t _ (hroot t), ((h.valid t).1 _ (hroot t)).2⟩
  have hcut (t : Fin r) : 1 ≤ shiftUp e t ∧ shiftUp e t ≤ d.opens t ∧
      d.opens t < d.closes t ∧ d.closes t ≤ m.length t :=
    ⟨by simp [shiftUp], (hpos t).1, (hpos t).2⟩
  obtain ⟨hl, hr⟩ := d.root_anchors row h.valid h.same h.anchors
  obtain ⟨pre, mid, post, halign, hpre, hmid, hpost⟩ :=
    alignment_two_anchor_split row hcut h.box hl hr
  have hblock : alignedBox d.opens d.closes (componentAlignment d.opens d.closes mid) :=
    (alignment_anchor_block row (fun t => ⟨(hcut t).1.trans (hcut t).2.1, (hpos t).2.1⟩) mid).2 hmid
  have hj : alignment = pre ++ (componentAlignment d.opens d.closes mid ++ post) := by
    rw [halign]
    simp [componentAlignment, List.append_assoc]
  obtain ⟨hfirst, hout⟩ :=
    d.restrict_anchors row _ _ _ _ _ hpre hblock hpost (hj ▸ h.anchors)
  have hC : FoldComponent m d.opens d.closes d.first mid :=
    ⟨d.validFirst, fun t => ⟨d.inner t, rfl, d.enclosed t⟩, d.firstShape, hmid, hfirst⟩
  have hS : ExteriorSolution m d.closes d.outside post :=
    ⟨d.validOutside, fun t q hq => d.disjoint t (d.root t) (by simp) q hq, d.outsideShape, hpost, hout⟩
  have hcost : jointValue m folds alignment =
      editValue m pre + jointValue m d.first (componentAlignment d.opens d.closes mid) +
        jointValue m d.outside post := by
    rw [hj]
    have hf : folds = fun t => d.first t ++ d.outside t := funext d.join
    exact (congrArg (fun f => jointValue m f (pre ++ (componentAlignment d.opens d.closes mid ++ post))) hf).trans
      (exterior_cost_split m d.first d.outside pre _ post d.disjoint)
  exact ⟨⟨d.opens, d.closes, d.first, d.outside, pre, mid, post, hpos, hpre, hC, hS,
    d.join, hj, hcost⟩⟩

/-- A component and disjoint exterior solution concatenate to a valid exterior solution. -/
theorem join_exterior {r : ℕ} (row : Fin r) {m : Model r} {e a b : Positions r}
    (hpos : ∀ t, e t < a t ∧ a t < b t ∧ b t ≤ m.length t)
    {f g : Fin r → List Arc} {pre middle post : List (Column r)}
    (hpre : alignedBox (shiftUp e) (shiftDown a) pre)
    (hf : FoldComponent m a b f middle) (hg : ExteriorSolution m b g post) :
    ExteriorSolution m e (fun t => f t ++ g t) (pre ++ (componentAlignment a b middle ++ post)) ∧
      jointValue m (fun t => f t ++ g t) (pre ++ (componentAlignment a b middle ++ post)) =
        editValue m pre + jointValue m f (componentAlignment a b middle) + jointValue m g post := by
  choose inner hinner henclosed using hf.rooted
  have hbnd (t : Fin r) (p : Arc) (hp : p ∈ f t) : a t ≤ p.left ∧ p.right ≤ b t := by
    rw [hinner t] at hp
    rcases List.mem_cons.mp hp with rfl | hh
    · exact ⟨le_rfl, le_rfl⟩
    · exact ⟨(henclosed t p hh).1.le, (henclosed t p hh).2.2.le⟩
  have hsep (t : Fin r) : separated (f t) (g t) :=
    fun p hp q hq => (hbnd t p hp).2.trans_lt (hg.beyond t q hq)
  have hfirst (t : Fin r) : validFold (m.length t) (⟨a t, b t⟩ :: inner t) := hinner t ▸ hf.valid t
  let d : FirstRootDecomposition m.length (fun t => f t ++ g t) :=
    ⟨fun t => ⟨a t, b t⟩, inner, g, fun t => by rw [← hinner t], hfirst, hg.valid, henclosed,
      fun t => hinner t ▸ hsep t, fun t u => by
        change shape (⟨a t, b t⟩ :: inner t) = shape (⟨a u, b u⟩ :: inner u)
        rw [← hinner t, ← hinner u]
        exact hf.same t u, hg.same⟩
  have hp₁ (t : Fin r) : 1 ≤ shiftUp e t ∧ shiftUp e t ≤ a t ∧ a t ≤ m.length t :=
    ⟨by simp [shiftUp], (hpos t).1, (hpos t).2.1.le.trans (hpos t).2.2⟩
  have hp₂ (t : Fin r) : 1 ≤ shiftUp a t ∧ shiftUp a t ≤ b t ∧ b t ≤ m.length t :=
    ⟨by simp [shiftUp], (hpos t).2.1, (hpos t).2.2⟩
  have hB := (alignment_anchor_split row (shiftUp a) b _ hp₂ middle post).2 ⟨hf.box, hg.box⟩
  have hA := (alignment_anchor_split row (shiftUp e) a _ hp₁ pre
    (middle ++ fullColumn b :: post)).2 ⟨hpre, hB⟩
  have hBox : alignedBox (shiftUp e) m.length (pre ++ (componentAlignment a b middle ++ post)) := by
    have he : componentAlignment a b middle ++ post =
        fullColumn a :: (middle ++ fullColumn b :: post) := by
      unfold componentAlignment
      simp [List.append_assoc]
    rw [he]
    exact hA
  have hAnchor : AnchorsPresent (fun t => f t ++ g t) (pre ++ (componentAlignment a b middle ++ post)) := by
    have ha : AnchorsPresent d.first (componentAlignment a b middle) := by
      have hF : d.first = f := funext (fun t => (hinner t).symm)
      exact hF.symm ▸ hf.anchors
    exact d.join_anchors pre _ post ha hg.anchors
  refine ⟨⟨fun t => join_fold_valid (hf.valid t) (hg.valid t) (hsep t), ?_, ?_, hBox, hAnchor⟩,
    exterior_cost_split m f g pre _ post hsep⟩
  · intro t p hp
    rcases List.mem_append.mp hp with hpf | hpg
    · exact (hpos t).1.trans_le (hbnd t p hpf).1
    · exact ((hpos t).1.trans (hpos t).2.1).trans (hg.beyond t p hpg)
  · intro t u
    have he : (endpoints (f t)).length = (endpoints (f u)).length := by
      rw [endpoints_length, endpoints_length, hf.same t u]
    rw [shape_append (hf.valid t) (hg.valid t) (hsep t), shape_append (hf.valid u) (hg.valid u) (hsep u),
      hf.same t u, hg.same t u, he]

private theorem valid_exterior_box {r : ℕ} {m : Model r} {e : Positions r}
    (he : ∀ t, e t ≤ m.length t) : validBox m (shiftUp e) m.length :=
  fun t => ⟨by simp [shiftUp], by simpa [shiftUp] using he t, le_rfl⟩

private theorem valid_exterior_prefix {r : ℕ} {m : Model r} {e a b : Positions r}
    (h : ∀ t, e t < a t ∧ a t < b t ∧ b t ≤ m.length t) :
    validBox m (shiftUp e) (shiftDown a) := by
  intro t
  obtain ⟨h₁, h₂, h₃⟩ := h t
  simp only [shiftUp, shiftDown]
  omega

private theorem exterior_measure_decreases {r : ℕ} (row : Fin r) {m : Model r} {e a b : Positions r}
    (h : ∀ t, e t < a t ∧ a t < b t ∧ b t ≤ m.length t) :
    (∑ t, (m.length t - b t)) < ∑ t, (m.length t - e t) := by
  apply Finset.sum_lt_sum
  · intro t _
    obtain ⟨hi, hj, hk⟩ := h t
    omega
  · obtain ⟨hi, hj, hk⟩ := h row
    exact ⟨row, Finset.mem_univ _, by omega⟩

def componentCosts {r : ℕ} (m : Model r) (a b : Positions r) : Set Cost :=
  {z | ∃ folds middle, FoldComponent m a b folds middle ∧
    z = jointValue m folds (componentAlignment a b middle)}

def exteriorCosts {r : ℕ} (m : Model r) (e : Positions r) : Set Cost :=
  {z | ∃ folds alignment, ExteriorSolution m e folds alignment ∧ z = jointValue m folds alignment}

/-- The exterior recurrence is exact whenever the component recurrence has its stated semantics. -/
theorem exterior_exact_of_components {r : ℕ} (row : Fin r) (m : Model r) (v : Tables r)
    (hv : recurrences m v)
    (hfold : ∀ a b, arcBox m a b → least (componentCosts m a b) (v.F a b))
    (e : Positions r) (he : ∀ t, e t ≤ m.length t) :
    least (exteriorCosts m e) (v.exterior e) := by
  induction hw : (∑ t, (m.length t - e t)) using Nat.strong_induction_on generalizing e with
  | ind w ih =>
    have hx := hv.2.2.2.2.2.2.2 e he
    have hD := edit_table_correct m v hv.1 _ _ (valid_exterior_box he)
    have subproblem {a b : Positions r}
        (hp : ∀ t, e t < a t ∧ a t < b t ∧ b t ≤ m.length t) :=
      ih _ (hw ▸ exterior_measure_decreases row hp) b (fun t => (hp t).2.2) rfl
    constructor
    · have hfinite := exterior_table_finite m v hv e he
      rcases Set.mem_insert_iff.mp (least_member_of_ne_top hx hfinite) with hbase | ⟨a, b, hp, hjoin⟩
      · have hfinD := edit_table_finite m v hv.1 _ _ (valid_exterior_box he)
        obtain ⟨alignment, halign, hvalue⟩ := least_member_of_ne_top hD hfinD
        refine Set.mem_insert_iff.mpr (.inr ⟨fun _ => [], alignment, empty_exterior m e alignment halign, ?_⟩)
        exact hbase.trans (hvalue.trans (empty_fold_value m (fun _ => rfl) alignment).symm)
      · have hbox (t : Fin r) : validArc (m.length t) ⟨a t, b t⟩ := by
          obtain ⟨h₁, h₂, h₃⟩ := hp t
          exact ⟨Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt h₁), h₂, h₃⟩
        have hfinF : v.F a b ≠ ⊤ := by
          intro ht
          exact hfinite (by simp [hjoin, ht])
        have hfinD := edit_table_finite m v hv.1 _ _ (valid_exterior_prefix hp)
        have hfinX := exterior_table_finite m v hv b (fun t => (hp t).2.2)
        obtain ⟨pre, hpre, hvalPre⟩ := least_member_of_ne_top
          (edit_table_correct m v hv.1 _ _ (valid_exterior_prefix hp)) hfinD
        obtain ⟨f, mid, hF, hvalF⟩ := least_member_of_ne_top (hfold a b hbox) hfinF
        obtain ⟨g, post, hG, hvalG⟩ := least_member_of_ne_top (subproblem hp) hfinX
        obtain ⟨hFeas, hValue⟩ := join_exterior row hp hpre hF hG
        refine Set.mem_insert_iff.mpr (.inr ⟨_, _, hFeas, ?_⟩)
        exact hjoin.trans ((congrArg₂ (· + ·) (congrArg₂ (· + ·) hvalPre hvalF) hvalG).trans hValue.symm)
    · intro z hz
      rcases Set.mem_insert_iff.mp hz with rfl | ⟨folds, align, hsol, rfl⟩
      · exact le_top
      by_cases hf : folds row = []
      · have hnil (t : Fin r) : folds t = [] :=
          (shape_empty_iff (hsol.valid t)).mp ((hsol.same t row).trans ((shape_empty_iff (hsol.valid row)).mpr hf))
        have hd := hD.2 (Set.mem_insert_of_mem _ ⟨align, hsol.box, rfl⟩)
        have hxD := hx.2 (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
        rw [empty_fold_value m hnil align]
        exact hxD.trans hd
      · obtain ⟨d⟩ := split_exterior row hsol hf
        have hbox (t : Fin r) : validArc (m.length t) ⟨d.opens t, d.closes t⟩ := by
          obtain ⟨h₁, h₂, h₃⟩ := d.positions t
          exact ⟨Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt h₁), h₂, h₃⟩
        have hp := edit_table_correct m v hv.1 _ _ (valid_exterior_prefix d.positions)
        have hd := hp.2 (Set.mem_insert_of_mem _ ⟨d.pre, d.beforeBox, rfl⟩)
        have hf' := (hfold d.opens d.closes hbox).2
          (Set.mem_insert_of_mem _ ⟨d.first, d.middle, d.component, rfl⟩)
        have ho := (subproblem d.positions).2
          (Set.mem_insert_of_mem _ ⟨d.outside, d.post, d.suffix, rfl⟩)
        have hstep :
            v.D (shiftUp e) (shiftDown d.opens) + v.F d.opens d.closes + v.exterior d.closes ∈
              exteriorChoices m v e :=
          Set.mem_insert_of_mem _ ⟨d.opens, d.closes, d.positions, rfl⟩
        rw [d.cost]
        exact (hx.2 (Set.mem_insert_of_mem _ hstep)).trans (add_le_add (add_le_add hd hf') ho)

def childRootCharges {r : ℕ} (m : Model r) (a b : Positions r) : Cost :=
  ∑ t, m.childCharge t ⟨a t, b t⟩

def internalGapCharges {r : ℕ} (m : Model r) (v w : Positions r) : Cost :=
  ∑ t, m.gapCharge t (v t + 1) (w t - 1)

/-- A nonempty ordered group stores the same component roots in every row. -/
inductive ChildGroup {r : ℕ} (m : Model r) :
    Positions r → Positions r → ℕ → (Fin r → List Arc) → (Fin r → List Arc) →
      List (Column r) → Cost → Prop
  | single {a b : Positions r} {f : Fin r → List Arc} {middle : List (Column r)} :
      FoldComponent m a b f middle →
      ChildGroup m a b 1 f (fun t => [⟨a t, b t⟩]) (componentAlignment a b middle)
        (jointValue m f (componentAlignment a b middle) + childRootCharges m a b)
  | append {a v w b : Positions r} {n : ℕ} {f roots g : Fin r → List Arc}
      {before gap middle : List (Column r)} {cost : Cost} :
      (∀ t, a t < v t ∧ v t < w t ∧ w t < b t) →
      ChildGroup m a v n f roots before cost →
      alignedBox (shiftUp v) (shiftDown w) gap →
      FoldComponent m w b g middle →
      ChildGroup m a b (n + 1) (fun t => f t ++ g t)
        (fun t => roots t ++ [⟨w t, b t⟩]) (before ++ (gap ++ componentAlignment w b middle))
        (cost + editValue m gap + internalGapCharges m v w +
          (jointValue m g (componentAlignment w b middle) + childRootCharges m w b))

private theorem ChildGroup.positive {r : ℕ} {m : Model r} {a b : Positions r} {n : ℕ}
    {f roots : Fin r → List Arc} {al : List (Column r)} {z : Cost} (h : ChildGroup m a b n f roots al z) :
    1 ≤ n := by cases h <;> omega

def groupCosts {r : ℕ} (m : Model r) (minimum : ℕ) (a b : Positions r) : Set Cost :=
  {z | ∃ n f roots alignment, minimum ≤ n ∧ ChildGroup m a b n f roots alignment z}

def gapsAfter {r : ℕ} (m : Model r) (t : Fin r) (p : Arc) : List Arc → Cost
  | [] => 0
  | q :: qs => m.gapCharge t (p.right + 1) (q.left - 1) + gapsAfter m t q qs

def internalRootGaps {r : ℕ} (m : Model r) (t : Fin r) : List Arc → Cost
  | [] => 0
  | p :: ps => gapsAfter m t p ps

def groupSurcharges {r : ℕ} (m : Model r) (roots : Fin r → List Arc) : Cost :=
  ∑ t, (((roots t).map (m.childCharge t)).sum + internalRootGaps m t (roots t))

private theorem gap_energy_final {r : ℕ} (m : Model r) (t : Fin r) (p : Arc)
    (close : ℕ) (qs : List Arc) {last : Arc} (h : (p :: qs).getLast? = some last) :
    gapEnergy m t p.right close qs =
      gapsAfter m t p qs + m.gapCharge t (last.right + 1) (close - 1) := by
  induction qs generalizing p with
  | nil =>
    have he : p = last := Option.some.inj h
    simp [gapEnergy, gapsAfter, he]
  | cons q rest ih =>
    have hnext : (q :: rest).getLast? = some last := by
      simpa only [List.getLast?_cons_cons] using h
    simp only [gapEnergy, gapsAfter]
    rw [ih q hnext, add_assoc]

private theorem HiddenChain.children_at_end {f : List Arc} {p u : Arc} {path tail : List Arc}
    (h : HiddenChain f p u path) (he : f = (p :: path) ++ tail) (ht : ∀ q ∈ tail, inside q u) :
    children f u = exteriorRoots tail := by
  have hbefore (q : Arc) (hq : q ∈ p :: path) : ¬ inside q u := by
    intro hc
    rcases h.end_inside_prefix q hq with hr | hr
    · exact (lt_irrefl _) (hr ▸ hc.1)
    · exact lt_asymm hc.1 hr.1
  have hno (q : Arc) (hq : q ∈ [u]) : ¬ inside q u := by
    have hu := List.mem_singleton.mp hq
    subst q
    exact fun h => (lt_irrefl _) h.1
  calc
    children f u = children ((p :: path) ++ tail) u := congrArg (fun xs => children xs u) he
    _ = children tail u := children_ignore_prefix hbefore
    _ = children (u :: tail) u := (children_ignore_prefix (f := [u]) hno).symm
    _ = _ := children_of_enclosed ht

def wrapperRowCost {r : ℕ} (m : Model r) (t : Fin r) (p u : Arc)
    (path : List Arc) (i j : ℕ) : Cost :=
  unaryPathEnergy m t p path + m.initiation t u +
    m.gapCharge t (u.left + 1) (i - 1) + m.gapCharge t (j + 1) (u.right - 1)

/-- The wrapper pays just the unary path, initiation, and outside flanks of the multiloop. -/
theorem branching_row_energy {r : ℕ} (m : Model r) (t : Fin r)
    {p u : Arc} {f path tail : List Arc} {i j : ℕ}
    (h : HiddenChain f p u path) (he : f = (p :: path) ++ tail) (ht : ∀ q ∈ tail, inside q u)
    (hnum : 2 ≤ (exteriorRoots tail).length)
    (hi : (exteriorRoots tail).head?.map Arc.left = some i)
    (hj : (exteriorRoots tail).getLast?.map Arc.right = some j) :
    foldEnergy m t f =
      wrapperRowCost m t p u path i j + foldEnergy m t tail +
        ((exteriorRoots tail).map (m.childCharge t)).sum + internalRootGaps m t (exteriorRoots tail) := by
  have hc := h.children_at_end he ht
  have hr :
      loopEnergy m t f u =
        m.initiation t u + ((exteriorRoots tail).map (m.childCharge t)).sum +
          m.gapCharge t (u.left + 1) (i - 1) + internalRootGaps m t (exteriorRoots tail) +
          m.gapCharge t (j + 1) (u.right - 1) := by
    cases hr : exteriorRoots tail with
    | nil => simp [hr] at hnum
    | cons x rest =>
      have hx : x.left = i := by simpa [hr] using hi
      cases rest with
      | nil => simp [hr] at hnum
      | cons y ys =>
        have hj' : (x :: y :: ys).getLast?.map Arc.right = some j := hr ▸ hj
        obtain ⟨last, hlast, hs⟩ : ∃ last, (x :: y :: ys).getLast? = some last ∧ last.right = j := by
          cases hh : (x :: y :: ys).getLast? with
          | none => simp [hh] at hj'
          | some p => exact ⟨p, rfl, (by simpa only [hh, Option.map_some, Option.some.injEq] using hj')⟩
        rw [loopEnergy, hc, hr]
        simp only [gapEnergy, internalRootGaps]
        have hlast' : (y :: ys).getLast? = some last := by
          simpa only [List.getLast?_cons_cons] using hlast
        rw [gap_energy_final m t y u.right ys hlast', hx, hs]
        simp only [gapsAfter]
        ac_rfl
  rw [hidden_chain_fold_energy m t h he ht, hr]
  unfold wrapperRowCost
  ac_rfl

private theorem gaps_after_append {r : ℕ} (m : Model r) (t : Fin r) (p q : Arc)
    (ps : List Arc) {endPair : Arc} (h : (p :: ps).getLast? = some endPair) :
    gapsAfter m t p (ps ++ [q]) =
      gapsAfter m t p ps + m.gapCharge t (endPair.right + 1) (q.left - 1) := by
  induction ps generalizing p with
  | nil =>
    have he : p = endPair := Option.some.inj h
    simp [gapsAfter, he]
  | cons x xs ih =>
    have hx : (x :: xs).getLast? = some endPair := by
      simpa only [List.getLast?_cons_cons] using h
    simp only [List.cons_append, gapsAfter]
    rw [ih x hx, add_assoc]

private theorem internal_root_gaps_append {r : ℕ} (m : Model r) (t : Fin r)
    {roots : List Arc} {endPair : Arc} (h : roots.getLast? = some endPair) (q : Arc) :
    internalRootGaps m t (roots ++ [q]) =
      internalRootGaps m t roots + m.gapCharge t (endPair.right + 1) (q.left - 1) := by
  cases roots with
  | nil => contradiction
  | cons p ps => exact gaps_after_append m t p q ps h

private theorem FoldComponent.span {r : ℕ} {m : Model r} {a b : Positions r}
    {f : Fin r → List Arc} {mid : List (Column r)} (h : FoldComponent m a b f mid) :
    arcBox m a b ∧ ∀ t p, p ∈ f t → a t ≤ p.left ∧ p.right ≤ b t := by
  constructor
  · intro t
    obtain ⟨insideRoot, he, _⟩ := h.rooted t
    exact (h.valid t).1 ⟨a t, b t⟩ (he.symm ▸ List.mem_cons_self)
  · intro t p hp
    obtain ⟨insideRoot, he, hinside⟩ := h.rooted t
    rw [he] at hp
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact ⟨le_rfl, le_rfl⟩
    · exact ⟨(hinside p hmem).1.le, (hinside p hmem).2.2.le⟩

structure GroupGeometry {r : ℕ} (m : Model r) (a b : Positions r) (n : ℕ)
    (f roots : Fin r → List Arc) (alignment : List (Column r)) (cost : Cost) : Prop where
  span : arcBox m a b
  valid : ∀ t, validFold (m.length t) (f t)
  bounds : ∀ t p, p ∈ f t → a t ≤ p.left ∧ p.right ≤ b t
  same : SameShape f
  box : alignedBox a b alignment
  anchors : AnchorsPresent f alignment
  exterior : ∀ t, exteriorRoots (f t) = roots t
  count : ∀ t, (roots t).length = n
  leftmost : ∀ t, (roots t).head?.map Arc.left = some (a t)
  rightmost : ∀ t, (roots t).getLast?.map Arc.right = some (b t)
  value : cost = jointValue m f alignment + groupSurcharges m roots

private theorem group_add_values {r : ℕ} (m : Model r) (f g : Fin r → List Arc)
    (al gap block : List (Column r)) (hs : ∀ t, separated (f t) (g t)) :
    jointValue m (fun t => f t ++ g t) (al ++ (gap ++ block)) =
      jointValue m f al + editValue m gap + jointValue m g block := by
  simp only [jointValue, editValue, fun t => fold_energy_append m t (f t) (g t) (hs t),
    Finset.sum_add_distrib, List.map_append, List.sum_append]
  ac_rfl

/-- Group derivations describe actual separated child forests, exact alignments and costs. -/
theorem ChildGroup.geometry {r : ℕ} (row : Fin r) {m : Model r} {a b : Positions r} {n : ℕ}
    {f roots : Fin r → List Arc} {alignment : List (Column r)} {z : Cost}
    (h : ChildGroup m a b n f roots alignment z) :
    GroupGeometry m a b n f roots alignment z := by
  induction h with
  | @single b f middle h =>
    have hb := h.span
    refine ⟨hb.1, h.valid, hb.2, h.same,
      (alignment_anchor_block row (fun t => ⟨(hb.1 t).1, (hb.1 t).2.1⟩) _).2 h.box,
      h.anchors, ?_, by simp, by simp, by simp, ?_⟩
    · intro t
      obtain ⟨insideRoot, he, hp⟩ := h.rooted t
      rw [he]
      exact exterior_roots_of_enclosed hp
    · simp [groupSurcharges, childRootCharges, internalRootGaps, gapsAfter]
  | @append v w b n f roots g before gap middle cost hpos hprev hgap hnext ih =>
    have hb := hnext.span
    have hs (t : Fin r) : separated (f t) (g t) :=
      fun p hp q hq => (ih.bounds t p hp).2.trans_lt ((hpos t).2.1.trans_le (hb.2 t q hq).1)
    have hArc (t : Fin r) : validArc (m.length t) ⟨a t, b t⟩ :=
      ⟨(ih.span t).1, (hpos t).1.trans ((hpos t).2.1.trans (hpos t).2.2), (hb.1 t).2.2⟩
    have hmid : alignedBox w b (componentAlignment w b middle) :=
      (alignment_anchor_block row (fun t => ⟨(hb.1 t).1, (hb.1 t).2.1⟩) _).2 hnext.box
    have hbefore := aligned_concat (fun t => (hpos t).1.le.trans (Nat.le_succ _))
      (fun t => Nat.le_sub_one_of_lt (hpos t).2.1) ih.box hgap
    have he : shiftUp (shiftDown w) = w := by
      funext t
      have h₀ := (hpos t).2.1
      simp only [shiftUp, shiftDown]
      omega
    have hbox : alignedBox a b (before ++ (gap ++ componentAlignment w b middle)) := by
      have hr : alignedBox (shiftUp (shiftDown w)) b (componentAlignment w b middle) := he.symm ▸ hmid
      have hc := aligned_concat (b := shiftDown w)
        (fun t => by
          have ha := (hpos t).1.trans (hpos t).2.1
          simp only [shiftDown]
          omega)
        (fun t => by
          have ha := (hpos t).2.2
          simp only [shiftDown]
          omega) hbefore hr
      simpa only [List.append_assoc] using hc
    have sval (t : Fin r) : validFold (m.length t) (f t ++ g t) :=
      join_fold_valid (ih.valid t) (hnext.valid t) (hs t)
    refine ⟨hArc, sval, ?_, ?_, hbox,
      join_separated_anchors ih.valid hnext.valid hs ih.same ih.anchors hnext.anchors, ?_, ?_, ?_, ?_, ?_⟩
    · intro t p hp
      rcases List.mem_append.mp hp with hl | hr
      · exact ⟨(ih.bounds t p hl).1, (ih.bounds t p hl).2.trans ((hpos t).2.1.trans (hpos t).2.2).le⟩
      · exact ⟨((hpos t).1.trans (hpos t).2.1).le.trans (hb.2 t p hr).1, (hb.2 t p hr).2⟩
    · intro t u
      have ht : (endpoints (f t)).length = (endpoints (f u)).length := by
        rw [endpoints_length, endpoints_length, ih.same t u]
      rw [shape_append (ih.valid t) (hnext.valid t) (hs t), shape_append (ih.valid u) (hnext.valid u) (hs u),
        ih.same t u, hnext.same t u, ht]
    · intro t
      obtain ⟨insideRoot, he, hp⟩ := hnext.rooted t
      rw [exterior_roots_append (hs t), ih.exterior t, he, exterior_roots_of_enclosed hp]
    · intro t
      simp [ih.count t]
    · intro t
      have hn : roots t ≠ [] := by
        intro hh
        have he := ih.leftmost t
        simp [hh] at he
      have hget : (roots t ++ [Arc.mk (w t) (b t)]).head? = (roots t).head? := by
        cases hh : roots t with
        | nil => exact (hn hh).elim
        | cons p ps => rfl
      rw [hget, ih.leftmost]
    · intro t
      simp
    · have surcharge :
          groupSurcharges m (fun t => roots t ++ [Arc.mk (w t) (b t)]) =
            groupSurcharges m roots + internalGapCharges m v w + childRootCharges m w b := by
        have one (t : Fin r) :
            ((roots t ++ [Arc.mk (w t) (b t)]).map (m.childCharge t)).sum +
                internalRootGaps m t (roots t ++ [Arc.mk (w t) (b t)]) =
              ((roots t).map (m.childCharge t)).sum + internalRootGaps m t (roots t) +
                m.gapCharge t (v t + 1) (w t - 1) + m.childCharge t ⟨w t, b t⟩ := by
          cases hlast : (roots t).getLast? with
          | none =>
            have hh := ih.rightmost t
            simp [hlast] at hh
          | some q =>
            have he : q.right = v t := by
              have hh := ih.rightmost t
              simpa [hlast] using hh
            simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
              List.sum_nil, add_zero]
            rw [internal_root_gaps_append m t hlast, he]
            ac_rfl
        unfold groupSurcharges internalGapCharges childRootCharges
        simp_rw [one]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      rw [ih.value, group_add_values m f g before gap _ hs, surcharge]
      ac_rfl

private theorem ChildGroup.prepend_first {r : ℕ} {m : Model r}
    {a b c d : Positions r} {n : ℕ} {f g roots : Fin r → List Arc}
    {mid gap other : List (Column r)} {z : Cost}
    (hpos : ∀ t, a t < b t ∧ b t < c t)
    (hf : FoldComponent m a b f mid) (hgap : alignedBox (shiftUp b) (shiftDown c) gap)
    (hg : ChildGroup m c d n g roots other z) :
    ChildGroup m a d (n + 1) (fun t => f t ++ g t)
      (fun t => ⟨a t, b t⟩ :: roots t) (componentAlignment a b mid ++ (gap ++ other))
      (jointValue m f (componentAlignment a b mid) + childRootCharges m a b +
        editValue m gap + internalGapCharges m b c + z) := by
  induction hg with
  | @single d g middle hc =>
    have h (t : Fin r) : a t < b t ∧ b t < c t ∧ c t < d t :=
      ⟨(hpos t).1, (hpos t).2, (hc.span.1 t).2.1⟩
    exact .append h (.single hf) hgap hc
  | @append v w d n left roots g before inner middle cost hp hprev hbetween hcomponent ih =>
    have h t : a t < v t ∧ v t < w t ∧ w t < d t :=
      ⟨((hpos t).1.trans (hpos t).2).trans (hp t).1, (hp t).2⟩
    have hj := ChildGroup.append h ih hbetween hcomponent
    simpa only [List.append_assoc, List.cons_append, add_assoc] using hj

private theorem exterior_roots_nonempty {n : ℕ} {f : List Arc} (hf : validFold n f)
    (hne : f ≠ []) : exteriorRoots f ≠ [] := by
  classical
  cases f with
  | nil => contradiction
  | cons p ps =>
    have hroot : ¬ ∃ q ∈ p :: ps, inside p q := by
      rintro ⟨q, hq, hpq⟩
      rcases List.mem_cons.mp hq with rfl | hr
      · exact (lt_irrefl _) hpq.1
      · exact lt_asymm hpq.1 ((List.pairwise_cons.mp hf.2).1 q hr).1
    have hm : p ∈ exteriorRoots (p :: ps) := by
      unfold exteriorRoots
      exact List.mem_filter.mpr ⟨List.mem_cons_self, decide_eq_true hroot⟩
    exact List.ne_nil_of_mem hm

private theorem aligned_empty {r : ℕ} {a b : Positions r} {al : List (Column r)}
    (h : alignedBox a b al) (he : ∀ t, b t < a t) : al = [] := by
  cases al with
  | nil => rfl
  | cons col rest =>
    obtain ⟨t, p, hp⟩ := h.2 col List.mem_cons_self
    have hb := aligned_position_in_box h List.mem_cons_self hp
    exact ((not_le_of_gt (he t)) (hb.1.trans hb.2)).elim

private theorem suffix_last_root {a : Type*} {l r : List a} (hn : r ≠ []) :
    (l ++ r).getLast? = r.getLast? := by
  rw [List.getLast?_append]
  cases h : r.getLast? with
  | none => exact (hn (List.getLast?_eq_none_iff.mp h)).elim
  | some x => rfl

/-- A desired exterior forest whose final root meets the box end has an ordered derivation. -/
theorem group_from_exterior {r : ℕ} (row : Fin r) {m : Model r}
    {e : Positions r} {folds : Fin r → List Arc} {al : List (Column r)}
    (h : ExteriorSolution m e folds al) (hne : folds row ≠ [])
    (hz : ∀ t, (exteriorRoots (folds t)).getLast?.map Arc.right = some (m.length t)) :
    ∃ (a : Positions r) (k : ℕ) (roots : Fin r → List Arc) (pre block : List (Column r)) (z : Cost),
      (∀ t, e t < a t) ∧ alignedBox (shiftUp e) (shiftDown a) pre ∧ al = pre ++ block ∧
        ChildGroup m a m.length k folds roots block z := by
  induction hw : (∑ t, (m.length t - e t)) using Nat.strong_induction_on
    generalizing e folds al with
  | ind w ih =>
    obtain ⟨d⟩ := split_exterior row h hne
    have hsep (t : Fin r) :
        separated (d.first t) (d.outside t) :=
      fun p hp q hq => (d.component.span.2 t p hp).2.trans_lt (d.suffix.beyond t q hq)
    have hroots (t : Fin r) :
        exteriorRoots (folds t) =
          [⟨d.opens t, d.closes t⟩] ++ exteriorRoots (d.outside t) := by
      obtain ⟨inner, he, hp⟩ := d.component.rooted t
      rw [d.foldsJoin, exterior_roots_append (hsep t), he, exterior_roots_of_enclosed hp]
    by_cases htail : d.outside row = []
    · have hnone (t : Fin r) : d.outside t = [] :=
        (shape_empty_iff (d.suffix.valid t)).1
          ((d.suffix.same t row).trans ((shape_empty_iff (d.suffix.valid row)).2 htail))
      have hend : d.closes = m.length := by
        funext t
        have hh := hz t
        rw [hroots, hnone] at hh
        simpa [exteriorRoots] using hh
      have hpost : d.post = [] := by
        apply aligned_empty d.suffix.box
        intro t
        rw [hend]
        simp [shiftUp]
      have hfolds : folds = d.first := funext (fun t => by rw [d.foldsJoin, hnone, List.append_nil])
      refine ⟨d.opens, 1, fun t => [⟨d.opens t, m.length t⟩], d.pre,
        componentAlignment d.opens m.length d.middle,
        jointValue m folds (componentAlignment d.opens m.length d.middle) + childRootCharges m d.opens m.length,
        fun t => (d.positions t).1, d.beforeBox, ?_, ?_⟩
      · have he := d.alignmentJoin
        simpa [hpost, hend] using he
      · have hc : FoldComponent m d.opens m.length folds d.middle :=
          cast (congrArg (fun fs => FoldComponent m d.opens m.length fs d.middle) hfolds.symm)
            (cast (congrArg (fun b => FoldComponent m d.opens b d.first d.middle) hend) d.component)
        exact ChildGroup.single hc
    · have nonempty (t : Fin r) : d.outside t ≠ [] := by
        intro ht
        exact htail ((shape_empty_iff (d.suffix.valid row)).1
          ((d.suffix.same row t).trans ((shape_empty_iff (d.suffix.valid t)).2 ht)))
      have hlast (t : Fin r) : (exteriorRoots (d.outside t)).getLast?.map Arc.right = some (m.length t) := by
        have hh := hz t
        rw [hroots, suffix_last_root (exterior_roots_nonempty (d.suffix.valid t) (nonempty t))] at hh
        exact hh
      obtain ⟨c, k, rt, gap, body, val, hopen, hgap, hjoin, hderiv⟩ :=
        ih _ (hw ▸ exterior_measure_decreases row d.positions) d.suffix htail hlast rfl
      have hnew := ChildGroup.prepend_first
        (fun t => ⟨(d.positions t).2.1, hopen t⟩) d.component hgap hderiv
      have he : folds = fun t => d.first t ++ d.outside t := funext d.foldsJoin
      let nroots := fun t => Arc.mk (d.opens t) (d.closes t) :: rt t
      let newal := componentAlignment d.opens d.closes d.middle ++ (gap ++ body)
      let cost := jointValue m d.first (componentAlignment d.opens d.closes d.middle) +
        childRootCharges m d.opens d.closes + editValue m gap + internalGapCharges m d.closes c + val
      refine ⟨d.opens, k + 1, fun t => ⟨d.opens t, d.closes t⟩ :: rt t, d.pre,
        newal, cost, fun t => (d.positions t).1, d.beforeBox, ?_, ?_⟩
      · exact d.alignmentJoin.trans (congrArg (fun right => d.pre ++
          (componentAlignment d.opens d.closes d.middle ++ right)) hjoin)
      · exact cast (congrArg (fun fs => ChildGroup m d.opens m.length (k + 1) fs nroots newal cost) he.symm) hnew

private theorem mem_exterior_roots {f : List Arc} {x : Arc} :
    x ∈ exteriorRoots f ↔ x ∈ f ∧ ¬∃ q ∈ f, inside x q := by
  classical
  simp only [exteriorRoots, List.mem_filter, decide_eq_true_eq]

private theorem exterior_roots_sequential {n : ℕ} {f : List Arc} (hf : validFold n f) :
    (exteriorRoots f).Pairwise (fun p q => p.right < q.left) := by
  have hp : (exteriorRoots f).Pairwise
      (fun p q => p.left < q.left ∧ (p.right < q.left ∨ q.right < p.right)) := hf.2.sublist List.filter_sublist
  refine List.pairwise_iff_getElem.mpr (fun i j hi hj hij => ?_)
  obtain ⟨hlt, hright | hyn⟩ := List.pairwise_iff_getElem.mp hp i j hi hj hij
  · exact hright
  · have hpi := mem_exterior_roots.mp (List.getElem_mem hi)
    have hpj := mem_exterior_roots.mp (List.getElem_mem hj)
    exact (hpj.2 ⟨_, hpi.1, ⟨hlt, (hf.1 _ hpj.1).2.1, hyn⟩⟩).elim

private theorem enclosed_by_exterior {n : ℕ} {f : List Arc} {q : Arc} (hf : validFold n f)
    (hm : q ∈ f) : ∃ p ∈ exteriorRoots f, nestedIn q p := by
  classical
  induction hw : n - q.right using Nat.strong_induction_on generalizing q with
  | ind w ih =>
    by_cases he : ∃ p ∈ f, inside q p
    · obtain ⟨p, hp, hqp⟩ := he
      have hl : n - p.right < w := by
        have h₁ := hqp.2.2
        have h₂ := (hf.1 p hp).2.2
        omega
      obtain ⟨z, hz, hpz⟩ := ih _ hl hp rfl
      refine ⟨z, hz, .inr ?_⟩
      rcases hpz with rfl | hpz
      · exact hqp
      · exact inside_trans hqp hpz
    · exact ⟨q, mem_exterior_roots.mpr ⟨hm, he⟩, .inl rfl⟩

private theorem endpoint_head_of_min {xs : List ℕ} (hs : xs.Pairwise (· < ·)) {e : ℕ}
    (he : e ∈ xs) (hb : ∀ x ∈ xs, e ≤ x) : xs.head? = some e := by
  cases xs with
  | nil => contradiction
  | cons x rest =>
    rcases List.mem_cons.mp he with rfl | het
    · rfl
    · exact (not_lt_of_ge (hb x List.mem_cons_self) ((List.pairwise_cons.mp hs).1 e het)).elim

structure ForestExtremes (f : List Arc) where
  first : Arc
  last : Arc
  firstMem : first ∈ exteriorRoots f
  lastMem : last ∈ exteriorRoots f
  headRoot : (exteriorRoots f).head? = some first
  lastRoot : (exteriorRoots f).getLast? = some last
  headEndpoint : (endpoints f).head? = some first.left
  lastEndpoint : (endpoints f).getLast? = some last.right
  bounds : ∀ p ∈ f, first.left ≤ p.left ∧ p.right ≤ last.right

/-- The extreme anchor coordinates of a nonempty fold are its first and last exterior roots. -/
theorem forest_extremes {n : ℕ} {f : List Arc} (hf : validFold n f) (hne : f ≠ []) :
    Nonempty (ForestExtremes f) := by
  let roots := exteriorRoots f
  have hrn : roots ≠ [] := exterior_roots_nonempty hf hne
  let a := roots.head hrn
  let b := roots.getLast hrn
  have ha : a ∈ roots := List.head_mem hrn
  have hb : b ∈ roots := List.getLast_mem hrn
  have hha : roots.head? = some a := List.head?_eq_some_head hrn
  have hhb : roots.getLast? = some b := List.getLast?_eq_some_getLast hrn
  have hr : roots.Pairwise (fun p q => p.right < q.left) := exterior_roots_sequential hf
  have hbounds (q : Arc) (hq : q ∈ roots) : a.left ≤ q.left ∧ q.right ≤ b.right := by
    constructor
    · cases hlist : roots with
      | nil => contradiction
      | cons first rest =>
        have ha' : first = a := by simpa [hlist] using hha
        rw [hlist] at hr hq
        rcases List.mem_cons.mp hq with rfl | hq
        · rw [ha']
        · have h₁ := ((List.pairwise_cons.mp hr).1 q hq).le
          have h₂ := (hf.1 a (mem_exterior_roots.mp ha).1).2.1.le
          rw [ha'] at h₁
          exact h₂.trans h₁
    · obtain ⟨pre, he⟩ := List.getLast?_eq_some_iff.mp hhb
      rw [he] at hr hq
      rcases List.mem_append.mp hq with hq | hq
      · exact ((List.pairwise_append.mp hr).2.2 q hq b (by simp)).le.trans
          (hf.1 b (mem_exterior_roots.mp hb).1).2.1.le
      · obtain rfl := List.mem_singleton.mp hq
        exact le_rfl
  have fbounds (q : Arc) (hq : q ∈ f) : a.left ≤ q.left ∧ q.right ≤ b.right := by
    obtain ⟨root, hr, hn⟩ := enclosed_by_exterior hf hq
    have he := hbounds root hr
    rcases hn with rfl | hn
    · exact he
    · exact ⟨he.1.trans hn.1.le, hn.2.2.le.trans he.2⟩
  have hA : a.left ∈ endpoints f :=
    (endpoint_mem_of_marked (mem_marked.mpr ⟨(mem_exterior_roots.mp ha).1, .inl (mem_exterior_roots.mp ha).2⟩)).1
  have hB : b.right ∈ endpoints f :=
    (endpoint_mem_of_marked (mem_marked.mpr ⟨(mem_exterior_roots.mp hb).1, .inl (mem_exterior_roots.mp hb).2⟩)).2
  have outside (e : ℕ) (he : e ∈ endpoints f) : a.left ≤ e ∧ e ≤ b.right := by
    obtain ⟨p, hp, he⟩ := mem_endpoints_iff.mp he
    have hpf := (mem_marked.mp hp).1
    have hbnd := fbounds p hpf
    have hArc := (hf.1 p hpf).2.1.le
    rcases he with rfl | rfl
    · exact ⟨hbnd.1, hArc.trans hbnd.2⟩
    · exact ⟨hbnd.1.trans hArc, hbnd.2⟩
  have hHead := endpoint_head_of_min (endpoints_sorted hf) hA (fun x hx => (outside x hx).1)
  have hLast := rank_get_endpoint hf hB
  rw [last_rank (endpoints_sorted hf) hB (fun x hx => (outside x hx).2)] at hLast
  have hL : (endpoints f).getLast? = some b.right := by rw [List.getLast?_eq_getElem?]; exact hLast
  exact ⟨⟨a, b, ha, hb, hha, hhb, hHead, hL, fbounds⟩⟩

private theorem anchors_mono {r : ℕ} {f : Fin r → List Arc} {x y : List (Column r)}
    (h : ∀ col ∈ x, col ∈ y) (hx : AnchorsPresent f x) : AnchorsPresent f y := by
  intro t k hk
  obtain ⟨col, hc, hl⟩ := hx t k hk
  exact ⟨col, h col hc, hl⟩

private theorem wrapped_anchors {r : ℕ} {a b : Positions r} {f tail : Fin r → List Arc}
    (ends : ∀ t, endpoints (f t) = a t :: (endpoints (tail t) ++ [b t]))
    (same : SameShape tail) {alignment : List (Column r)}
    (ha : fullColumn a ∈ alignment) (hb : fullColumn b ∈ alignment) (ht : AnchorsPresent tail alignment) :
    AnchorsPresent f alignment := by
  intro t k hk
  cases k with
  | zero =>
    exact ⟨fullColumn a, ha, fun u => by simp [ends, fullColumn]⟩
  | succ k =>
    have hlen (u : Fin r) : (endpoints (tail u)).length = (endpoints (tail t)).length := by
      rw [endpoints_length, endpoints_length, same u t]
    by_cases hi : k < (endpoints (tail t)).length
    · obtain ⟨col, hc, hcol⟩ := ht t k hi
      refine ⟨col, hc, fun u => ?_⟩
      have hi' : k < (endpoints (tail u)).length := (hlen u).symm ▸ hi
      rw [hcol, ends]
      simp only [List.getElem?_cons_succ, List.getElem?_append_left hi']
    · have hidx : k = (endpoints (tail t)).length := by
        rw [ends, List.length_cons, List.length_append] at hk
        simp only [List.length_cons, List.length_nil] at hk
        omega
      refine ⟨fullColumn b, hb, fun u => ?_⟩
      have hi' : k = (endpoints (tail u)).length := hidx.trans (hlen u).symm
      rw [ends, List.getElem?_cons_succ, List.getElem?_append_right hi'.ge, hi', Nat.sub_self]
      rfl

private def limitModel {r : ℕ} (m : Model r) (cap : Positions r) : Model r :=
  {m with length := cap}

private theorem limit_gap_energy {r : ℕ} (m : Model r) (cap : Positions r) (t : Fin r)
    (previous closing : ℕ) (arcs : List Arc) :
    gapEnergy (limitModel m cap) t previous closing arcs = gapEnergy m t previous closing arcs := by
  induction arcs generalizing previous with
  | nil => rfl
  | cons p rest ih =>
    simp only [gapEnergy, ih]
    rfl

private theorem limit_loop_energy {r : ℕ} (m : Model r) (cap : Positions r) (t : Fin r)
    (f : List Arc) (p : Arc) : loopEnergy (limitModel m cap) t f p = loopEnergy m t f p := by
  unfold loopEnergy
  cases children f p with
  | nil => rfl
  | cons q rest =>
    cases rest with
    | nil => rfl
    | cons y ys =>
      change (limitModel m cap).initiation t p +
        ((q :: y :: ys).map ((limitModel m cap).childCharge t)).sum +
        gapEnergy (limitModel m cap) t p.left p.right (q :: y :: ys) = _
      rw [limit_gap_energy]
      rfl

private theorem limit_joint_value {r : ℕ} (m : Model r) (cap : Positions r)
    (f : Fin r → List Arc) (al : List (Column r)) :
    jointValue (limitModel m cap) f al = jointValue m f al := by
  unfold jointValue
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  unfold foldEnergy
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  exact limit_loop_energy m cap t (f t) p

private theorem limit_child_root {r : ℕ} (m : Model r) (cap a b : Positions r) :
    childRootCharges (limitModel m cap) a b = childRootCharges m a b := rfl

private theorem limit_edit_value {r : ℕ} (m : Model r) (cap : Positions r)
    (al : List (Column r)) : editValue (limitModel m cap) al = editValue m al := rfl

private theorem limit_internal_gap {r : ℕ} (m : Model r) (cap a b : Positions r) :
    internalGapCharges (limitModel m cap) a b = internalGapCharges m a b := rfl

private theorem validFold_widen {a b : ℕ} {f : List Arc} (h : a ≤ b) (hf : validFold a f) :
    validFold b f :=
  ⟨fun p hp => ⟨(hf.1 p hp).1, (hf.1 p hp).2.1, (hf.1 p hp).2.2.trans h⟩, hf.2⟩

private theorem FoldComponent.widen {r : ℕ} {m : Model r} {cap a b : Positions r}
    {f : Fin r → List Arc} {mid : List (Column r)}
    (h : FoldComponent (limitModel m cap) a b f mid)
    (hb : ∀ t, cap t ≤ m.length t) : FoldComponent m a b f mid :=
  ⟨fun t => validFold_widen (hb t) (h.valid t), h.rooted, h.same, h.box, h.anchors⟩

private theorem ChildGroup.widen {r : ℕ} {m : Model r} {cap a b : Positions r}
    {n : ℕ} {f roots : Fin r → List Arc} {al : List (Column r)} {z : Cost}
    (h : ChildGroup (limitModel m cap) a b n f roots al z) (hb : ∀ t, cap t ≤ m.length t) :
    ChildGroup m a b n f roots al z := by
  induction h with
  | single hc =>
    simpa only [limit_joint_value, limit_child_root] using ChildGroup.single (hc.widen hb)
  | append he _ hg hf ih =>
    simpa only [limit_joint_value, limit_child_root, limit_edit_value, limit_internal_gap] using
      ChildGroup.append he ih hg (hf.widen hb)

private theorem component_branch_cost {r : ℕ} (m : Model r) {a b i j : Positions r}
    {f tail roots : Fin r → List Arc} {last : Fin r → Arc} {paths : Fin r → List Arc}
    {al pre insideAl post : List (Column r)} {k : ℕ} {z : Cost}
    (q : GroupGeometry m i j k tail roots insideAl z) (hk : 2 ≤ k)
    (hc : ∀ t, HiddenChain (f t) ⟨a t, b t⟩ (last t) (paths t))
    (he : ∀ t, f t = (⟨a t, b t⟩ :: paths t) ++ tail t)
    (ht : ∀ t p, p ∈ tail t → inside p (last t))
    (hal : al = pre ++ (insideAl ++ post)) :
    jointValue m f (componentAlignment a b al) =
      anchorValue m a + anchorValue m b + z + editValue m pre + editValue m post +
        ∑ t, wrapperRowCost m t ⟨a t, b t⟩ (last t) (paths t) (i t) (j t) := by
  have hrow (t : Fin r) :
      foldEnergy m t (f t) =
        wrapperRowCost m t ⟨a t, b t⟩ (last t) (paths t) (i t) (j t) +
        foldEnergy m t (tail t) +
        (((roots t).map (m.childCharge t)).sum + internalRootGaps m t (roots t)) := by
    have hn : 2 ≤ (exteriorRoots (tail t)).length := by rw [q.exterior, q.count]; exact hk
    have hL : (exteriorRoots (tail t)).head?.map Arc.left = some (i t) := by
      rw [q.exterior]; exact q.leftmost t
    have hR : (exteriorRoots (tail t)).getLast?.map Arc.right = some (j t) := by
      rw [q.exterior]; exact q.rightmost t
    rw [branching_row_energy m t (hc t) (he t) (ht t) hn hL hR, q.exterior, add_assoc]
  rw [component_value_parts, q.value]
  simp only [hal, jointValue, editValue, groupSurcharges, List.map_append, List.sum_append]
  simp_rw [hrow]
  simp only [Finset.sum_add_distrib]
  ac_rfl

/-- Any ordered child group with suitable wrappers and flank alignments gives an original component. -/
theorem wrap_child_group {r : ℕ} (row : Fin r) {m : Model r} {a b i j : Positions r}
    (hab : arcBox m a b) (hpos : ∀ t, a t < i t ∧ i t < j t ∧ j t < b t)
    {k : ℕ} {tail roots : Fin r → List Arc} {al : List (Column r)} {z : Cost}
    (group : ChildGroup m i j k tail roots al z) (hk : 2 ≤ k)
    (last : Fin r → Arc) (paths : Fin r → List Arc)
    (hp : ∀ t, UnaryPath ⟨a t, b t⟩ (last t) (paths t))
    (hinside : ∀ t, (last t).left < i t ∧ j t < (last t).right)
    {pre post : List (Column r)}
    (hl : alignedBox (shiftUp a) (shiftDown i) pre) (hr : alignedBox (shiftUp j) (shiftDown b) post) :
    ∃ folds, FoldComponent m a b folds (pre ++ (al ++ post)) ∧
      jointValue m folds (componentAlignment a b (pre ++ (al ++ post))) =
        anchorValue m a + anchorValue m b + z + editValue m pre + editValue m post +
          ∑ t, wrapperRowCost m t ⟨a t, b t⟩ (last t) (paths t) (i t) (j t) := by
  let f (t : Fin r) := (⟨a t, b t⟩ :: paths t) ++ tail t
  have g := group.geometry row
  have hnest (t : Fin r) (p : Arc) (hm : p ∈ tail t) : inside p (last t) :=
    ⟨(hinside t).1.trans_le (g.bounds t p hm).1, (g.valid t).1 p hm |>.2.1,
      (g.bounds t p hm).2.trans_lt (hinside t).2⟩
  have hreal (t : Fin r) : validFold (m.length t) (f t) ∧ HiddenChain (f t) ⟨a t, b t⟩ (last t) (paths t) := by
    apply realize_unary_path (hp t) (hab t) (g.valid t) (hnest t)
    rw [children_of_enclosed (hnest t), g.exterior, g.count]
    omega
  have hremaining (t : Fin r) (p : Arc) : p ∈ tail t ↔ p ∈ f t ∧ inside p (last t) := by
    constructor
    · intro hm
      exact ⟨List.mem_append_right _ hm, hnest t p hm⟩
    · rintro ⟨hm, hin⟩
      rcases List.mem_append.mp hm with hhead | htail
      · rcases (hreal t).2.end_inside_prefix p hhead with ht | ht
        · exact ((lt_irrefl _) (ht ▸ hin.1)).elim
        · exact (lt_asymm ht.1 hin.1).elim
      · exact htail
  have hends (t : Fin r) : endpoints (f t) = a t :: (endpoints (tail t) ++ [b t]) :=
    endpoints_hidden_chain (hreal t).1 (hreal t).2 rfl (hremaining t)
  have hshape (t : Fin r) :
      shape (f t) = (0, (endpoints (tail t)).length + 1) :: (shape (tail t)).map (offsetRanks 1) :=
    shape_hidden_chain (hreal t).1 (hreal t).2 rfl (hremaining t)
  have htop (t : Fin r) (p : Arc) (hmem : p ∈ paths t ++ tail t) : inside p ⟨a t, b t⟩ := by
    rcases List.mem_append.mp hmem with hp' | ht
    · exact (hp t).members_inside p hp'
    · have hin := hnest t p ht
      rcases unaryPath_nested (hp t) with he | he
      · rwa [he] at hin
      · exact inside_trans hin he
  have hSame : SameShape f := by
    intro t u
    have hlen : (endpoints (tail t)).length = (endpoints (tail u)).length := by
      rw [endpoints_length, endpoints_length, g.same t u]
    rw [hshape, hshape, hlen, g.same t u]
  have haBound : shiftUp (shiftDown i) = i := by
    funext t
    have ht := (hpos t).1
    simp only [shiftUp, shiftDown]
    omega
  have hjoin : alignedBox (shiftUp a) (shiftDown b) (pre ++ (al ++ post)) := by
    have hleft : alignedBox (shiftUp a) j (pre ++ al) := by
      apply aligned_concat (b := shiftDown i) _ _ hl (haBound.symm ▸ g.box)
      · intro t; have ht := (hpos t).1; simp only [shiftUp, shiftDown]; omega
      · intro t; have ht := (hpos t).2.1; simp only [shiftDown]; omega
    have hwhole : alignedBox (shiftUp a) (shiftDown b) ((pre ++ al) ++ post) := aligned_concat (b := j)
      (fun t => Nat.succ_le_succ ((hpos t).1.trans (hpos t).2.1).le)
      (fun t => Nat.le_sub_one_of_lt (hpos t).2.2) hleft hr
    simpa only [List.append_assoc] using hwhole
  have hAnch : AnchorsPresent f (componentAlignment a b (pre ++ (al ++ post))) := by
    apply wrapped_anchors hends g.same
    · simp [componentAlignment]
    · simp [componentAlignment]
    · exact anchors_mono (fun col hIn => by simp [componentAlignment, hIn]) g.anchors
  exact ⟨f, ⟨fun t => (hreal t).1, fun t => ⟨paths t ++ tail t, rfl, htop t⟩, hSame, hjoin, hAnch⟩,
    component_branch_cost m g hk (fun t => (hreal t).2) (fun _ => rfl) hnest rfl⟩

private theorem anchor_column_at_rank {r : ℕ} (row : Fin r) {f : Fin r → List Arc}
    {alignment : List (Column r)} (ha : AnchorsPresent f alignment) {pos : Positions r} {k : ℕ}
    (h : ∀ t, (endpoints (f t))[k]? = some (pos t)) : fullColumn pos ∈ alignment := by
  have hk := (List.getElem?_eq_some_iff.mp (h row)).choose
  obtain ⟨col, hc, he⟩ := ha row k hk
  have heq : col = fullColumn pos := by
    funext t
    exact (he t).trans (h t)
  exact heq ▸ hc

private theorem anchor_in_component_interior {r : ℕ} (row : Fin r) {a b c : Positions r}
    {al : List (Column r)} (h₁ : a row < c row) (h₂ : c row < b row)
    (h : fullColumn c ∈ componentAlignment a b al) : fullColumn c ∈ al := by
  rcases List.mem_cons.mp h with he | hr
  · exact (h₁.ne (Option.some.inj (congrFun he row)).symm).elim
  · rcases List.mem_append.mp hr with hmem | he
    · exact hmem
    · have he' := List.mem_singleton.mp he
      exact (h₂.ne (Option.some.inj (congrFun he' row))).elim

/-- A branching component cuts into two edit flanks and an actual ordered child group. -/
structure ComponentBranchCut {r : ℕ} (m : Model r) (a b : Positions r)
    (f : Fin r → List Arc) (mid : List (Column r)) (d : ComponentChains m.length a b f) where
  i : Positions r
  j : Positions r
  positions : ∀ t, a t < i t ∧ i t < j t ∧ j t < b t
  inside : ∀ t, (d.last t).left < i t ∧ j t < (d.last t).right
  count : ℕ
  many : 2 ≤ count
  roots : Fin r → List Arc
  pre : List (Column r)
  block : List (Column r)
  post : List (Column r)
  groupCost : Cost
  leftBox : alignedBox (shiftUp a) (shiftDown i) pre
  rightBox : alignedBox (shiftUp j) (shiftDown b) post
  group : ChildGroup m i j count d.tail roots block groupCost
  value : jointValue m f (componentAlignment a b mid) =
    anchorValue m a + anchorValue m b + groupCost + editValue m pre + editValue m post +
      ∑ t, wrapperRowCost m t ⟨a t, b t⟩ (d.last t) (d.path t) (i t) (j t)

theorem split_branching_component {r : ℕ} (row : Fin r) {m : Model r} {a b : Positions r}
    {f : Fin r → List Arc} {mid : List (Column r)} (h : FoldComponent m a b f mid)
    (d : ComponentChains m.length a b f) (hne : d.tail row ≠ []) :
    Nonempty (ComponentBranchCut m a b f mid d) := by
  classical
  have htne (t : Fin r) : d.tail t ≠ [] := by
    intro he
    exact hne (d.tails_empty_together t he row)
  let extremes (t : Fin r) := Classical.choice (forest_extremes (d.validTail t) (htne t))
  let i (t : Fin r) := (extremes t).first.left
  let j (t : Fin r) := (extremes t).last.right
  have hFirst (t : Fin r) : (extremes t).first ∈ d.tail t := (mem_exterior_roots.mp (extremes t).firstMem).1
  have hLast (t : Fin r) : (extremes t).last ∈ d.tail t := (mem_exterior_roots.mp (extremes t).lastMem).1
  have hInner (t : Fin r) : (d.last t).left < i t ∧ j t < (d.last t).right :=
    ⟨((d.remaining t _).1 (hFirst t)).2.1, ((d.remaining t _).1 (hLast t)).2.2.2⟩
  have hp (t : Fin r) : a t < i t ∧ i t < j t ∧ j t < b t := by
    have hfirst : i t < (extremes t).first.right := (d.validTail t).1 _ (hFirst t) |>.2.1
    have hright : (extremes t).first.right ≤ j t := ((extremes t).bounds _ (hFirst t)).2
    refine ⟨?_, hfirst.trans_le hright, ?_⟩
    · rcases unaryPath_nested (d.chain t).toUnaryPath with he | he
      · have hh := (hInner t).1
        rw [he] at hh
        exact hh
      · exact he.1.trans (hInner t).1
    · rcases unaryPath_nested (d.chain t).toUnaryPath with he | he
      · have hh := (hInner t).2
        rw [he] at hh
        exact hh
      · exact (hInner t).2.trans he.2.2
  have ends (t : Fin r) : endpoints (f t) = a t :: (endpoints (d.tail t) ++ [b t]) :=
    endpoints_hidden_chain (h.valid t) (d.chain t) (d.join t) (d.remaining t)
  have baseL (t : Fin r) : (endpoints (d.tail t))[0]? = some (i t) := by
    rw [← List.head?_eq_getElem?]
    exact (extremes t).headEndpoint
  have lenPos (t : Fin r) : 0 < (endpoints (d.tail t)).length :=
    (List.getElem?_eq_some_iff.mp (baseL t)).choose
  have sameLen (t u : Fin r) : (endpoints (d.tail t)).length = (endpoints (d.tail u)).length := by
    rw [endpoints_length, endpoints_length, d.sameTail t u]
  let kR := (endpoints (d.tail row)).length - 1
  have openRank (t : Fin r) : (endpoints (f t))[1]? = some (i t) := by
    rw [ends, List.getElem?_cons_succ, List.getElem?_append_left (lenPos t)]
    exact baseL t
  have closeRank (t : Fin r) : (endpoints (f t))[kR + 1]? = some (j t) := by
    have hk : kR = (endpoints (d.tail t)).length - 1 := by unfold kR; rw [sameLen row t]
    have hK : kR < (endpoints (d.tail t)).length := by have h₁ := lenPos t; omega
    rw [ends, List.getElem?_cons_succ, List.getElem?_append_left hK, hk, ← List.getLast?_eq_getElem?]
    exact (extremes t).lastEndpoint
  have hL := anchor_in_component_interior row (hp row).1 ((hp row).2.1.trans (hp row).2.2)
    (anchor_column_at_rank row h.anchors openRank)
  have hR := anchor_in_component_interior row ((hp row).1.trans (hp row).2.1) (hp row).2.2
    (anchor_column_at_rank row h.anchors closeRank)
  have hsplit (t : Fin r) : 1 ≤ shiftUp a t ∧ shiftUp a t ≤ i t ∧ i t < j t ∧ j t ≤ shiftDown b t :=
    ⟨by simp [shiftUp], (hp t).1, (hp t).2.1, Nat.le_sub_one_of_lt (hp t).2.2⟩
  obtain ⟨pre, innerAl, post, he, hpre, hmid, hpost⟩ :=
    alignment_two_anchor_split row hsplit h.box hL hR
  let block := componentAlignment i j innerAl
  have hJoined : mid = pre ++ (block ++ post) := by
    rw [he]
    simp [block, componentAlignment, List.append_assoc]
  have hbox : alignedBox i j block :=
    (alignment_anchor_block row (fun t => ⟨Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt (hp t).1),
      (hp t).2.1⟩) innerAl).2 hmid
  have hAnch : AnchorsPresent d.tail block := by
    intro t k hk
    have hindex : k + 1 < (endpoints (f t)).length := by
      rw [ends, List.length_cons, List.length_append]
      omega
    obtain ⟨col, hcol, hc⟩ := h.anchors t (k + 1) hindex
    have hcols (u : Fin r) : col u = (endpoints (d.tail u))[k]? := by
      have hu : k < (endpoints (d.tail u)).length := sameLen t u ▸ hk
      rw [hc, ends, List.getElem?_cons_succ, List.getElem?_append_left hu]
    let q := (endpoints (d.tail t))[k]
    have hvalue : col t = some q := by rw [hcols, List.getElem?_eq_getElem hk]
    have qbounds : i t ≤ q ∧ q ≤ j t := by
      obtain ⟨p, hm, hr⟩ := mem_endpoints_iff.mp (List.getElem_mem hk)
      have hmp := (mem_marked.mp hm).1
      have hrange := (extremes t).bounds p hmp
      have hlr := ((d.validTail t).1 p hmp).2.1.le
      change q = p.left ∨ q = p.right at hr
      rcases hr with he' | he'
      · exact ⟨he'.symm ▸ hrange.1, he'.symm ▸ hlr.trans hrange.2⟩
      · exact ⟨he'.symm ▸ hrange.1.trans hlr, he'.symm ▸ hrange.2⟩
    have inMiddle : col ∈ mid := by
      rcases List.mem_cons.mp hcol with hl | hr
      · have hq : q = a t := (Option.some.inj ((congrFun hl t).symm.trans hvalue)).symm
        exact ((not_lt_of_ge qbounds.1) (hq ▸ (hp t).1)).elim
      · rcases List.mem_append.mp hr with hi | ho
        · exact hi
        · have hx := List.mem_singleton.mp ho
          have hq : q = b t := (Option.some.inj ((congrFun hx t).symm.trans hvalue)).symm
          exact ((not_lt_of_ge qbounds.2) (hq ▸ (hp t).2.2)).elim
    rw [hJoined] at inMiddle
    have hmember : col ∈ block := by
      rcases List.mem_append.mp inMiddle with hL | hR
      · have hh := (aligned_position_in_box hpre hL hvalue).2
        have hi := (hp t).1
        simp only [shiftDown] at hh
        omega
      · rcases List.mem_append.mp hR with hm | hr
        · exact hm
        · have hh := (aligned_position_in_box hpost hr hvalue).1
          simp only [shiftUp] at hh
          omega
    exact ⟨col, hmember, hcols⟩
  have hS : shiftUp (shiftDown i) = i := by
    funext t
    have ht := (hp t).1
    simp only [shiftUp, shiftDown]
    omega
  have hshort : ExteriorSolution (limitModel m j) (shiftDown i) d.tail block := by
    refine ⟨?_, ?_, d.sameTail, hS.symm ▸ hbox, hAnch⟩
    · intro t
      refine ⟨fun p hm => ⟨((d.validTail t).1 p hm).1, ((d.validTail t).1 p hm).2.1,
        ((extremes t).bounds p hm).2⟩, (d.validTail t).2⟩
    · intro t p hm
      have ht : i t ≤ p.left := ((extremes t).bounds p hm).1
      have hi := (hp t).1
      simp only [shiftDown]
      omega
  have hLastRoot (t : Fin r) : (exteriorRoots (d.tail t)).getLast?.map Arc.right = some (j t) := by
    rw [(extremes t).lastRoot]
    rfl
  obtain ⟨c, n, roots, pre', centered, value, _, hpre', hj, hgroup⟩ :=
    group_from_exterior row hshort hne hLastRoot
  have hcap (t : Fin r) : j t ≤ m.length t := (hp t).2.2.le.trans (h.span.1 t).2.2
  have hG := hgroup.widen hcap
  have geom := hG.geometry row
  have hfirst : c = i := by
    funext t
    have hh := geom.leftmost t
    rw [← geom.exterior t, (extremes t).headRoot] at hh
    exact (Option.some.inj hh).symm
  have hempty : pre' = [] := by
    apply aligned_empty hpre'
    rw [hfirst, hS]
    intro t
    have hi := (hp t).1
    simp only [shiftDown]
    omega
  have hblock : block = centered := by simpa [hempty] using hj
  have hDeriv : ChildGroup m i j n d.tail roots block value := by
    rw [← hfirst, hblock]
    exact hG
  have hgeo := hDeriv.geometry row
  have hn : 2 ≤ n := by
    have hw := (d.chain row).children_at_end (d.join row) (fun p hm => ((d.remaining row p).1 hm).2)
    have hpos := List.length_pos_of_mem (extremes row).firstMem
    have hn' := (d.chain row).ends_nonunary
    rw [hw, hgeo.exterior, hgeo.count] at hn'
    rw [hgeo.exterior, hgeo.count] at hpos
    omega
  exact ⟨⟨i, j, hp, hInner, n, hn, roots, pre, block, post, value, hpre, hpost, hDeriv,
    component_branch_cost m hgeo hn d.chain d.join
      (fun t p hm => ((d.remaining t p).1 hm).2) hJoined⟩⟩
private theorem group_indices {r : ℕ} (row : Fin r) {m : Model r} {a v w b : Positions r}
    (hab : arcBox m a b) (h : ∀ t, a t < v t ∧ v t < w t ∧ w t < b t) :
    arcBox m a v ∧ arcBox m w b ∧ validBox m (shiftUp v) (shiftDown w) ∧
      width a v < width a b ∧ width w b < width a b := by
  have hleft (t : Fin r) : a t ≤ a t ∧ a t < v t ∧ v t ≤ b t :=
    ⟨le_rfl, (h t).1, ((h t).2.1.trans (h t).2.2).le⟩
  have hright (t : Fin r) : a t ≤ w t ∧ w t < b t ∧ b t ≤ b t :=
    ⟨((h t).1.trans (h t).2.1).le, (h t).2.2, le_rfl⟩
  refine ⟨arcBox_narrower hab hleft, arcBox_narrower hab hright, ?_,
    width_narrower hleft ⟨row, .inr ((h row).2.1.trans (h row).2.2)⟩,
    width_narrower hright ⟨row, .inl ((h row).1.trans (h row).2.1)⟩⟩
  intro t
  have h₁ := (h t).2.1
  have h₂ := (h t).2.2
  have hb : b t ≤ m.length t := (hab t).2.2
  simp only [shiftUp, shiftDown]
  omega

/-- Both group tables are exact within a rank bound where component values are known. -/
theorem group_exact_of_components {r : ℕ} (row : Fin r) (m : Model r) (v : Tables r)
    (hv : recurrences m v) (limit : ℕ)
    (hfold : ∀ a b, arcBox m a b → width a b ≤ limit → least (componentCosts m a b) (v.F a b))
    (a b : Positions r) (hab : arcBox m a b) (hw : width a b ≤ limit) :
    least (groupCosts m 1 a b) (v.G1 a b) ∧ least (groupCosts m 2 a b) (v.G2 a b) := by
  induction ht : width a b using Nat.strong_induction_on generalizing a b with
  | ind n ih =>
    have hF := hfold a b hab hw
    have hG2 := hv.2.2.2.2.1 a b hab
    have hG1 := hv.2.2.2.2.2.1 a b hab
    have hsubset : groupCosts m 2 a b ⊆ groupCosts m 1 a b := by
      rintro _ ⟨k, f, roots, al, hk, hproof⟩
      exact ⟨k, f, roots, al, (by omega), hproof⟩
    have two : least (groupCosts m 2 a b) (v.G2 a b) := by
      constructor
      · by_cases htop : v.G2 a b = ⊤
        · exact Set.mem_insert_iff.mpr (.inl htop)
        · obtain ⟨c, d, hcd, hval⟩ := least_member_of_ne_top hG2 htop
          obtain ⟨hL, hR, hD, hwL, hwR⟩ := group_indices row hab hcd
          have hsub := ih _ (ht ▸ hwL) a c hL (hwL.le.trans hw) rfl
          have hF' := hfold d b hR (hwR.le.trans hw)
          have hEdit := edit_table_correct m v hv.1 _ _ hD
          have hlt : v.G1 a c ≠ ⊤ := by
            intro he
            exact htop (by simp [hval, he])
          have hrt : v.F d b ≠ ⊤ := by
            intro he
            exact htop (by simp [hval, childWeight, he])
          obtain ⟨k, fl, roots, before, hk, hprev⟩ := least_member_of_ne_top hsub.1 hlt
          obtain ⟨fr, middle, hcomp, hr⟩ := least_member_of_ne_top hF' hrt
          obtain ⟨gap, hg, he⟩ := least_member_of_ne_top hEdit (edit_table_finite m v hv.1 _ _ hD)
          have hleg := ChildGroup.append hcd hprev hg hcomp
          have hvalue : v.G2 a b = v.G1 a c + editValue m gap + internalGapCharges m c d +
              (jointValue m fr (componentAlignment d b middle) + childRootCharges m d b) :=
            hval.trans (by rw [he, childWeight, hr]; rfl)
          exact Set.mem_insert_iff.mpr (.inr ⟨k + 1, fun t => fl t ++ fr t,
            fun t => roots t ++ [⟨d t, b t⟩], before ++ (gap ++ componentAlignment d b middle),
            (by omega), hvalue.symm ▸ hleg⟩)
      · intro z hz
        rcases Set.mem_insert_iff.mp hz with rfl | ⟨k, f, roots, al, hk, hsolution⟩
        · exact le_top
        cases hsolution with
        | single _ => omega
        | append hcd hprev hg hcomp =>
          rename_i c d n fl roots fr before gap middle cost
          obtain ⟨hL, hR, hD, hwL, hwR⟩ := group_indices row hab hcd
          have hsub := ih _ (ht ▸ hwL) a c hL (hwL.le.trans hw) rfl
          have hF' := hfold d b hR (hwR.le.trans hw)
          have hEdit := edit_table_correct m v hv.1 _ _ hD
          have hl := hsub.1.2 (Set.mem_insert_of_mem _ ⟨n, fl, roots, before, hprev.positive, hprev⟩)
          have hr := hF'.2 (Set.mem_insert_of_mem _ ⟨fr, middle, hcomp, rfl⟩)
          have hd := hEdit.2 (Set.mem_insert_of_mem _ ⟨gap, hg, rfl⟩)
          have hstep : v.G1 a c + v.D (shiftUp c) (shiftDown d) + internalGapCharges m c d +
              childWeight m v d b ∈ groupChoices m v a b :=
            ⟨c, d, hcd, rfl⟩
          apply (hG2.2 (Set.mem_insert_of_mem _ hstep)).trans
          exact add_le_add (add_le_add_left (add_le_add hl hd) _) (add_le_add_left hr _)
    refine ⟨?_, two⟩
    constructor
    · by_cases htop : v.G1 a b = ⊤
      · exact Set.mem_insert_iff.mpr (.inl htop)
      · rcases Set.mem_insert_iff.mp (least_member_of_ne_top hG1 htop) with hsingle | htwo
        · have hfin : v.F a b ≠ ⊤ := by
            intro he
            exact htop (by simp [hsingle, childWeight, he])
          obtain ⟨f, mid, hf, hvalue⟩ := least_member_of_ne_top hF hfin
          refine Set.mem_insert_iff.mpr (.inr ⟨1, f, fun t => [⟨a t, b t⟩],
            componentAlignment a b mid, le_rfl, ?_⟩)
          rw [hsingle, childWeight, hvalue]
          exact ChildGroup.single hf
        · have htwo' : v.G1 a b = v.G2 a b := Set.mem_singleton_iff.mp htwo
          have hfin : v.G2 a b ≠ ⊤ := fun he => htop (htwo'.trans he)
          exact Set.mem_insert_iff.mpr (.inr (htwo'.symm ▸ hsubset (least_member_of_ne_top two hfin)))
    · intro z hz
      rcases Set.mem_insert_iff.mp hz with rfl | ⟨k, f, roots, al, hk, hsolution⟩
      · exact le_top
      cases hsolution with
      | single hC =>
        rename_i middle
        have hs := hG1.2 (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
        have hf := hF.2 (Set.mem_insert_of_mem _ ⟨f, middle, hC, rfl⟩)
        exact hs.trans (add_le_add_left hf _)
      | append _ hprev _ _ =>
        have hs : v.G1 _ _ ≤ v.G2 _ _ :=
          hG1.2 (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
        exact hs.trans (two.2 (Set.mem_insert_of_mem _
          ⟨_, _, _, _, Nat.succ_le_succ hprev.positive, .append ‹_› hprev ‹_› ‹_›⟩))

private theorem component_indices {r : ℕ} (row : Fin r) {m : Model r} {a b i j : Positions r}
    (hab : arcBox m a b) (h : ∀ t, a t < i t ∧ i t < j t ∧ j t < b t) :
    arcBox m i j ∧ validBox m (shiftUp a) (shiftDown i) ∧
      validBox m (shiftUp j) (shiftDown b) ∧ width i j < width a b := by
  have hn (t : Fin r) : a t ≤ i t ∧ i t < j t ∧ j t ≤ b t :=
    ⟨(h t).1.le, (h t).2.1, (h t).2.2.le⟩
  refine ⟨arcBox_narrower hab hn, ?_, ?_, width_narrower hn ⟨row, .inl (h row).1⟩⟩
  · intro t
    obtain ⟨h₁, h₂, h₃⟩ := h t
    have h₄ : b t ≤ m.length t := (hab t).2.2
    simp only [shiftUp, shiftDown]
    omega
  · intro t
    have hj := (h t).2.2
    have hright : b t ≤ m.length t := (hab t).2.2
    simp only [shiftUp, shiftDown]
    omega

def branchingAlternative {r : ℕ} (m : Model r) (v : Tables r) (a b i j : Positions r) : Cost :=
  anchorValue m a + anchorValue m b + v.G2 i j +
    v.D (shiftUp a) (shiftDown i) + v.D (shiftUp j) (shiftDown b) +
    ∑ t, v.wrapper t ⟨a t, b t⟩ (i t) (j t)

private theorem realize_branching_alternative {r : ℕ} (row : Fin r)
    {m : Model r} {v : Tables r} (hv : recurrences m v)
    {a b i j : Positions r} (hab : arcBox m a b)
    (hp : ∀ t, a t < i t ∧ i t < j t ∧ j t < b t)
    (hg : least (groupCosts m 2 i j) (v.G2 i j)) (hfinite : branchingAlternative m v a b i j ≠ ⊤) :
    branchingAlternative m v a b i j ∈ componentCosts m a b := by
  have hGfin : v.G2 i j ≠ ⊤ := by
    intro hh
    exact hfinite (by simp [branchingAlternative, hh])
  have hWfin : (∑ t, v.wrapper t ⟨a t, b t⟩ (i t) (j t)) ≠ ⊤ := by
    intro hh
    exact hfinite (by simp [branchingAlternative, hh])
  obtain ⟨k, folds, roots, aligned, hk, group⟩ := least_member_of_ne_top hg hGfin
  have one (t : Fin r) : ∃ u path, UnaryPath ⟨a t, b t⟩ u path ∧
      u.left < i t ∧ j t < u.right ∧
      v.wrapper t ⟨a t, b t⟩ (i t) (j t) =
        wrapperRowCost m t ⟨a t, b t⟩ u path (i t) (j t) :=
    least_member_of_ne_top (wrapper_table_correct m v hv.2.1 hv.2.2.2.1
      t ⟨a t, b t⟩ (i t) (j t) (hab t) (hp t).1 (hp t).2.1.le (hp t).2.2)
      (WithTop.sum_ne_top.mp hWfin t (Finset.mem_univ t))
  choose last paths hpath hleft hright hwrap using one
  obtain ⟨_, hleftBox, hrightBox, _⟩ := component_indices row hab hp
  obtain ⟨pre, hpre, hvalPre⟩ := least_member_of_ne_top
    (edit_table_correct m v hv.1 _ _ hleftBox) (edit_table_finite m v hv.1 _ _ hleftBox)
  obtain ⟨post, hpost, hvalPost⟩ := least_member_of_ne_top
    (edit_table_correct m v hv.1 _ _ hrightBox) (edit_table_finite m v hv.1 _ _ hrightBox)
  obtain ⟨f, hf, hscore⟩ := wrap_child_group row hab hp group hk last paths hpath
    (fun t => ⟨hleft t, hright t⟩) hpre hpost
  have hs : (∑ t, v.wrapper t ⟨a t, b t⟩ (i t) (j t)) =
      ∑ t, wrapperRowCost m t ⟨a t, b t⟩ (last t) (paths t) (i t) (j t) :=
    Finset.sum_congr rfl (fun t _ => hwrap t)
  refine ⟨f, pre ++ (aligned ++ post), hf, ?_⟩
  unfold branchingAlternative
  rw [hscore, hs, hvalPre, hvalPost]
  rfl

private theorem branching_component_lower {r : ℕ} (row : Fin r)
    {m : Model r} {v : Tables r} (hv : recurrences m v)
    {a b : Positions r} (hab : arcBox m a b) {f : Fin r → List Arc} {mid : List (Column r)}
    {d : ComponentChains m.length a b f} (c : ComponentBranchCut m a b f mid d)
    (hg : least (groupCosts m 2 c.i c.j) (v.G2 c.i c.j)) :
    v.F a b ≤ jointValue m f (componentAlignment a b mid) := by
  have hGroup := hg.2 (Set.mem_insert_of_mem _ ⟨c.count, d.tail, c.roots, c.block, c.many, c.group⟩)
  have hWrap (t : Fin r) :
      v.wrapper t ⟨a t, b t⟩ (c.i t) (c.j t) ≤
        wrapperRowCost m t ⟨a t, b t⟩ (d.last t) (d.path t) (c.i t) (c.j t) := by
    have hh := wrapper_table_correct m v hv.2.1 hv.2.2.2.1 t ⟨a t, b t⟩ (c.i t) (c.j t)
      (hab t) (c.positions t).1 (c.positions t).2.1.le (c.positions t).2.2
    exact hh.2 (Set.mem_insert_of_mem _ ⟨d.last t, d.path t, (d.chain t).toUnaryPath,
      (c.inside t).1, (c.inside t).2, rfl⟩)
  have hSum := Finset.sum_le_sum (s := Finset.univ) (fun t _ => hWrap t)
  obtain ⟨_, hleft, hright, _⟩ := component_indices row hab c.positions
  have hL := (edit_table_correct m v hv.1 _ _ hleft).2
    (Set.mem_insert_of_mem _ ⟨c.pre, c.leftBox, rfl⟩)
  have hR := (edit_table_correct m v hv.1 _ _ hright).2
    (Set.mem_insert_of_mem _ ⟨c.post, c.rightBox, rfl⟩)
  have hchoice : branchingAlternative m v a b c.i c.j ∈ foldChoices m v a b :=
    Set.mem_insert_of_mem _ ⟨c.i, c.j, c.positions, rfl⟩
  apply ((hv.2.2.2.2.2.2.1 a b hab).2 (Set.mem_insert_of_mem _ hchoice)).trans
  rw [c.value]
  exact add_le_add (add_le_add (add_le_add (add_le_add_right hGroup _) hL) hR) hSum

/-- A table satisfying the recurrences computes the least cost of each full folded component. -/
theorem components_exact {r : ℕ} (row : Fin r) (m : Model r) (v : Tables r)
    (hv : recurrences m v) (a b : Positions r) (hab : arcBox m a b) :
    least (componentCosts m a b) (v.F a b) := by
  induction hw : width a b using Nat.strong_induction_on generalizing a b with
  | ind w ih =>
    have hF := hv.2.2.2.2.2.2.1 a b hab
    have child {i j : Positions r} (hp : ∀ t, a t < i t ∧ i t < j t ∧ j t < b t) :
        least (groupCosts m 2 i j) (v.G2 i j) := by
      obtain ⟨hBox, _, _, hlt⟩ := component_indices row hab hp
      exact (group_exact_of_components row m v hv (width i j)
        (fun c d hd hle => ih _ (hw ▸ hle.trans_lt hlt) c d hd rfl)
        i j hBox le_rfl).2
    constructor
    · by_cases htop : v.F a b = ⊤
      · exact Set.mem_insert_iff.mpr (.inl htop)
      · rcases Set.mem_insert_iff.mp (least_member_of_ne_top hF htop) with hterminal | ⟨i, j, hp, he⟩
        · have hfin : terminalAlternative m v a b ≠ ⊤ := fun hh => htop (hterminal.trans hh)
          obtain ⟨f, mid, hf, hcost⟩ := realize_terminal_alternative hv hab hfin
          exact Set.mem_insert_iff.mpr (.inr ⟨f, mid, hf, hterminal.trans hcost⟩)
        · have heq : v.F a b = branchingAlternative m v a b i j := he
          have hfin : branchingAlternative m v a b i j ≠ ⊤ := fun hh => htop (heq.trans hh)
          obtain ⟨f, mid, hf, hcost⟩ := realize_branching_alternative row hv hab hp (child hp) hfin
          exact Set.mem_insert_iff.mpr (.inr ⟨f, mid, hf, heq.trans hcost⟩)
    · intro z hz
      rcases Set.mem_insert_iff.mp hz with rfl | ⟨folds, mid, hsol, rfl⟩
      · exact le_top
      obtain ⟨d⟩ := component_chains hsol
      by_cases hnil : d.tail row = []
      · exact terminal_components_lower hv hab hsol d (d.tails_empty_together row hnil)
      · obtain ⟨c⟩ := split_branching_component row hsol d hnil
        exact branching_component_lower row hv hab c (child c.positions)

theorem tables_exact {r : ℕ} (rows : 2 ≤ r) (m : Model r) :
    (∃ v, recurrences m v) ∧
    ∀ v, recurrences m v →
      least {z | ∃ folds alignment, admissible m folds alignment ∧
          z = jointValue m folds alignment} (v.exterior (fun _ => 0)) ∧
      (v.exterior (fun _ => 0) ≠ ⊤ →
        ∃ folds alignment, admissible m folds alignment ∧
          jointValue m folds alignment = v.exterior (fun _ => 0)) := by
  refine ⟨recurrence_tables_exist rows m, ?_⟩
  intro v hv
  have hcomponents := components_exact ⟨0, by omega⟩ m v hv
  have hzero := exterior_exact_of_components ⟨0, by omega⟩ m v hv hcomponents (fun _ => 0) (by simp)
  have hwhole : least {z | ∃ folds alignment, admissible m folds alignment ∧
      z = jointValue m folds alignment} (v.exterior (fun _ => 0)) := by
    simpa only [exteriorCosts, exterior_zero_iff] using hzero
  refine ⟨hwhole, fun hn => ?_⟩
  rcases Set.mem_insert_iff.mp hwhole.1 with htop | ⟨folds, alignment, ha, he⟩
  · exact (hn htop).elim
  · exact ⟨folds, alignment, ha, he.symm⟩

/-- Upper counts of table entries and recurrence alternatives. -/
def storageBound (r n : ℕ) : ℕ :=
  4 * (n + 1) ^ (2 * r) + r * (2 * (n + 1) ^ 4 + (n + 1) ^ 2) + (n + 1) ^ r

def workBound (r n : ℕ) : ℕ :=
  (2 ^ r + 3) * (n + 1) ^ (2 * r) + 2 * (n + 1) ^ (4 * r) +
    r * (2 * (n + 1) ^ 6 + (n + 1) ^ 4) + (n + 1) ^ (3 * r) + (n + 1) ^ r

theorem recurrence_exponents (r n : ℕ) (rows : 2 ≤ r) :
    storageBound r n ≤ (5 + 3 * r) * (n + 1) ^ (2 * r) ∧
    workBound r n ≤ (2 ^ r + 7 + 3 * r) * (n + 1) ^ (4 * r) := by
  have pow₂ {k : ℕ} (hk : k ≤ 2 * r) : (n + 1) ^ k ≤ (n + 1) ^ (2 * r) :=
    Nat.pow_le_pow_right (by omega) hk
  have pow₄ {k : ℕ} (hk : k ≤ 4 * r) : (n + 1) ^ k ≤ (n + 1) ^ (4 * r) :=
    Nat.pow_le_pow_right (by omega) hk
  constructor
  · have h₄ := pow₂ (show 4 ≤ 2 * r by omega)
    have h₂ := pow₂ (show 2 ≤ 2 * r by omega)
    have hr := pow₂ (show r ≤ 2 * r by omega)
    have hrow := Nat.mul_le_mul_left r (Nat.add_le_add (Nat.mul_le_mul_left 2 h₄) h₂)
    calc
      storageBound r n ≤
          4 * (n + 1) ^ (2 * r) + r * (2 * (n + 1) ^ (2 * r) + (n + 1) ^ (2 * r)) +
            (n + 1) ^ (2 * r) := Nat.add_le_add (Nat.add_le_add_left hrow _) hr
      _ = _ := by ring
  · have h₆ := pow₄ (show 6 ≤ 4 * r by omega)
    have h₄ := pow₄ (show 4 ≤ 4 * r by omega)
    have hrow := Nat.mul_le_mul_left r (Nat.add_le_add (Nat.mul_le_mul_left 2 h₆) h₄)
    have hmain := Nat.mul_le_mul_left (2 ^ r + 3) (pow₄ (show 2 * r ≤ 4 * r by omega))
    calc
      workBound r n ≤
          (2 ^ r + 3) * (n + 1) ^ (4 * r) + 2 * (n + 1) ^ (4 * r) +
            r * (2 * (n + 1) ^ (4 * r) + (n + 1) ^ (4 * r)) +
            (n + 1) ^ (4 * r) + (n + 1) ^ (4 * r) :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right hmain _) hrow)
          (pow₄ (show 3 * r ≤ 4 * r by omega))) (pow₄ (show r ≤ 4 * r by omega))
      _ = _ := by ring

/-- The terminal labels and edge-cost sum for Sankoff's specified phylogeny. -/
structure PhylogenyCost (r w : ℕ) where
  edgeList : List (Fin w × Fin w)
  terminal : Fin r → Fin w
  substitution : ℝ
  indel : ℝ

abbrev Assignment (w : ℕ) := Fin w → Option (Fin 4)

def assignmentCost {r w : ℕ} (tree : PhylogenyCost r w) (a : Assignment w) : ℝ :=
  (tree.edgeList.map (fun edge =>
    if a edge.1 = a edge.2 then 0
    else if (a edge.1).isNone || (a edge.2).isNone then tree.indel
    else tree.substitution)).sum

def correctTerminalLabels {r w : ℕ} (tree : PhylogenyCost r w)
    (col : Fin r → Option (Fin 4)) (a : Assignment w) : Prop :=
  ∀ t, a (tree.terminal t) = col t

theorem reconstruct_ancestral_columns {r w : ℕ} (m : Model r)
    (tree : PhylogenyCost r w) (alignment : List (Column r))
    (scoreIsMinimum : ∀ col, IsLeast
      {z | ∃ a, correctTerminalLabels tree col a ∧ z = assignmentCost tree a}
      (m.columnCost col)) :
    ∃ assignments : List (Assignment w),
      List.Forall₂ (fun col a =>
        let labels := fun t => (col t).map (m.symbol t)
        correctTerminalLabels tree labels a ∧ assignmentCost tree a = m.columnCost labels)
        alignment assignments := by
  induction alignment with
  | nil => exact ⟨[], .nil⟩
  | cons col rest ih =>
    obtain ⟨assignments, halign⟩ := ih
    obtain ⟨a, hlabel, hcost⟩ := (scoreIsMinimum (fun t => (col t).map (m.symbol t))).1
    exact ⟨a :: assignments, .cons ⟨hlabel, hcost.symm⟩ halign⟩

def witnessA : List Arc := [⟨1, 16⟩, ⟨3, 8⟩]
def witnessB : List Arc := [⟨1, 16⟩, ⟨10, 15⟩]

def unpairedIn (f : List Arc) (p : Arc) (i : ℕ) : Prop :=
  p.left < i ∧ i < p.right ∧ ∀ c ∈ children f p, i < c.left ∨ c.right < i

theorem identity_crosses_loops :
    validFold 16 witnessA ∧ validFold 16 witnessB ∧
    shape witnessA = shape witnessB ∧
    endpoints witnessA = [1, 16] ∧ endpoints witnessB = [1, 16] ∧
    unpairedIn witnessA ⟨1, 16⟩ 2 ∧ unpairedIn witnessA ⟨1, 16⟩ 11 ∧
    unpairedIn witnessB ⟨1, 16⟩ 2 ∧ unpairedIn witnessB ⟨10, 15⟩ 11 ∧
    ¬ ∃ i, unpairedIn witnessA ⟨3, 8⟩ i ∧ unpairedIn witnessB ⟨10, 15⟩ i := by
  have hchildA : children witnessA ⟨1, 16⟩ = [⟨3, 8⟩] := by
    norm_num [children, witnessA, directChild, inside, List.exists_mem_cons]
  have hchildB : children witnessB ⟨1, 16⟩ = [⟨10, 15⟩] := by
    norm_num [children, witnessB, directChild, inside, List.exists_mem_cons]
  have hinnerB : children witnessB ⟨10, 15⟩ = [] := by
    norm_num [children, witnessB, directChild, inside, List.exists_mem_cons]
  have hmarkedA : marked witnessA = [⟨1, 16⟩] := by
    have h := hchildA
    unfold witnessA at h
    norm_num [marked, witnessA, directChild, inside, h, List.exists_mem_cons]
  have hmarkedB : marked witnessB = [⟨1, 16⟩] := by
    have h := hchildB
    unfold witnessB at h
    norm_num [marked, witnessB, directChild, inside, h, List.exists_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [validFold, witnessA, validArc, List.pairwise_cons]
  · norm_num [validFold, witnessB, validArc, List.pairwise_cons]
  · norm_num [shape, endpoints, hmarkedA, hmarkedB]
  · norm_num [endpoints, hmarkedA]
  · norm_num [endpoints, hmarkedB]
  · norm_num [unpairedIn, hchildA]
  · norm_num [unpairedIn, hchildA]
  · norm_num [unpairedIn, hchildB]
  · norm_num [unpairedIn, hinnerB]
  · rintro ⟨i, hi, hj⟩
    have h₁ : i < 8 := hi.2.1
    have h₂ : 10 < i := hj.1
    omega

end

end SankoffLoopsChallenge
