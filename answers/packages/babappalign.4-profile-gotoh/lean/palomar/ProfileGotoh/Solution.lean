module

public import Mathlib

@[expose] public section

namespace ProfileGotoh

noncomputable def confidence (count rows : ℕ) : ℝ :=
  max ((count : ℝ) / (rows : ℝ)) (3 / 10)

noncomputable def columnScore {V : Type*} (f : V → V → ℝ)
    (countA rowsA countB rowsB : ℕ) (meanA meanB : V) : ℝ :=
  confidence countA rowsA * confidence countB rowsB * f meanA meanB

inductive Move
  | diag | left | right
  deriving DecidableEq

/-- Legal paths are built by appending a legal last move.
The empty path starts in the diagonal state. -/
inductive Path : Nat → Nat → Move → Type
  | empty : Path 0 0 .diag
  | diag {i j : Nat} {q : Move} : Path i j q → Path (i + 1) (j + 1) .diag
  | openLeft {i j : Nat} : Path i j .diag → Path (i + 1) j .left
  | extendLeft {i j : Nat} : Path i j .left → Path (i + 1) j .left
  | openRight {i j : Nat} : Path i j .diag → Path i (j + 1) .right
  | extendRight {i j : Nat} : Path i j .right → Path i (j + 1) .right

noncomputable def pathScore (s : Nat → Nat → ℝ) (g e : ℝ) {i j : Nat} {q : Move}
    (p : Path i j q) : ℝ :=
  match p with
  | .empty => 0
  | @Path.diag a b _ prev => pathScore s g e prev + s a b
  | .openLeft prev => pathScore s g e prev + g
  | .extendLeft prev => pathScore s g e prev + e
  | .openRight prev => pathScore s g e prev + g
  | .extendRight prev => pathScore s g e prev + e

noncomputable def optMax : List (Option ℝ) → Option ℝ
  | [] => none
  | none :: rest => optMax rest
  | some x :: rest => some (match optMax rest with
    | none => x
    | some y => max x y)

/-- Score-only form of the affine recurrence with none for unreachable states.
Input match entries are indexed by zero-based column indices. -/
noncomputable def table (s : Nat → Nat → ℝ) (g e : ℝ) :
    Nat → Nat → Move → Option ℝ
  | 0, 0, .diag => some 0
  | i + 1, j + 1, .diag =>
    (optMax [table s g e i j .diag, table s g e i j .left,
      table s g e i j .right]).map (· + s i j)
  | i + 1, j, .left =>
    optMax [(table s g e i j .diag).map (· + g),
      (table s g e i j .left).map (· + e)]
  | i, j + 1, .right =>
    optMax [(table s g e i j .diag).map (· + g),
      (table s g e i j .right).map (· + e)]
  | _, _, _ => none
termination_by i j _ => i + j
decreasing_by all_goals omega

def pathMoves {i j : Nat} {q : Move} (p : Path i j q) : List Move :=
  match p with
  | .empty => []
  | .diag prev => pathMoves prev ++ [.diag]
  | .openLeft prev => pathMoves prev ++ [.left]
  | .extendLeft prev => pathMoves prev ++ [.left]
  | .openRight prev => pathMoves prev ++ [.right]
  | .extendRight prev => pathMoves prev ++ [.right]

def popBit (xs : List Bool) : Bool × List Bool :=
  match xs with
  | [] => (false, [])
  | x :: rest => (x, rest)

/-- Project a word of profile moves to a pair of row masks.
Double-gap columns make no visible move. -/
def project : List Move → List Bool → List Bool → List Move
  | [], _, _ => []
  | move :: rest, a, b =>
    let (x, nextA) := if move = .right then (false, a) else popBit a
    let (y, nextB) := if move = .left then (false, b) else popBit b
    let projected := project rest nextA nextB
    match x, y with
    | false, false => projected
    | true, false => .left :: projected
    | false, true => .right :: projected
    | true, true => .diag :: projected

noncomputable def gapScore (g e : ℝ) (last : Move) : List Move → ℝ
  | [] => 0
  | move :: rest =>
    (if move = .diag then 0 else if move = last then e else g) + gapScore g e move rest

noncomputable def witnessScore (g e : ℝ) (moves : List Move) : ℝ :=
  let left := [[true, false, false], [true, true, true]]
  let right := [[true, false, true], [true, true, true]]
  (left.flatMap (fun a => right.map (fun b =>
    gapScore g e .diag (project moves a b)))).sum

def leftFirst : Path 3 2 .diag :=
  .diag (.diag (.openLeft .empty))

def diagFirst : Path 3 2 .diag :=
  .diag (.openLeft (.diag .empty))

end ProfileGotoh

open ProfileGotoh

namespace ProfileGotohChallenge

/-- Agreement with the profile–sequence score when the right column is a singleton. -/
theorem singleton_score {V : Type*} (f : V → V → ℝ)
    (count rows : ℕ) (meanA x : V) :
    columnScore f count rows 1 1 meanA x = confidence count rows * f meanA x := by
  have one : confidence 1 1 = 1 := by norm_num [confidence]
  simp [columnScore, one]

private theorem optMax_spec (choices : List (Option ℝ)) :
    match optMax choices with
    | none => ∀ x : ℝ, some x ∉ choices
    | some v => some v ∈ choices ∧ ∀ x : ℝ, some x ∈ choices → x ≤ v := by
  induction choices with
  | nil => simp [optMax]
  | cons first rest ih =>
    cases first with
    | none => simpa [optMax] using ih
    | some x =>
      cases h : optMax rest with
      | none =>
        rw [h] at ih
        simp [optMax, h]
        intro v hv
        exact False.elim (ih v hv)
      | some y =>
        rw [h] at ih
        rw [optMax]
        simp only [h]
        refine ⟨?_, ?_⟩
        · rcases le_total x y with hxy | hyx
          · rw [max_eq_right hxy]
            exact List.mem_cons_of_mem _ ih.1
          · rw [max_eq_left hyx]
            exact List.mem_cons_self
        · intro v hv
          rcases List.mem_cons.mp hv with heq | hrest
          · cases Option.some.inj heq
            exact le_max_left _ _
          · exact (ih.2 v hrest).trans (le_max_right _ _)

private theorem optMax_attains {choices : List (Option ℝ)} {v : ℝ}
    (h : optMax choices = some v) : some v ∈ choices := by
  have hs := optMax_spec choices
  rw [h] at hs
  exact hs.1

private theorem optMax_dominates {choices : List (Option ℝ)} {v : ℝ}
    (h : some v ∈ choices) : ∃ w, optMax choices = some w ∧ v ≤ w := by
  have hs := optMax_spec choices
  cases he : optMax choices with
  | none =>
    rw [he] at hs
    exact (hs v h).elim
  | some w =>
    rw [he] at hs
    exact ⟨w, rfl, hs.2 v h⟩

private theorem table_dominates (s : Nat → Nat → ℝ) (g e : ℝ)
    {i j : Nat} {q : Move} (p : Path i j q) :
    ∃ w, table s g e i j q = some w ∧ pathScore s g e p ≤ w := by
  induction p with
  | empty => exact ⟨0, by rw [table], le_rfl⟩
  | @diag i j q p ih =>
    obtain ⟨v, hv, hle⟩ := ih
    have hm : some v ∈ [table s g e i j .diag, table s g e i j .left,
        table s g e i j .right] := by
      cases q <;> simp [hv]
    obtain ⟨w, hw, hle'⟩ := optMax_dominates hm
    refine ⟨w + s i j, ?_, add_le_add (hle.trans hle') le_rfl⟩
    rw [table, hw]
    rfl
  | @openLeft i j p ih =>
    obtain ⟨v, hv, hle⟩ := ih
    have hm : some (v + g) ∈ [(table s g e i j .diag).map (· + g),
        (table s g e i j .left).map (· + e)] := by simp [hv]
    obtain ⟨w, hw, hle'⟩ := optMax_dominates hm
    exact ⟨w, by rw [table, hw], (add_le_add hle le_rfl).trans hle'⟩
  | @extendLeft i j p ih =>
    obtain ⟨v, hv, hle⟩ := ih
    have hm : some (v + e) ∈ [(table s g e i j .diag).map (· + g),
        (table s g e i j .left).map (· + e)] := by simp [hv]
    obtain ⟨w, hw, hle'⟩ := optMax_dominates hm
    exact ⟨w, by rw [table, hw], (add_le_add hle le_rfl).trans hle'⟩
  | @openRight i j p ih =>
    obtain ⟨v, hv, hle⟩ := ih
    have hm : some (v + g) ∈ [(table s g e i j .diag).map (· + g),
        (table s g e i j .right).map (· + e)] := by simp [hv]
    obtain ⟨w, hw, hle'⟩ := optMax_dominates hm
    exact ⟨w, by rw [table, hw], (add_le_add hle le_rfl).trans hle'⟩
  | @extendRight i j p ih =>
    obtain ⟨v, hv, hle⟩ := ih
    have hm : some (v + e) ∈ [(table s g e i j .diag).map (· + g),
        (table s g e i j .right).map (· + e)] := by simp [hv]
    obtain ⟨w, hw, hle'⟩ := optMax_dominates hm
    exact ⟨w, by rw [table, hw], (add_le_add hle le_rfl).trans hle'⟩

private theorem table_attains (s : Nat → Nat → ℝ) (g e : ℝ)
    (i j : Nat) (q : Move) (w : ℝ) (h : table s g e i j q = some w) :
    ∃ p : Path i j q, pathScore s g e p = w := by
  match i, j, q with
  | 0, 0, .diag =>
    rw [table] at h
    exact ⟨.empty, Option.some.inj h⟩
  | i + 1, j + 1, .diag =>
    rw [table] at h
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
    have hm := optMax_attains hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm | hm
    · obtain ⟨p, rfl⟩ := table_attains s g e i j .diag v hm.symm
      exact ⟨.diag p, rfl⟩
    · obtain ⟨p, rfl⟩ := table_attains s g e i j .left v hm.symm
      exact ⟨.diag p, rfl⟩
    · obtain ⟨p, rfl⟩ := table_attains s g e i j .right v hm.symm
      exact ⟨.diag p, rfl⟩
  | i + 1, j, .left =>
    rw [table] at h
    have hm := optMax_attains h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm
    · obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hm.symm
      obtain ⟨p, rfl⟩ := table_attains s g e i j .diag v hv
      exact ⟨.openLeft p, rfl⟩
    · obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hm.symm
      obtain ⟨p, rfl⟩ := table_attains s g e i j .left v hv
      exact ⟨.extendLeft p, rfl⟩
  | i, j + 1, .right =>
    rw [table] at h
    have hm := optMax_attains h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm
    · obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hm.symm
      obtain ⟨p, rfl⟩ := table_attains s g e i j .diag v hv
      exact ⟨.openRight p, rfl⟩
    · obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hm.symm
      obtain ⟨p, rfl⟩ := table_attains s g e i j .right v hv
      exact ⟨.extendRight p, rfl⟩
  | 0, _ + 1, .diag | _ + 1, 0, .diag | 0, _, .left | _, 0, .right =>
    simp [table] at h
termination_by i + j
decreasing_by all_goals omega

/-- Table entries are exactly the maximal scores of paths with the indicated
prefix lengths and final move. None is equivalent to having no legal path there. -/
theorem affine_table_exact (s : Nat → Nat → ℝ) (g e : ℝ)
    (i j : Nat) (q : Move) :
    match table s g e i j q with
    | none => ¬ Nonempty (Path i j q)
    | some v => (∃ p : Path i j q, pathScore s g e p = v) ∧
        (∀ p : Path i j q, pathScore s g e p ≤ v) := by
  split
  · rename_i h
    rintro ⟨p⟩
    obtain ⟨w, hw, _⟩ := table_dominates s g e p
    rw [h] at hw
    contradiction
  · rename_i v h
    refine ⟨table_attains s g e i j q v h, ?_⟩
    intro p
    obtain ⟨w, hw, hle⟩ := table_dominates s g e p
    rw [h] at hw
    simpa [Option.some.inj hw] using hle

private theorem pathScore_le (s u : Nat → Nat → ℝ) (g e : ℝ)
    (bound : ∀ i j, s i j ≤ u i j) {m n : Nat} {q : Move} (p : Path m n q) :
    pathScore s g e p ≤ pathScore u g e p := by
  induction p with
  | empty => rfl
  | @diag i j _ _ ih =>
    exact add_le_add ih (bound i j)
  | openLeft _ ih | extendLeft _ ih | openRight _ ih | extendRight _ ih =>
    exact add_le_add_left ih _

/-- The score-equality stopping condition certifies a true optimum. -/
theorem upper_path_certificate (s u : Nat → Nat → ℝ) (g e : ℝ)
    (bound : ∀ i j, s i j ≤ u i j) {m n : Nat} {q : Move} (p : Path m n q)
    (optimistic : ∀ (r : Move) (p' : Path m n r), pathScore u g e p' ≤ pathScore u g e p)
    (tight : pathScore s g e p = pathScore u g e p) :
    ∀ (r : Move) (p' : Path m n r), pathScore s g e p' ≤ pathScore s g e p := by
  intro r p'
  rw [tight]
  exact (pathScore_le s u g e bound p').trans (optimistic r p')

/-- At the same state (3,2,diagonal), the two legal prefixes can have
different projected opening and extension charges for the next right move. -/
theorem projected_gap_witness (g e : ℝ) :
    witnessScore g e (pathMoves leftFirst ++ [.right]) -
      witnessScore g e (pathMoves leftFirst) = 2 * e + 2 * g ∧
    witnessScore g e (pathMoves diagFirst ++ [.right]) -
      witnessScore g e (pathMoves diagFirst) = e + 3 * g := by
  constructor <;>
    simp [witnessScore, leftFirst, diagFirst, pathMoves, project, popBit, gapScore] <;> ring

end ProfileGotohChallenge
