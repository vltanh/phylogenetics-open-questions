import Mathlib

/-! Literal finite profile-path witnesses.
Every finite certificate below uses `decide`, never native code.
The alphabet, score, legal paths, and complete path enumeration are explicit. -/
namespace GuideTies.Witnesses

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

inductive Letter where
  | A | B | gap
  deriving DecidableEq, Repr

inductive Step where
  | diagonal | left | right
  deriving DecidableEq, Repr

open Letter Step
abbrev Path := List Step
abbrev Columns := List (List Letter)

/-- Every move consumes one or both next columns; no double-gap move exists. -/
def legal : Nat → Nat → Path → Bool
  | 0, 0, [] => true
  | m + 1, n + 1, diagonal :: p => legal m n p
  | m + 1, n, left :: p => legal m n p
  | m, n + 1, right :: p => legal m n p
  | _, _, _ => false

/-- Complete enumeration, with terminal gaps allowed and charged normally. -/
def paths : Nat → Nat → List Path
  | 0, 0 => [[]]
  | m + 1, 0 => (paths m 0).map (left :: ·)
  | 0, n + 1 => (paths 0 n).map (right :: ·)
  | m + 1, n + 1 =>
      (paths m n).map (diagonal :: ·) ++
      (paths m (n + 1)).map (left :: ·) ++
      (paths (m + 1) n).map (right :: ·)
termination_by m n => m + n
decreasing_by all_goals omega

/-- The enumerator includes exactly the legitimate complete monotone paths. -/
theorem mem_paths_iff (m n : Nat) (p : Path) :
    p ∈ paths m n ↔ legal m n p = true := by
  induction p generalizing m n with
  | nil => cases m <;> cases n <;> simp [paths, legal, List.mem_map]
  | cons s p ih =>
      cases s <;> cases m <;> cases n <;>
        simp [paths, legal, List.mem_map, ih]

def symbolScore : Letter → Letter → Int
  | gap, gap => 0
  | gap, _ => -1
  | _, gap => -1
  | A, A => 1
  | B, B => 1
  | _, _ => 0

def columnScore (x y : List Letter) : Int :=
  (x.map fun a => (y.map fun b => symbolScore a b).sum).sum

/-- Emit the actual aligned columns, preserving every input column in order.
The fallback branches are irrelevant on legal paths. -/
def emit (a b : Nat) : Columns → Columns → Path → Columns
  | [], [], [] => []
  | x :: xs, y :: ys, diagonal :: p => (x ++ y) :: emit a b xs ys p
  | x :: xs, ys, left :: p => (x ++ List.replicate b gap) :: emit a b xs ys p
  | xs, y :: ys, right :: p => (List.replicate a gap ++ y) :: emit a b xs ys p
  | _, _, _ => []

/-- Uniform, unnormalized sum over all cross-profile row pairs. -/
def score (a b : Nat) (x y : Columns) (p : Path) : Int :=
  ((emit a b x y p).map fun c => columnScore (c.take a) (c.drop a)).sum

/-- A finite certificate of a uniquely maximizing admissible path. -/
def uniqueBest (a b : Nat) (x y : Columns) (w : Path) : Bool :=
  legal x.length y.length w &&
    (paths x.length y.length).all (fun v =>
      decide (score a b x y v ≤ score a b x y w ∧
        (score a b x y v = score a b x y w → v = w)))

/-- The certificate controls every legitimate path, not just a selected subset. -/
theorem uniqueBest_spec (a b : Nat) (x y : Columns) (w : Path)
    (hw : uniqueBest a b x y w = true) :
    legal x.length y.length w = true ∧
    ∀ v, legal x.length y.length v = true →
      score a b x y v ≤ score a b x y w ∧
        (score a b x y v = score a b x y w → v = w) := by
  obtain ⟨hlegal, hall⟩ := Bool.and_eq_true_iff.mp hw
  refine ⟨hlegal, ?_⟩
  intro v hv
  have hm := (mem_paths_iff x.length y.length v).2 hv
  have hc := (List.all_eq_true.mp hall) v hm
  exact of_decide_eq_true hc

def word0 : List Letter := [A, A, B, B, B]
def word1 : List Letter := [A, B, A, B, B]
def wordStable : List Letter := [A, B, B, A, B]
def wordUnstable : List Letter := [B, A, B, B, A]
def straight : Path := [diagonal, diagonal, diagonal, diagonal, diagonal]
def shiftedPair : Path := [left, diagonal, diagonal, diagonal, diagonal, right]
def shiftedFinal : Path := [left, diagonal, diagonal, diagonal, diagonal, diagonal]

def singleton (s : List Letter) : Columns := s.map (fun x => [x])

/-- Convert displayed equal-length rows into columns. -/
def columns (rows : List (List Letter)) : Columns :=
  (List.range (rows.headD []).length).map fun i => rows.map (fun r => r[i]?.getD gap)

/-- Restore the original labels after merging a selected pair first. -/
def reorder (order : List Nat) (cs : Columns) : Columns :=
  cs.map fun c => order.map (fun i => List.getD c i gap)

structure Case where
  first : List Letter
  second : List Letter
  remaining : List Letter
  firstPath : Path
  secondPath : Path
  order : List Nat
  expected : Columns
  deriving DecidableEq, Repr

def intermediate (c : Case) : Columns :=
  emit 1 1 (singleton c.first) (singleton c.second) c.firstPath

def output (c : Case) : Columns :=
  reorder c.order (emit 2 1 (intermediate c) (singleton c.remaining) c.secondPath)

def checked (c : Case) : Bool :=
  uniqueBest 1 1 (singleton c.first) (singleton c.second) c.firstPath &&
  (uniqueBest 2 1 (intermediate c) (singleton c.remaining) c.secondPath &&
   decide (output c = c.expected))

/-- Mathematical optimality over every complete admissible path. -/
def Optimal (a b : Nat) (x y : Columns) (p : Path) : Prop :=
  legal x.length y.length p = true ∧
  ∀ v, legal x.length y.length v = true → score a b x y v ≤ score a b x y p

/-- An arbitrary progressive run for the indicated first-pair guide.
Neither optimal path is prescribed by this predicate. -/
def GuideOutput (c : Case) (o : Columns) : Prop :=
  ∃ p q,
    Optimal 1 1 (singleton c.first) (singleton c.second) p ∧
    Optimal 2 1 (emit 1 1 (singleton c.first) (singleton c.second) p)
      (singleton c.remaining) q ∧
    o = reorder c.order
      (emit 2 1 (emit 1 1 (singleton c.first) (singleton c.second) p)
        (singleton c.remaining) q)

theorem checked_output (c : Case) (hc : checked c = true) :
    GuideOutput c (output c) ∧ ∀ o, GuideOutput c o → o = output c := by
  obtain ⟨h1, hrest⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨h2, _⟩ := Bool.and_eq_true_iff.mp hrest
  have hfirst := uniqueBest_spec 1 1 (singleton c.first) (singleton c.second) c.firstPath h1
  have hsecond := uniqueBest_spec 2 1 (intermediate c) (singleton c.remaining) c.secondPath h2
  constructor
  · refine ⟨c.firstPath, c.secondPath, ?_, ?_, rfl⟩
    · exact ⟨hfirst.1, fun v hv => (hfirst.2 v hv).1⟩
    · exact ⟨hsecond.1, fun v hv => (hsecond.2 v hv).1⟩
  · rintro o ⟨p, q, hp, hq, ho⟩
    have hpEq : p = c.firstPath :=
      (hfirst.2 p hp.1).2 (le_antisymm (hfirst.2 p hp.1).1 (hp.2 _ hfirst.1))
    subst p
    have hqEq : q = c.secondPath :=
      (hsecond.2 q hq.1).2 (le_antisymm (hsecond.2 q hq.1).1 (hq.2 _ hsecond.1))
    subst q
    exact ho

def stableOutput : Columns := columns [word0, word1, wordStable]
def unstableStraight : Columns := columns [word0, word1, wordUnstable]
def unstableShifted : Columns :=
  columns [[gap, A, A, B, B, B], [A, B, A, B, B, gap], [gap, B, A, B, B, A]]

def stableCases : List Case :=
  [⟨word0, word1, wordStable, straight, straight, [0, 1, 2], stableOutput⟩,
   ⟨word0, wordStable, word1, straight, straight, [0, 2, 1], stableOutput⟩,
   ⟨word1, wordStable, word0, straight, straight, [2, 0, 1], stableOutput⟩]

def unstableCases : List Case :=
  [⟨word0, word1, wordUnstable, straight, straight, [0, 1, 2], unstableStraight⟩,
   ⟨word0, wordUnstable, word1, straight, straight, [0, 2, 1], unstableStraight⟩,
   ⟨word1, wordUnstable, word0, shiftedPair, shiftedFinal, [2, 0, 1], unstableShifted⟩]

private def pathRows : Nat → Nat → List Path :=
  Nat.rec (motive := fun _ => Nat → List Path)
    (Nat.rec (motive := fun _ => List Path) [[]] (fun _ xs => xs.map (right :: ·)))
    (fun _ row => Nat.rec (motive := fun _ => List Path)
      ((row 0).map (left :: ·))
      (fun n ys => (row n).map (diagonal :: ·) ++
        (row (n + 1)).map (left :: ·) ++ ys.map (right :: ·)))

private theorem paths_eq_rows (m n : Nat) : paths m n = pathRows m n := by
  induction m generalizing n with
  | zero =>
    induction n with
    | zero => rw [paths]; rfl
    | succ n ih => rw [paths, ih]; rfl
  | succ m ih =>
    induction n with
    | zero => rw [paths, ih]; rfl
    | succ n ihn => rw [paths, ih, ih, ihn]; rfl

/-- Every guide has unique intermediate and final profile optima. -/
theorem all_cases_checked : (stableCases ++ unstableCases).all checked = true := by
  unfold checked uniqueBest
  simp only [paths_eq_rows]
  decide +kernel

def candidateScores (c : Case) : Int × Int :=
  (score 1 1 (singleton c.first) (singleton c.second) c.firstPath,
   score 2 1 (intermediate c) (singleton c.remaining) c.secondPath)

theorem exact_candidate_scores :
    (stableCases ++ unstableCases).map candidateScores =
      [(3, 6), (3, 6), (3, 6), (3, 4), (3, 4), (2, 4)] := by
  decide

theorem literal_path_counts : (paths 5 5).length = 1683 ∧ (paths 6 5).length = 3653 := by
  simp only [paths_eq_rows]
  decide +kernel

theorem distinct_sequences :
    [word0, word1, wordStable].Nodup ∧ [word0, word1, wordUnstable].Nodup := by
  decide

/-- The stable triple has one alignment; the unstable triple has two. -/
theorem output_difference :
    stableCases.map output = [stableOutput, stableOutput, stableOutput] ∧
    unstableCases.map output = [unstableStraight, unstableStraight, unstableShifted] ∧
    unstableStraight ≠ unstableShifted := by
  decide

/-- Each of the three unordered binary guides admits exactly the same output. -/
def FamilyStable (cs : List Case) : Prop :=
  ∃ o, ∀ c ∈ cs, GuideOutput c o ∧ ∀ v, GuideOutput c v → v = o

theorem checked_each {c : Case} (hc : c ∈ stableCases ++ unstableCases) :
    checked c = true := (List.all_eq_true.mp all_cases_checked) c hc

/-- Stability and instability concern all legal optimal progressive runs. -/
theorem stable_and_unstable : FamilyStable stableCases ∧ ¬ FamilyStable unstableCases := by
  constructor
  · refine ⟨stableOutput, ?_⟩
    intro c hc
    have hcheck := checked_each (List.mem_append_left _ hc)
    have hout := checked_output c hcheck
    have heq : output c = stableOutput := by
      have hm : output c ∈ stableCases.map output := List.mem_map_of_mem (f := output) hc
      rw [output_difference.1] at hm
      simpa using hm
    simpa [heq] using hout
  · rintro ⟨o, ho⟩
    let c0 : Case :=
      ⟨word0, word1, wordUnstable, straight, straight, [0, 1, 2], unstableStraight⟩
    let c2 : Case :=
      ⟨word1, wordUnstable, word0, shiftedPair, shiftedFinal, [2, 0, 1], unstableShifted⟩
    have h0 : c0 ∈ unstableCases := by simp [c0, unstableCases]
    have h2 : c2 ∈ unstableCases := by simp [c2, unstableCases]
    have hc0 := checked_output c0 (checked_each (List.mem_append_right _ h0))
    have hc2 := checked_output c2 (checked_each (List.mem_append_right _ h2))
    have eq0 : output c0 = o := (ho c0 h0).2 _ hc0.1
    have eq2 : output c2 = o := (ho c2 h2).2 _ hc2.1
    have eo0 : output c0 = unstableStraight := by decide
    have eo2 : output c2 = unstableShifted := by decide
    exact output_difference.2.2 (eo0.symm.trans (eq0.trans (eq2.symm.trans eo2)))

def unigram (s : List Letter) : Nat × Nat := (s.count A, s.count B)
def unigramDistance (s t : List Letter) : Nat :=
  Nat.dist (unigram s).1 (unigram t).1 + Nat.dist (unigram s).2 (unigram t).2

def distanceData (x y z : List Letter) : List Nat :=
  [unigramDistance x x, unigramDistance x y, unigramDistance x z,
   unigramDistance y x, unigramDistance y y, unigramDistance y z,
   unigramDistance z x, unigramDistance z y, unigramDistance z z]

/-- Same lengths, same composition, and identical complete input distance data. -/
theorem same_distance_data :
    [word0.length, word1.length, wordStable.length, wordUnstable.length] = [5, 5, 5, 5] ∧
    [unigram word0, unigram word1, unigram wordStable, unigram wordUnstable] =
      [(2, 3), (2, 3), (2, 3), (2, 3)] ∧
    distanceData word0 word1 wordStable = List.replicate 9 0 ∧
    distanceData word0 word1 wordUnstable = List.replicate 9 0 := by
  decide

/-- No classifier of this distance matrix can separate these two certified cases. -/
theorem no_distance_only_separator (f : List Nat → Bool) :
    ¬ (f (distanceData word0 word1 wordStable) = true ∧
       f (distanceData word0 word1 wordUnstable) = false) := by
  obtain ⟨_, _, hs, hu⟩ := same_distance_data
  rw [hs, hu]
  intro h
  have : (true : Bool) = false := h.1.symm.trans h.2
  cases this

/-- Distance data alone cannot characterize output stability even for this fixed
alphabet, scoring rule, length, composition, and three-taxon guide family. -/
theorem no_distance_only_stability_classifier (f : List Nat → Bool) :
    ¬ ((f (distanceData word0 word1 wordStable) = true ↔ FamilyStable stableCases) ∧
       (f (distanceData word0 word1 wordUnstable) = true ↔ FamilyStable unstableCases)) := by
  intro h
  have hs := h.1.2 stable_and_unstable.1
  have heq : distanceData word0 word1 wordStable = distanceData word0 word1 wordUnstable :=
    same_distance_data.2.2.1.trans same_distance_data.2.2.2.symm
  rw [heq] at hs
  exact stable_and_unstable.2 (h.2.1 hs)

end GuideTies.Witnesses
