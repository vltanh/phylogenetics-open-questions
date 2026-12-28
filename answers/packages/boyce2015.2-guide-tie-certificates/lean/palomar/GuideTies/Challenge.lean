import Mathlib

/-! Independent challenge; only its target proofs are deliberate holes. -/

namespace GuideTiesChallenge

open scoped BigOperators


abbrev Block := Finset ℕ

abbrev Partition := Finset Block

abbrev Event := Block × Block

structure Matrix where
  entry : ℕ → ℕ → ℚ
  symmetric : ∀ i j, entry i j = entry j i

def WellFormed (P : Partition) : Prop :=
  (∀ A ∈ P, A.Nonempty) ∧
  (∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B)

def average (d : Matrix) (A B : Block) : ℚ :=
  (∑ i ∈ A, ∑ j ∈ B, d.entry i j) / ((A.card : ℚ) * (B.card : ℚ))

def join (P : Partition) (A B : Block) : Partition :=
  insert (A ∪ B) ((P.erase A).erase B)

def Minimum (d : Matrix) (P : Partition) (A B : Block) : Prop :=
  A ∈ P ∧ B ∈ P ∧ A ≠ B ∧
    ∀ C ∈ P, ∀ D ∈ P, C ≠ D → average d A B ≤ average d C D

def Isolated (d : Matrix) (P : Partition) (A B : Block) : Prop :=
  ∀ C ∈ P, C ≠ A → C ≠ B →
    average d A B < average d A C ∧ average d A B < average d B C

def StrictMinimum (d : Matrix) (P : Partition) (A B : Block) : Prop :=
  Minimum d P A B ∧ Isolated d P A B

inductive Run (d : Matrix) : Partition → List Event → Prop
  | done {P} (small : P.card ≤ 1) : Run d P []
  | cons {P A B tail} (first : Minimum d P A B)
      (rest : Run d (join P A B) tail) : Run d P ((A, B) :: tail)

inductive StrictRun (d : Matrix) : Partition → List Event → Prop
  | done {P} (small : P.card ≤ 1) : StrictRun d P []
  | cons {P A B tail} (first : StrictMinimum d P A B)
      (rest : StrictRun d (join P A B) tail) : StrictRun d P ((A, B) :: tail)

def clades : List Event → Finset Block
  | [] => ∅
  | (A, B) :: tail => insert (A ∪ B) (clades tail)

def UniqueOutput (d : Matrix) (P : Partition) (H : Finset Block) : Prop :=
  ∀ trace, Run d P trace → clades trace = H

abbrev Column := Finset (ℕ × ℕ)

abbrev Profile := List Column

abbrev Profiles := Block → Profile

abbrev MergeRule := Block → Block → Profile → Profile → Profile → Prop

def keepRows (A : Block) (c : Column) : Column :=
  c.filter fun x => x.1 ∈ A

def projectRows (A : Block) : Profile → Profile
  | [] => []
  | c :: cs =>
    if keepRows A c = ∅ then projectRows A cs
    else keepRows A c :: projectRows A cs

def Supported (P : Partition) (f : Profiles) : Prop :=
  ∀ C ∈ P, projectRows C (f C) = f C

structure Progressive (M : MergeRule) : Prop where
  total : ∀ A B x y, Disjoint A B → projectRows A x = x → projectRows B y = y →
    ∃ z, M A B x y z
  preserve : ∀ A B x y z, M A B x y z →
    projectRows A z = x ∧ projectRows B z = y ∧ projectRows (A ∪ B) z = z

def storeProfile (f : Profiles) (U : Block) (z : Profile) : Profiles :=
  fun C => if C = U then z else f C

inductive Reach (d : Matrix) : Partition → Partition → Prop
  | refl {P} : Reach d P P
  | step {P Q A B} (hm : Minimum d P A B)
      (rest : Reach d (join P A B) Q) : Reach d P Q

inductive Aligned (d : Matrix) (M : MergeRule) : Partition → Profiles → List Event → Profile → Prop
  | done {A f} : Aligned d M {A} f [] (f A)
  | step {P f A B z y tail} (hm : Minimum d P A B) (hz : M A B (f A) (f B) z)
      (rest : Aligned d M (join P A B) (storeProfile f (A ∪ B) z) tail y) :
      Aligned d M P f ((A,B)::tail) y

def LocalAgreement (d : Matrix) (M : MergeRule) (P : Partition) (y : Profile) : Prop :=
  ∀ Q, Reach d P Q → ∀ A B, Minimum d Q A B →
    ∀ z, M A B (projectRows A y) (projectRows B y) z → z = projectRows (A ∪ B) y

def StableAlignment (d : Matrix) (M : MergeRule) (P : Partition) (f : Profiles)
    (y : Profile) : Prop :=
  ∀ t z, Aligned d M P f t z → z = y

def DifferentGuides (d : Matrix) (M : MergeRule) (P : Partition) (f : Profiles) : Prop :=
  ∃ s t x y, Aligned d M P f s x ∧ Aligned d M P f t y ∧ clades s ≠ clades t ∧ x ≠ y

def emergentEntry (i j : ℕ) : ℚ :=
  match min i j, max i j with
  | 0, 1 => 4
  | 0, 2 => 16
  | 0, 3 => 17
  | 1, 2 => 19
  | 1, 3 => 18
  | 2, 3 => 24
  | _, _ => 0

def emergentMatrix : Matrix where
  entry := emergentEntry
  symmetric := by
    intro i j
    simp only [emergentEntry, min_comm i j, max_comm i j]

def fourLeaves : Partition := {{0}, {1}, {2}, {3}}

def firstGuide : List Event :=
  [({0}, {1}), ({0, 1}, {2}), ({0, 1, 2}, {3})]

def secondGuide : List Event :=
  [({0}, {1}), ({0, 1}, {3}), ({0, 1, 3}, {2})]

theorem average_union_left (d : Matrix) (A B C : Block)
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (hAB : Disjoint A B) :
    average d (A ∪ B) C =
      ((A.card : ℚ) * average d A C + (B.card : ℚ) * average d B C) /
        ((A.card : ℚ) + (B.card : ℚ)):= by
  sorry

lemma lower_union_left (d : Matrix) (A B C : Block) (m : ℚ)
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (hAB : Disjoint A B)
    (ha : m ≤ average d A C) (hb : m ≤ average d B C) :
    m ≤ average d (A ∪ B) C:= by
  sorry

lemma strict_union_right (d : Matrix) (A B C : Block) (m : ℚ)
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (hBC : Disjoint B C)
    (hb : m < average d A B) (hc : m < average d A C) :
    m < average d A (B ∪ C):= by
  sorry

lemma same_or_disjoint {d : Matrix} {P : Partition} {A B C D : Block}
    (hs : StrictMinimum d P A B) (hm : Minimum d P C D) :
    (A = C ∧ B = D) ∨ (A = D ∧ B = C) ∨
      (A ≠ C ∧ A ≠ D ∧ B ≠ C ∧ B ≠ D):= by
  sorry

theorem strict_diamond {d : Matrix} {P : Partition} (hP : WellFormed P)
    {A B C D : Block} (hs : StrictMinimum d P A B) (hm : Minimum d P C D)
    (hAC : A ≠ C) (hAD : A ≠ D) (hBC : B ≠ C) (hBD : B ≠ D) :
    Minimum d (join P A B) C D ∧
    StrictMinimum d (join P C D) A B ∧
    join (join P A B) C D = join (join P C D) A B:= by
  sorry

theorem exists_run (d : Matrix) (P : Partition) (hP : WellFormed P) :
    ∃ trace, Run d P trace:= by
  sorry

theorem output_atomic {d : Matrix} {P : Partition} {trace : List Event}
    (hP : WellFormed P) (hr : Run d P trace)
    {C X : Block} (hC : C ∈ P) (hX : X ∈ clades trace) :
    C ⊆ X ∨ Disjoint C X:= by
  sorry

lemma output_not_root {d : Matrix} {P : Partition} {trace : List Event}
    (hP : WellFormed P) (hr : Run d P trace)
    {C : Block} (hC : C ∈ P) : C ∉ clades trace:= by
  sorry

theorem strip_run {d : Matrix} {P : Partition} {trace : List Event}
    (hP : WellFormed P) (hr : StrictRun d P trace)
    {C D : Block} (hm : Minimum d P C D) :
    ∃ tail, StrictRun d (join P C D) tail ∧
      clades trace = insert (C ∪ D) (clades tail):= by
  sorry

theorem strict_run_unique {d : Matrix} {P : Partition} {trace : List Event}
    (hP : WellFormed P) (hr : StrictRun d P trace) :
    UniqueOutput d P (clades trace):= by
  sorry

theorem collision_counterrun {d : Matrix} {P : Partition} (hP : WellFormed P)
    {A B C : Block} (hAB : Minimum d P A B) (hAC : Minimum d P A C)
    (hBC : B ≠ C) :
    ∃ trace, Run d P trace ∧ A ∪ B ∉ clades trace:= by
  sorry

theorem audit_iff_unique {d : Matrix} {P : Partition} {trace : List Event}
    (hP : WellFormed P) (hr : Run d P trace) :
    StrictRun d P trace ↔ UniqueOutput d P (clades trace):= by
  sorry

theorem failed_audit_witness {d : Matrix} {P : Partition} {trace : List Event}
    (hP : WellFormed P) (hr : Run d P trace) (hbad : ¬ StrictRun d P trace) :
    ∃ other, Run d P other ∧ clades other ≠ clades trace:= by
  sorry

theorem emergent_distances_distinct :
    ([emergentEntry 0 1, emergentEntry 0 2, emergentEntry 0 3,
      emergentEntry 1 2, emergentEntry 1 3, emergentEntry 2 3] : List ℚ).Nodup:= by
  sorry

theorem emergent_metric_basics :
    (∀ i ∈ ({0, 1, 2, 3} : Finset ℕ), emergentEntry i i = 0) ∧
    (∀ i ∈ ({0, 1, 2, 3} : Finset ℕ), ∀ j ∈ ({0, 1, 2, 3} : Finset ℕ),
      i ≠ j → 0 < emergentEntry i j):= by
  sorry

theorem emergent_strict_triangles :
    ∀ i ∈ ({0, 1, 2, 3} : Finset ℕ), ∀ j ∈ ({0, 1, 2, 3} : Finset ℕ),
      ∀ k ∈ ({0, 1, 2, 3} : Finset ℕ), i ≠ j → i ≠ k → j ≠ k →
        emergentEntry i j < emergentEntry i k + emergentEntry k j:= by
  sorry

theorem emergent_guides :
    Run emergentMatrix fourLeaves firstGuide ∧
    Run emergentMatrix fourLeaves secondGuide ∧
    clades firstGuide ≠ clades secondGuide:= by
  sorry

theorem project_twice {A B : Block} (hab : A ⊆ B) (y : Profile) :
    projectRows A (projectRows B y) = projectRows A y:= by
  sorry

theorem align_trace {d : Matrix} {M : MergeRule} {P : Partition} {f : Profiles}
    (hM : Progressive M) (hP : WellFormed P) (hne : P.Nonempty) (hf : Supported P f) :
    ∀ trace, Run d P trace → ∃ y, Aligned d M P f trace y:= by
  sorry

theorem recover_profile {d : Matrix} {M : MergeRule} {P : Partition} {f : Profiles}
    {y : Profile} (hM : Progressive M) (hP : WellFormed P) (hf : Supported P f)
    {t : List Event} (run : Aligned d M P f t y) : ∀ C ∈ P, projectRows C y = f C:= by
  sorry

theorem alignment_iff_local {d : Matrix} {M : MergeRule} {P : Partition} {f : Profiles}
    {y : Profile} (hM : Progressive M) (hP : WellFormed P) (hf : Supported P f)
    {t : List Event} (reference : Aligned d M P f t y) :
    StableAlignment d M P f y ↔ LocalAgreement d M P y:= by
  sorry

theorem guide_and_alignment {d : Matrix} {M : MergeRule} {P : Partition} {f : Profiles}
    {y : Profile} {t : List Event} (hM : Progressive M) (hP : WellFormed P)
    (hf : Supported P f) (reference : Aligned d M P f t y) :
    DifferentGuides d M P f ↔ ¬ StrictRun d P t ∧ ¬ LocalAgreement d M P y:= by
  sorry

end GuideTiesChallenge

namespace GuideTiesChallenge.Witnesses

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

def legal : Nat → Nat → Path → Bool
  | 0, 0, [] => true
  | m + 1, n + 1, diagonal :: p => legal m n p
  | m + 1, n, left :: p => legal m n p
  | m, n + 1, right :: p => legal m n p
  | _, _, _ => false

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

def symbolScore : Letter → Letter → Int
  | gap, gap => 0
  | gap, _ => -1
  | _, gap => -1
  | A, A => 1
  | B, B => 1
  | _, _ => 0

def columnScore (x y : List Letter) : Int :=
  (x.map fun a => (y.map fun b => symbolScore a b).sum).sum

def emit (a b : Nat) : Columns → Columns → Path → Columns
  | [], [], [] => []
  | x :: xs, y :: ys, diagonal :: p => (x ++ y) :: emit a b xs ys p
  | x :: xs, ys, left :: p => (x ++ List.replicate b gap) :: emit a b xs ys p
  | xs, y :: ys, right :: p => (List.replicate a gap ++ y) :: emit a b xs ys p
  | _, _, _ => []

def score (a b : Nat) (x y : Columns) (p : Path) : Int :=
  ((emit a b x y p).map fun c => columnScore (c.take a) (c.drop a)).sum

def uniqueBest (a b : Nat) (x y : Columns) (w : Path) : Bool :=
  legal x.length y.length w &&
    (paths x.length y.length).all (fun v =>
      decide (score a b x y v ≤ score a b x y w ∧
        (score a b x y v = score a b x y w → v = w)))

def word0 : List Letter := [A, A, B, B, B]

def word1 : List Letter := [A, B, A, B, B]

def wordStable : List Letter := [A, B, B, A, B]

def wordUnstable : List Letter := [B, A, B, B, A]

def straight : Path := [diagonal, diagonal, diagonal, diagonal, diagonal]

def shiftedPair : Path := [left, diagonal, diagonal, diagonal, diagonal, right]

def shiftedFinal : Path := [left, diagonal, diagonal, diagonal, diagonal, diagonal]

def singleton (s : List Letter) : Columns := s.map (fun x => [x])

def columns (rows : List (List Letter)) : Columns :=
  (List.range (rows.headD []).length).map fun i => rows.map (fun r => r[i]?.getD gap)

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

def Optimal (a b : Nat) (x y : Columns) (p : Path) : Prop :=
  legal x.length y.length p = true ∧
  ∀ v, legal x.length y.length v = true → score a b x y v ≤ score a b x y p

def GuideOutput (c : Case) (o : Columns) : Prop :=
  ∃ p q,
    Optimal 1 1 (singleton c.first) (singleton c.second) p ∧
    Optimal 2 1 (emit 1 1 (singleton c.first) (singleton c.second) p)
      (singleton c.remaining) q ∧
    o = reorder c.order
      (emit 2 1 (emit 1 1 (singleton c.first) (singleton c.second) p)
        (singleton c.remaining) q)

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

def candidateScores (c : Case) : Int × Int :=
  (score 1 1 (singleton c.first) (singleton c.second) c.firstPath,
   score 2 1 (intermediate c) (singleton c.remaining) c.secondPath)

def FamilyStable (cs : List Case) : Prop :=
  ∃ o, ∀ c ∈ cs, GuideOutput c o ∧ ∀ v, GuideOutput c v → v = o

def unigram (s : List Letter) : Nat × Nat := (s.count A, s.count B)

def unigramDistance (s t : List Letter) : Nat :=
  Nat.dist (unigram s).1 (unigram t).1 + Nat.dist (unigram s).2 (unigram t).2

def distanceData (x y z : List Letter) : List Nat :=
  [unigramDistance x x, unigramDistance x y, unigramDistance x z,
   unigramDistance y x, unigramDistance y y, unigramDistance y z,
   unigramDistance z x, unigramDistance z y, unigramDistance z z]

theorem mem_paths_iff (m n : Nat) (p : Path) :
    p ∈ paths m n ↔ legal m n p = true:= by
  sorry

theorem uniqueBest_spec (a b : Nat) (x y : Columns) (w : Path)
    (hw : uniqueBest a b x y w = true) :
    legal x.length y.length w = true ∧
    ∀ v, legal x.length y.length v = true →
      score a b x y v ≤ score a b x y w ∧
        (score a b x y v = score a b x y w → v = w):= by
  sorry

theorem checked_output (c : Case) (hc : checked c = true) :
    GuideOutput c (output c) ∧ ∀ o, GuideOutput c o → o = output c:= by
  sorry

theorem all_cases_checked : (stableCases ++ unstableCases).all checked = true:= by
  sorry

theorem exact_candidate_scores :
    (stableCases ++ unstableCases).map candidateScores =
      [(3, 6), (3, 6), (3, 6), (3, 4), (3, 4), (2, 4)]:= by
  sorry

theorem literal_path_counts : (paths 5 5).length = 1683 ∧ (paths 6 5).length = 3653:= by
  sorry

theorem distinct_sequences :
    [word0, word1, wordStable].Nodup ∧ [word0, word1, wordUnstable].Nodup:= by
  sorry

theorem output_difference :
    stableCases.map output = [stableOutput, stableOutput, stableOutput] ∧
    unstableCases.map output = [unstableStraight, unstableStraight, unstableShifted] ∧
    unstableStraight ≠ unstableShifted:= by
  sorry

theorem checked_each {c : Case} (hc : c ∈ stableCases ++ unstableCases) :
    checked c = true:= by
  sorry

theorem stable_and_unstable : FamilyStable stableCases ∧ ¬ FamilyStable unstableCases:= by
  sorry

theorem same_distance_data :
    [word0.length, word1.length, wordStable.length, wordUnstable.length] = [5, 5, 5, 5] ∧
    [unigram word0, unigram word1, unigram wordStable, unigram wordUnstable] =
      [(2, 3), (2, 3), (2, 3), (2, 3)] ∧
    distanceData word0 word1 wordStable = List.replicate 9 0 ∧
    distanceData word0 word1 wordUnstable = List.replicate 9 0:= by
  sorry

theorem no_distance_only_separator (f : List Nat → Bool) :
    ¬ (f (distanceData word0 word1 wordStable) = true ∧
       f (distanceData word0 word1 wordUnstable) = false):= by
  sorry

theorem no_distance_only_stability_classifier (f : List Nat → Bool) :
    ¬ ((f (distanceData word0 word1 wordStable) = true ↔ FamilyStable stableCases) ∧
       (f (distanceData word0 word1 wordUnstable) = true ↔ FamilyStable unstableCases)):= by
  sorry

end GuideTiesChallenge.Witnesses
