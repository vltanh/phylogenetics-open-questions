module

public import ConcatenationNNI.Defs

@[expose] public section

noncomputable section
namespace ConcatenationNNI

@[ext] theorem Stats.ext' {s t : Stats}
    (ha : s.a = t.a) (hb : s.b = t.b) (hc : s.c = t.c) (hm : s.mean = t.mean) :
    s = t := by
  cases s
  cases t
  simp_all

theorem sumStats_append (xs ys : List Sample) :
    sumStats (xs ++ ys) = statsAdd (sumStats xs) (sumStats ys) := by
  induction xs with
  | nil => ext <;> simp [sumStats, statsAdd, statsZero]
  | cons x xs ih =>
      simp only [List.cons_append, sumStats, ih]
      ext <;> simp only [statsAdd] <;> ring

theorem mergeStats_zero_left (t : Stats) : mergeStats statsZero t = statsZero := by
  ext <;> simp [mergeStats, statsZero, mass]

theorem mergeStats_zero_right (s : Stats) : mergeStats s statsZero = statsZero := by
  ext <;> simp [mergeStats, statsZero, mass]

theorem mergeStats_add_left (s t u : Stats) :
    mergeStats (statsAdd s t) u = statsAdd (mergeStats s u) (mergeStats t u) := by
  ext <;> simp only [mergeStats, statsAdd, mass] <;> ring

theorem mergeStats_add_right (s t u : Stats) :
    mergeStats s (statsAdd t u) = statsAdd (mergeStats s t) (mergeStats s u) := by
  ext <;> simp only [mergeStats, statsAdd, mass] <;> ring

/-- The nine deterministic Fitch root-set cases, with arbitrary accumulated costs. -/
theorem atom_blend (x y : Sample) :
    atom (blend x y) = mergeStats (atom x) (atom y) := by
  rcases x with ⟨⟨sx, nx⟩, wx⟩
  rcases y with ⟨⟨sy, ny⟩, wy⟩
  cases sx <;> cases sy <;> ext <;>
    simp [atom, blend, mergeSummary, mergeState, increment, mergeStats, mass,
      Nat.cast_add] <;> ring

theorem sumStats_map_blend (x : Sample) (ys : List Sample) :
    sumStats (ys.map (blend x)) = mergeStats (atom x) (sumStats ys) := by
  induction ys with
  | nil => simp only [List.map_nil, sumStats, mergeStats_zero_right]
  | cons y ys ih =>
      simp only [List.map_cons, sumStats, atom_blend, ih, mergeStats_add_right]

theorem sumStats_product (xs ys : List Sample) :
    sumStats (xs.flatMap fun x => ys.map (blend x)) =
      mergeStats (sumStats xs) (sumStats ys) := by
  induction xs with
  | nil => simp only [List.flatMap_nil, sumStats, mergeStats_zero_left]
  | cons x xs ih =>
      simp only [List.flatMap_cons, sumStats_append, sumStats_map_blend, ih,
        sumStats, mergeStats_add_left]

/-- Paper Lemma 2.1: the compact recurrence computes the actual exhaustive Fitch average. -/
theorem stats_eq_enumeration (T : Tree) (p q : ℝ) :
    stats T p q = sumStats (data T p q) := by
  induction T with
  | tip => ext <;> simp [stats, data, sumStats, atom, statsAdd, statsZero]
  | join L R ihL ihR =>
      simp only [stats, data, sumStats_product, ihL, ihR]

theorem mergeStats_mass (s t : Stats) : mass (mergeStats s t) = mass s * mass t := by
  simp only [mass, mergeStats]
  ring

theorem stats_mass (T : Tree) (p q : ℝ) :
    mass (stats T p q) = (p+q) ^ leaves T := by
  induction T with
  | tip => simp [stats, mass, leaves, add_comm]
  | join L R ihL ihR =>
      simp only [stats, mergeStats_mass, ihL, ihR, leaves, pow_add]

/-- In the probability range, the weights in the enumeration have total mass one. -/
theorem bernoulli_mass (T : Tree) (p : ℝ) :
    mass (sumStats (data T p (1-p))) = 1 := by
  rw [← stats_eq_enumeration, stats_mass]
  have hpq : p + (1-p) = 1 := by ring
  rw [hpq]
  simp

/-- Paper Lemma 2.2: a general four-subtree NNI identity. Cost/root dependence within a
subtree is retained by `Stats.mean` and cancels algebraically. -/
theorem nni_stats_identity (A B C D : Stats) :
    (mergeStats (mergeStats A C) (mergeStats B D)).mean -
      (mergeStats (mergeStats A B) (mergeStats C D)).mean =
    (A.a * D.b - A.b * D.a) * (B.a * C.b - B.b * C.a) := by
  simp only [mergeStats, mass]
  ring

/-- The NNI identity for actual tree enumerations, without normalized-weight hypotheses. -/
theorem nni_enumeration_identity (A B C D : Tree) (p q : ℝ) :
    (sumStats (data (AC_BD A B C D) p q)).mean -
      (sumStats (data (AB_CD A B C D) p q)).mean =
    ((stats A p q).a * (stats D p q).b - (stats A p q).b * (stats D p q).a) *
      ((stats B p q).a * (stats C p q).b - (stats B p q).b * (stats C p q).a) := by
  simp only [← stats_eq_enumeration, AC_BD, AB_CD, stats]
  exact nni_stats_identity _ _ _ _

theorem profile_matches_stats (T : Tree) (p q : ℝ) :
    (stats T p q).a = q * (profile T p q).A ∧
    (stats T p q).b = p * (profile T p q).B ∧
    (stats T p q).c = (profile T p q).C := by
  induction T with
  | tip => simp [stats, profile]
  | join L R ihL ihR =>
      rcases ihL with ⟨haL, hbL, hcL⟩
      rcases ihR with ⟨haR, hbR, hcR⟩
      simp only [stats, mergeStats, profile, haL, hbL, hcL, haR, hbR, hcR]
      constructor
      · ring
      constructor <;> ring

/-- Paper Theorem 3.1, exact factorization of the Bernoulli expected-score gap. -/
theorem bernoulli_gap_factorization (C D : Tree) (p : ℝ) :
    bernoulliGap C D p = p^2 * (1-p)^2 *
      ((profile C p (1-p)).A - (profile C p (1-p)).B) *
      ((profile D p (1-p)).A - (profile D p (1-p)).B) := by
  rcases profile_matches_stats C p (1-p) with ⟨haC, hbC, hcC⟩
  rcases profile_matches_stats D p (1-p) with ⟨haD, hbD, hcD⟩
  unfold bernoulliGap worse better
  rw [nni_enumeration_identity]
  simp only [stats, haC, hbC, haD, hbD]
  ring

end ConcatenationNNI
