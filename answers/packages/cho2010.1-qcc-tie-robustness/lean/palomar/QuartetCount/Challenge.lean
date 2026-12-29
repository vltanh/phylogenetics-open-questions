import Mathlib

open scoped BigOperators

namespace QuartetCountChallenge

abbrev Labels := Finset ℕ
abbrev Distance := ℕ → ℕ → ℚ

def metricOn (d : Distance) (X : Labels) : Prop :=
  (∀ a ∈ X, d a a = 0) ∧
  (∀ a ∈ X, ∀ b ∈ X, d a b = d b a ∧ (a ≠ b → 0 < d a b)) ∧
  (∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, d a b ≤ d a c + d c b)

structure Topology where
  leaves : Labels
  outgroup : ℕ
  splits : Finset Labels

def isBinary (T : Topology) : Prop :=
  T.outgroup ∈ T.leaves ∧ 4 ≤ T.leaves.card ∧
  T.splits.card = T.leaves.card - 3 ∧
  (∀ S ∈ T.splits, S ⊆ T.leaves ∧ T.outgroup ∉ S ∧
    2 ≤ S.card ∧ 2 ≤ (T.leaves \ S).card) ∧
  (∀ S ∈ T.splits, ∀ U ∈ T.splits, S ⊆ U ∨ U ⊆ S ∨ Disjoint S U)

def splitPresent (T : Topology) (S : Labels) : Prop :=
  S ∈ T.splits ∨ T.leaves \ S ∈ T.splits

def displays (T : Topology) (a b c d : ℕ) : Prop :=
  ({a, b, c, d} : Labels).card = 4 ∧ {a, b, c, d} ⊆ T.leaves ∧
  ∃ S ∈ T.splits, (a ∈ S ∧ b ∈ S ∧ c ∉ S ∧ d ∉ S) ∨
    (a ∉ S ∧ b ∉ S ∧ c ∈ S ∧ d ∈ S)

def allowedClade (T : Topology) (S : Labels) : Prop :=
  (S.card = 1 ∧ S ⊆ T.leaves.erase T.outgroup) ∨
  S ∈ T.splits ∨ S = T.leaves.erase T.outgroup

def edgeShores (T : Topology) (A B C D : Labels) : Prop :=
  A.Nonempty ∧ B.Nonempty ∧ C.Nonempty ∧ D.Nonempty ∧
  allowedClade T A ∧ allowedClade T B ∧ allowedClade T C ∧
  Disjoint A B ∧ A ∪ B ∈ T.splits ∧
  Disjoint (A ∪ B) C ∧ allowedClade T (A ∪ B ∪ C) ∧
  D = T.leaves \ (A ∪ B ∪ C)

def crossGap (d : Distance) (a b c e : ℕ) : ℚ :=
  d a c + d b e - d a b - d c e

def consistentOn (strict : Bool) (T : Topology) (d : Distance) : Prop :=
  ∀ a b c e, displays T a b c e →
    if strict then 0 < crossGap d a b c e ∧ 0 < crossGap d a b e c
    else 0 ≤ crossGap d a b c e ∧ 0 ≤ crossGap d a b e c

def consistentLocally (strict : Bool) (T : Topology) (d : Distance) : Prop :=
  ∀ A B C D, edgeShores T A B C D →
    ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, ∀ e ∈ D,
      if strict then 0 < crossGap d a b c e ∧ 0 < crossGap d a b e c
      else 0 ≤ crossGap d a b c e ∧ 0 ≤ crossGap d a b e c

def covers (d : Distance) (A B C D : Labels) : Prop :=
  ∀ a ∈ A, ∀ c ∈ C, ∃ b ∈ B, ∃ e ∈ D, 0 < crossGap d a b c e

def strictWitnesses (T : Topology) (d : Distance) : Prop :=
  ∀ A B C D, edgeShores T A B C D →
    covers d A B C D ∧ covers d A B D C ∧ covers d B A C D ∧ covers d B A D C

def supports (d : Distance) (a b c e : ℕ) : Prop :=
  0 ≤ crossGap d a b c e ∧ 0 ≤ crossGap d a b e c

noncomputable def qc (d : Distance) (X : Labels) (a b : ℕ) : ℕ := by
  classical
  exact ((((X.erase a).erase b).powersetCard 2).filter
    (fun S => ∃ c ∈ S, ∃ e ∈ S, c ≠ e ∧ supports d a b c e)).card

def qScore (d : Distance) (X : Labels) (a b : ℕ) : ℚ :=
  ((X.card : ℚ) - 2) * d a b - (∑ z ∈ X, d a z) - ∑ z ∈ X, d b z

def qccPick (d : Distance) (X : Labels) (a b : ℕ) : Prop :=
  a ∈ X ∧ b ∈ X ∧ a ≠ b ∧ ∀ i ∈ X, ∀ j ∈ X, i ≠ j →
    qc d X i j ≤ qc d X a b

def qccTieBreak (d : Distance) (X : Labels) (a b : ℕ) : Prop :=
  qccPick d X a b ∧ ∀ i j, qccPick d X i j → qScore d X a b ≤ qScore d X i j

def njPick (d : Distance) (X : Labels) (a b : ℕ) : Prop :=
  a ∈ X ∧ b ∈ X ∧ a ≠ b ∧ ∀ i ∈ X, ∀ j ∈ X, i ≠ j →
    qScore d X a b ≤ qScore d X i j

def joinedDistance (d : Distance) (a b u i j : ℕ) : ℚ :=
  if i = j then 0
  else if i = u then (d a j + d b j - d a b) / 2
  else if j = u then (d a i + d b i - d a b) / 2
  else d i j

structure State where
  current : Labels
  originalCluster : ℕ → Labels
  delta : Distance

def join (s : State) (a b u : ℕ) : State where
  current := insert u ((s.current.erase a).erase b)
  originalCluster := fun i => if i = u then s.originalCluster a ∪ s.originalCluster b
    else s.originalCluster i
  delta := joinedDistance s.delta a b u

inductive Run : State → List Labels → Prop where
  | done {s} (h : s.current.card ≤ 3) : Run s []
  | step {s a b u L} (hm : 3 < s.current.card) (hf : u ∉ s.current)
      (hq : qccPick s.delta s.current a b) (hr : Run (join s a b u) L) :
      Run s ((s.originalCluster a ∪ s.originalCluster b) :: L)

def interval (offset length : ℕ) : Labels :=
  (Finset.range length).image (fun i => i + offset)

def familyTree (r : ℕ) : Topology where
  leaves := Finset.range (2 * r + 2)
  outgroup := 2 * r
  splits := (Finset.Ico 2 (r + 1)).image (interval 0) ∪
    (Finset.Ico 2 (r + 1)).image (interval r) ∪ {insert (2 * r + 1) (interval r r)}

def familyDistance (r : ℕ) (e : ℚ) (a b : ℕ) : ℚ :=
  let i := min a b
  let j := max a b
  if i = j then 0
  else if j < r ∨ (r ≤ i ∧ j < 2 * r) then (2 : ℚ)^((j % r : ℤ) - r + 1)
  else if i = 2 * r ∧ j = 2 * r + 1 then 8 + e
  else if (i < r ∧ j = 2 * r + 1) ∨ (r ≤ i ∧ i < 2 * r ∧ j = 2 * r) then 14
  else 8

noncomputable def wrongQuartets (T : Topology) (d : Distance) : ℕ := by
  classical
  exact ((T.leaves.powersetCard 4).filter (fun S =>
    ∃ a b c e, S = {a, b, c, e} ∧ displays T a b c e ∧ ¬ supports d a b c e)).card

noncomputable def restrictedCount (d : Distance) (X : Labels) (a b : ℕ)
    (keep : Labels → Prop) : ℕ := by
  classical
  exact ((((X.erase a).erase b).powersetCard 2).filter
    (fun S => keep S ∧ ∃ c ∈ S, ∃ e ∈ S, c ≠ e ∧ supports d a b c e)).card


theorem local_consistency_iff (T : Topology) (d : Distance)
    (hT : isBinary T) (hs : ∀ a b, d a b = d b a) (strict : Bool) :
    consistentLocally strict T d ↔ consistentOn strict T d := by
  sorry

theorem witnessed_recovery (T : Topology) (d : Distance)
    (hT : isBinary T) (hs : ∀ a b, d a b = d b a)
    (hw : consistentLocally false T d) (hc : strictWitnesses T d)
    (steps : List Labels) (hr : Run ⟨T.leaves, fun a => {a}, d⟩ steps) :
    (∀ S ∈ steps, splitPresent T S) ∧
    (∀ S ∈ T.splits, S ∈ steps ∨ T.leaves \ S ∈ steps) := by
  sorry

theorem family_wrong_counts (r : ℕ) (hr : 3 ≤ r) (e : ℚ)
    (hl : -1/2 ≤ e) (hu : e ≤ 1/2) :
    isBinary (familyTree r) ∧ metricOn (familyDistance r e) (familyTree r).leaves ∧
    (0 ≤ e → consistentOn false (familyTree r) (familyDistance r e)) ∧
    (0 < e → consistentOn true (familyTree r) (familyDistance r e)) ∧
    (e < 0 → wrongQuartets (familyTree r) (familyDistance r e) = r^2) := by
  sorry

theorem family_wrong_cherries (r : ℕ) (hr : 3 ≤ r) (e : ℚ)
    (hl : -1/2 ≤ e) (hu : e ≤ 1/2) (a b : ℕ) :
    (njPick (familyDistance r e) (familyTree r).leaves a b →
      ¬ splitPresent (familyTree r) {a, b}) ∧
    (e ≤ 0 → qccTieBreak (familyDistance r e) (familyTree r).leaves a b →
      ¬ splitPresent (familyTree r) {a, b}) := by
  sorry

theorem incremental_survivor_count (s : State) (a b u i j : ℕ)
    (hu : u ∉ s.current)
    (hi : i ∈ (s.current.erase a).erase b) (hj : j ∈ (s.current.erase a).erase b)
    (hij : i ≠ j) :
    qc (join s a b u).delta (join s a b u).current i j +
      restrictedCount s.delta s.current i j (fun P => a ∈ P ∨ b ∈ P) =
    qc s.delta s.current i j +
      restrictedCount (join s a b u).delta (join s a b u).current i j (fun P => u ∈ P) := by
  sorry

end QuartetCountChallenge
