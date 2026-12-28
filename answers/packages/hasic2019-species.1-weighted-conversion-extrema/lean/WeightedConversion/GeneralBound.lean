import WeightedConversion.GeneralReduce

namespace WeightedConversion
namespace General

variable {α : Type*} [DecidableEq α]

theorem entries_zero_of_not_below {S : Tree α} (R : History S) (U : Tree α)
    (h : ¬ Cone.Below U S) : entries U R = 0 := by
  induction R with
  | loss S =>
    have hne : S ≠ U := by intro he; subst U; exact h (.here S)
    simp [entries,hne]
  | tip a =>
    have hne : Tree.leaf a ≠ U := by intro he; subst U; exact h (.here _)
    simp [entries,hne]
  | @dup S R Q ihR ihQ =>
    have hne : S ≠ U := by intro he; subst U; exact h (.here S)
    simp [entries,hne,ihR h,ihQ h]
  | @split A B R Q ihR ihQ =>
    have hne : Tree.fork A B ≠ U := by intro he; subst U; exact h (.here _)
    have hr : ¬ Cone.Below U A := fun ht => h (.left ht)
    have hq : ¬ Cone.Below U B := fun ht => h (.right ht)
    simp [entries,hne,ihR hr,ihQ hq]

/-- Unique species taxa prevent a cell from lying in both species daughters. -/
theorem not_below_both {A B U : Tree α} (h : Disjoint A.labels B.labels)
    (ha : Cone.Below U A) : ¬ Cone.Below U B := by
  intro hb
  rcases labels_nonempty U with ⟨a,hm⟩
  exact Finset.disjoint_left.mp h (ha.labels hm) (hb.labels hm)

/-- Every duplication adds at most one entering lineage at any fixed cell. -/
theorem entries_le {S : Tree α} (R : History S) (hS : S.unique) (U : Tree α) :
    entries U R ≤ R.D+1 := by
  induction R with
  | loss S => by_cases he : S = U <;> simp [entries,he,History.D,History.dups]
  | tip a => by_cases he : Tree.leaf a = U <;> simp [entries,he,History.D,History.dups]
  | @dup S R Q ihR ihQ =>
    have hr := ihR hS
    have hq := ihQ hS
    by_cases he : S = U
    · simp [entries,he,History.D,History.dups] <;> omega
    · simp only [entries,if_neg he,History.D,History.dups,
        Multiset.card_add,Multiset.card_singleton] at *
      omega
  | @split A B R Q ihR ihQ =>
    have hr := ihR hS.1
    have hq := ihQ hS.2.1
    by_cases he : Tree.fork A B = U
    · simp [entries,he,History.D,History.dups] <;> omega
    · by_cases ha : Cone.Below U A
      · have hz := entries_zero_of_not_below Q U (not_below_both hS.2.2 ha)
        simp only [entries,if_neg he,hz,add_zero,History.D,History.dups,
          Multiset.card_add] at *
        omega
      · have hz := entries_zero_of_not_below R U ha
        simp only [entries,if_neg he,hz,zero_add,History.D,History.dups,
          Multiset.card_add] at *
        omega

theorem lostEntries_le_entries {S : Tree α} (R : History S) (U : Tree α) :
    lostEntries U R ≤ entries U R := by
  induction R with
  | loss S => rfl
  | tip a => simp [lostEntries,entries]
  | @dup S R Q ihR ihQ =>
    by_cases he : S = U
    · cases hp : (merge R.project Q.project).isSome <;> simp [lostEntries,entries,he,hp]
    · simp only [lostEntries,entries,if_neg he]
      omega
  | @split A B R Q ihR ihQ =>
    by_cases he : Tree.fork A B = U
    · cases hp : (merge R.project Q.project).isSome <;> simp [lostEntries,entries,he,hp]
    · simp only [lostEntries,entries,if_neg he]
      omega

theorem terminal_count_pos {S : Tree α} (R : History S) :
    0 < R.L+Cone.observedSize R.project := by
  induction R with
  | loss S => simp [History.L,History.losses,History.project,Cone.observedSize]
  | tip a => simp [History.L,History.losses,History.project,Cone.observedSize,Tree.size]
  | dup R Q ihR ihQ =>
    simp only [History.L,History.losses,Multiset.card_add,History.project,
      Cone.observedSize_merge] at *
    omega
  | split R Q ihR ihQ =>
    simp only [History.L,History.losses,Multiset.card_add,History.project,
      Cone.observedSize_merge] at *
    omega

theorem historyNodes_eq {S : Tree α} (R : History S) :
    historyNodes R = 2*(R.L+Cone.observedSize R.project)-1 := by
  induction R with
  | loss S => simp [historyNodes,History.L,History.losses,History.project,Cone.observedSize]
  | tip a => simp [historyNodes,History.L,History.losses,History.project,Cone.observedSize,Tree.size]
  | dup R Q ihR ihQ =>
    have hr := terminal_count_pos R
    have hq := terminal_count_pos Q
    simp only [historyNodes,History.L,History.losses,Multiset.card_add,History.project,
      Cone.observedSize_merge] at *
    omega
  | split R Q ihR ihQ =>
    have hr := terminal_count_pos R
    have hq := terminal_count_pos Q
    simp only [historyNodes,History.L,History.losses,Multiset.card_add,History.project,
      Cone.observedSize_merge] at *
    omega

/-- Every original competitor can be replaced by a capped, polynomial-size
history. The cap is on actual anonymous lineage entries in the source tree. -/
theorem bounded_capped_history {S : Tree α} (hS : S.unique) (R : History S) (P : Pairing R)
    (hLive : R.project ≠ none) (d l c : ℝ)
    (hd : 0 ≤ d) (hl : 0 ≤ l) (hc : 0 ≤ c) :
    ∃ Q : History S, ∃ J : Pairing Q,
      Q.project = R.project ∧ J.cost d l c ≤ P.cost d l c ∧
      Q.D ≤ 2*(Cone.observedSize R.project-1) ∧
      Capped Q (2*Cone.observedSize R.project-1) ∧
      historyNodes Q ≤ 2*S.size*(2*Cone.observedSize R.project-1)-1 := by
  rcases bounded_history R P hLive d l c hd hl hc with ⟨Q,J,hp,hcost,hD⟩
  have hn : 0 < Cone.observedSize R.project := by
    cases he : R.project with
    | none => exact False.elim (hLive he)
    | some G => exact size_pos G
  have hcap : Capped Q (2*Cone.observedSize R.project-1) := by
    intro U
    have he := le_trans (lostEntries_le_entries Q U) (entries_le Q hS U)
    omega
  have hleaf := Cone.leaf_budget Q
  have hmon := Nat.mul_le_mul_left S.size (by omega : Q.D+1 ≤ 2*Cone.observedSize R.project-1)
  have hs : historyNodes Q ≤ 2*S.size*(2*Cone.observedSize R.project-1)-1 := by
    rw [historyNodes_eq]
    have hb := Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 (le_trans hleaf hmon)) 1
    simpa only [Nat.mul_assoc] using hb
  exact ⟨Q,J,hp,hcost,hD,hcap,hs⟩

end General
end WeightedConversion
