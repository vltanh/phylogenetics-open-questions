import WeightedConversion.ConeNormalize

namespace WeightedConversion
namespace Cone

variable {α : Type*} [DecidableEq α]

theorem Below.labels {T S : Tree α} (h : Below T S) : T.labels ⊆ S.labels := by
  induction h with
  | here => exact Finset.Subset.refl _
  | left h ih => exact Finset.Subset.trans ih Finset.subset_union_left
  | right h ih => exact Finset.Subset.trans ih Finset.subset_union_right

theorem project_none_cover {S : Tree α} (R : History S) (h : R.project = none) :
    cover R = (false,false) := by
  induction R with
  | loss S => rfl
  | tip a => simp [History.project] at h
  | dup R Q ihR ihQ =>
    have hp := (merge_none_iff R.project Q.project).mp h
    simp [cover,ihR hp.1,ihQ hp.2]
  | split R Q ihR ihQ =>
    have hp := (merge_none_iff R.project Q.project).mp h
    simp [cover,hp.1,hp.2]

theorem spans_live {S : Tree α} (R : History S) (h : spans R) : R.project ≠ none := by
  intro hp
  have hc := project_none_cover R hp
  simpa [hc] using h.1

theorem live_labels {S : Tree α} (R : History S) (h : R.project ≠ none) :
    (optionLabels R.project).Nonempty := by
  cases hp : R.project with
  | none => exact False.elim (h hp)
  | some G => simpa only [optionLabels] using labels_nonempty G

theorem left_cover_witness {S : Tree α} (R : History S) {A B : Tree α}
    (hS : S = .fork A B) (h : (cover R).1 = true) :
    ∃ a, a ∈ optionLabels R.project ∧ a ∈ A.labels := by
  induction R generalizing A B with
  | loss S => simp [cover] at h
  | tip a => cases hS
  | dup R Q ihR ihQ =>
    have hh : (cover R).1 = true ∨ (cover Q).1 = true := by simpa [cover] using h
    rcases hh with hr | hq
    · rcases ihR hS hr with ⟨a,ha,hA⟩
      refine ⟨a,?_,hA⟩
      simpa only [History.project,labels_merge] using Finset.mem_union.mpr (Or.inl ha)
    · rcases ihQ hS hq with ⟨a,ha,hA⟩
      refine ⟨a,?_,hA⟩
      simpa only [History.project,labels_merge] using Finset.mem_union.mpr (Or.inr ha)
  | @split C D R Q ihR ihQ =>
    rcases Tree.fork.inj hS with ⟨rfl,rfl⟩
    have hp : R.project ≠ none := by
      intro hp
      simp [cover,hp] at h
    rcases live_labels R hp with ⟨a,ha⟩
    refine ⟨a,?_,project_labels_subset R ha⟩
    simpa only [History.project,labels_merge] using Finset.mem_union.mpr (Or.inl ha)

theorem right_cover_witness {S : Tree α} (R : History S) {A B : Tree α}
    (hS : S = .fork A B) (h : (cover R).2 = true) :
    ∃ a, a ∈ optionLabels R.project ∧ a ∈ B.labels := by
  induction R generalizing A B with
  | loss S => simp [cover] at h
  | tip a => cases hS
  | dup R Q ihR ihQ =>
    have hh : (cover R).2 = true ∨ (cover Q).2 = true := by simpa [cover] using h
    rcases hh with hr | hq
    · rcases ihR hS hr with ⟨a,ha,hB⟩
      refine ⟨a,?_,hB⟩
      simpa only [History.project,labels_merge] using Finset.mem_union.mpr (Or.inl ha)
    · rcases ihQ hS hq with ⟨a,ha,hB⟩
      refine ⟨a,?_,hB⟩
      simpa only [History.project,labels_merge] using Finset.mem_union.mpr (Or.inr ha)
  | @split C D R Q ihR ihQ =>
    rcases Tree.fork.inj hS with ⟨rfl,rfl⟩
    have hp : Q.project ≠ none := by
      intro hp
      simp [cover,hp] at h
    rcases live_labels Q hp with ⟨a,ha⟩
    refine ⟨a,?_,project_labels_subset Q ha⟩
    simpa only [History.project,labels_merge] using Finset.mem_union.mpr (Or.inr ha)

/-- The local spanning test means the literal lowest common ancestor of the
observed taxa, not an independently postulated normal-form condition. -/
theorem spanning_is_lca {S : Tree α} (R : History S) (hS : S.unique)
    (h : spans R) : IsLca S (optionLabels R.project) := by
  refine ⟨live_labels R (spans_live R h),project_labels_subset R,?_⟩
  intro T hT hsub
  cases S with
  | leaf a => cases hT; rfl
  | fork A B =>
    rcases left_cover_witness R rfl h.1 with ⟨a,ha,hA⟩
    rcases right_cover_witness R rfl h.2 with ⟨b,hb,hB⟩
    cases hT with
    | here => rfl
    | left ht =>
      exact False.elim (Finset.disjoint_left.mp hS.2.2 (ht.labels (hsub hb)) hB)
    | right ht =>
      exact False.elim (Finset.disjoint_left.mp hS.2.2 hA (ht.labels (hsub ha)))

/-- If one daughter is unoccupied, every observed taxon lies in the other
daughter. This is a property of the actual history constructors. -/
theorem missing_cover_subset {S : Tree α} (R : History S) {A B : Tree α}
    (hS : S = .fork A B) :
    ((cover R).1 = false → optionLabels R.project ⊆ B.labels) ∧
    ((cover R).2 = false → optionLabels R.project ⊆ A.labels) := by
  induction R generalizing A B with
  | loss S => simp [History.project,optionLabels]
  | tip a => cases hS
  | dup R Q ihR ihQ =>
    constructor
    · intro h
      have hh : (cover R).1 = false ∧ (cover Q).1 = false := by
        simpa [cover] using h
      simpa only [History.project,labels_merge] using
        Finset.union_subset ((ihR hS).1 hh.1) ((ihQ hS).1 hh.2)
    · intro h
      have hh : (cover R).2 = false ∧ (cover Q).2 = false := by
        simpa [cover] using h
      simpa only [History.project,labels_merge] using
        Finset.union_subset ((ihR hS).2 hh.1) ((ihQ hS).2 hh.2)
  | @split C D R Q ihR ihQ =>
    rcases Tree.fork.inj hS with ⟨rfl,rfl⟩
    constructor
    · intro h
      have hp : R.project = none := by
        cases he : R.project <;> simp_all [cover]
      simpa only [History.project,hp,merge] using project_labels_subset Q
    · intro h
      have hp : Q.project = none := by
        cases he : Q.project <;> simp_all [cover]
      simpa only [History.project,hp,merge_none_right] using project_labels_subset R

/-- Literal LCA minimality forces occupancy of both species daughters. -/
theorem is_lca_spans {S : Tree α} (R : History S)
    (h : IsLca S (optionLabels R.project)) : spans R := by
  have hp : R.project ≠ none := by
    intro hp
    simpa [hp,optionLabels] using h.1
  cases S with
  | leaf a => exact leaf_live_spans R ⟨a,rfl⟩ hp
  | fork A B =>
    have hf := missing_cover_subset R rfl
    constructor
    · cases he : (cover R).1 with
      | false =>
        have heq := h.2.2 B (.right (.here B)) (hf.1 he)
        have hs := congrArg Tree.size heq
        have ha := size_pos A
        simp only [Tree.size] at hs
        omega
      | true => rfl
    · cases he : (cover R).2 with
      | false =>
        have heq := h.2.2 A (.left (.here A)) (hf.2 he)
        have hs := congrArg Tree.size heq
        have hb := size_pos B
        simp only [Tree.size] at hs
        omega
      | true => rfl

theorem normal_lca_mapped {S : Tree α} (R : History S) (hS : S.unique)
    (h : Normal R) : LcaMapped R := by
  induction R with
  | loss S => trivial
  | tip a => trivial
  | dup R Q ihR ihQ =>
    refine ⟨ihR hS h.1,ihQ hS h.2.1,h.2.2.1,h.2.2.2.1,?_,?_⟩
    · rcases h.2.2.2.2 with hr | hq
      · exact spanning_is_lca (.dup R Q) hS (spans_dup_left R Q hr)
      · exact spanning_is_lca (.dup R Q) hS (spans_dup_right R Q hq)
    · exact h.2.2.2.2.imp (spanning_is_lca R hS) (spanning_is_lca Q hS)
  | split R Q ihR ihQ =>
    refine ⟨ihR hS.1 h.1,ihQ hS.2.1 h.2,?_⟩
    intro hpR hpQ
    exact spanning_is_lca (.split R Q) hS ((spans_split_iff R Q).mpr ⟨hpR,hpQ⟩)

theorem lca_mapped_normal {S : Tree α} (R : History S)
    (h : LcaMapped R) : Normal R := by
  induction R with
  | loss S => trivial
  | tip a => trivial
  | dup R Q ihR ihQ =>
    exact ⟨ihR h.1,ihQ h.2.1,h.2.2.1,h.2.2.2.1,
      h.2.2.2.2.2.imp (is_lca_spans R) (is_lca_spans Q)⟩
  | split R Q ihR ihQ => exact ⟨ihR h.1,ihQ h.2.1⟩

theorem normal_iff_lca_mapped {S : Tree α} (R : History S) (hS : S.unique) :
    Normal R ↔ LcaMapped R := by
  exact ⟨normal_lca_mapped R hS,lca_mapped_normal R⟩

theorem lca_weighted_normalization {S : Tree α} (hS : S.unique)
    (R : History S) (P : Pairing R) (d l c : ℝ)
    (hd : 0 ≤ d) (hl : 0 ≤ l) (hcd : d ≤ c) :
    ∃ Q : History S, ∃ J : Pairing Q,
      Normal Q ∧ LcaMapped Q ∧ OptionIso R.project Q.project ∧
      J.cost d l c ≤ P.cost d l c := by
  rcases weighted_normalization R P d l c hd hl hcd with ⟨Q,J,hQ,hp,hcost⟩
  exact ⟨Q,J,hQ,normal_lca_mapped Q hS hQ,hp,hcost⟩

end Cone
end WeightedConversion
