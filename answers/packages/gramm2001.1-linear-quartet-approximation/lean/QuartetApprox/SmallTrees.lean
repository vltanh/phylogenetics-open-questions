module
public import QuartetApprox.Geometry
public import QuartetApprox.Extension
@[expose] public section
namespace QuartetApprox

def threeShape {α} (a b c : α) : Tree α := .fork (.tip a) (.fork (.tip b) (.tip c))
def fourShape {α} (balanced : Bool) (a b c d : α) : Tree α :=
  if balanced then .fork (.fork (.tip a) (.tip b)) (.fork (.tip c) (.tip d))
  else .fork (.tip a) (threeShape b c d)

theorem labels_length_pos {α} (t : Tree α) : 0<(labels t).length :=
  List.length_pos_iff.mpr (labels_ne_nil t)

theorem one_leaf_shape {α} (t : Tree α) (h : (labels t).length=1) :
    ∃ a, t=.tip a := by
  cases t with
  | tip a => exact ⟨a,rfl⟩
  | fork l r =>
    have hl := labels_length_pos l
    have hr := labels_length_pos r
    simp only [labels,List.length_append] at h
    omega

theorem two_leaf_shape {α} (t : Tree α) (h : (labels t).length=2) :
    ∃ a b, t=.fork (.tip a) (.tip b) := by
  cases t with
  | tip a => simp [labels] at h
  | fork l r =>
    have hl := labels_length_pos l
    have hr := labels_length_pos r
    simp only [labels,List.length_append] at h
    obtain ⟨a,rfl⟩ := one_leaf_shape l (by omega)
    obtain ⟨b,rfl⟩ := one_leaf_shape r (by omega)
    exact ⟨a,b,rfl⟩

theorem three_leaf_shape {α} (t : Tree α) (h : (labels t).length=3) :
    ∃ a b c, (labels t).Perm [a,b,c] ∧
      ∀ f : α → Fragment, summarize f t=summarize f (threeShape a b c) := by
  cases t with
  | tip a => simp [labels] at h
  | fork l r =>
    have hl := labels_length_pos l
    have hr := labels_length_pos r
    simp only [labels,List.length_append] at h
    by_cases hleft : (labels l).length=1
    · obtain ⟨a,rfl⟩ := one_leaf_shape l hleft
      obtain ⟨b,c,rfl⟩ := two_leaf_shape r (by simp only [labels,List.length_cons,List.length_nil] at h; omega)
      exact ⟨a,b,c,List.Perm.refl _,fun _ => rfl⟩
    · obtain ⟨c,rfl⟩ := one_leaf_shape r (by omega)
      obtain ⟨a,b,rfl⟩ := two_leaf_shape l (by simpa [labels] using h)
      refine ⟨c,a,b,?_,?_⟩
      · exact List.perm_append_comm
      · intro f
        exact combine_commutative _ _

/-- Every distinctly queried four-leaf restriction has one of the two rooted
unlabeled shapes, with its actual leaf permutation retained. -/
theorem four_leaf_shape {α} (t : Tree α) (h : (labels t).length=4) :
    ∃ (balanced : Bool) (a b c d : α), (labels t).Perm [a,b,c,d] ∧
      ∀ f : α → Fragment, summarize f t=summarize f (fourShape balanced a b c d) := by
  cases t with
  | tip a => simp [labels] at h
  | fork l r =>
    have hl := labels_length_pos l
    have hr := labels_length_pos r
    simp only [labels,List.length_append] at h
    by_cases hleft : (labels l).length=1
    · obtain ⟨a,rfl⟩ := one_leaf_shape l hleft
      obtain ⟨b,c,d,hperm,hs⟩ := three_leaf_shape r (by simp only [labels,List.length_cons,List.length_nil] at h; omega)
      refine ⟨false,a,b,c,d,?_,?_⟩
      · simpa [labels] using hperm.cons a
      · intro f
        simpa [summarize,fourShape] using congrArg (combine (f a)) (hs f)
    by_cases hright : (labels r).length=1
    · obtain ⟨d,rfl⟩ := one_leaf_shape r hright
      obtain ⟨a,b,c,hperm,hs⟩ := three_leaf_shape l (by simpa [labels] using h)
      refine ⟨false,d,a,b,c,?_,?_⟩
      · exact (hperm.append (List.Perm.refl [d])).trans List.perm_append_comm
      · intro f
        simp only [fourShape,Bool.false_eq_true,threeShape,summarize]
        rw [hs f,combine_commutative]
        rfl
    · obtain ⟨a,b,rfl⟩ := two_leaf_shape l (by omega)
      obtain ⟨c,d,rfl⟩ := two_leaf_shape r (by simp only [labels,List.length_append,List.length_cons,List.length_nil] at h; omega)
      exact ⟨true,a,b,c,d,List.Perm.refl _,fun _ => rfl⟩

end QuartetApprox
