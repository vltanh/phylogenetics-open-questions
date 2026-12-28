module

public import MomentSweep.Plane
import all MomentSweep.Defs

public section
namespace MomentSweep

abbrev ExpandedAt (N : ℕ) (t : Tree) : Prop := t.labels.Perm (List.range (N+1))

abbrev LabelOrder (N : ℕ) := {xs : List ℕ // xs.Perm (List.range (N+1))}

private def eraseLabels : Tree → Tree
  | .leaf _ => .leaf 0
  | .fork l r => .fork (eraseLabels l) (eraseLabels r)

private theorem erased_labels (t : Tree) :
    (eraseLabels t).labels = List.replicate t.labels.length 0 := by
  induction t with
  | leaf => rfl
  | fork l r hl hr =>
    simp only [eraseLabels, Tree.labels, hl, hr, List.length_append, List.replicate_add]

private theorem erased_length (t : Tree) : (eraseLabels t).labels.length = t.labels.length := by
  rw [erased_labels, List.length_replicate]

private theorem erased_score (t : Tree) : (eraseLabels t).score = t.score := by
  induction t with
  | leaf => rfl
  | fork l r hl hr => simp [eraseLabels, Tree.score, hl, hr, erased_length]

private theorem erase_plane (t : Tree) (h : ∀ x ∈ t.labels, x = 0) : eraseLabels t = t := by
  induction t with
  | leaf a =>
    have ha := h a (by simp [Tree.labels])
    subst a
    rfl
  | fork l r hl hr =>
    have h₁ (x : ℕ) (hx : x ∈ l.labels) := h x (List.mem_append_left _ hx)
    have h₂ (x : ℕ) (hx : x ∈ r.labels) := h x (List.mem_append_right _ hx)
    simp [eraseLabels, hl h₁, hr h₂]

private def decorate : Tree → List ℕ → Tree
  | .leaf _, xs => .leaf (xs.headD 0)
  | .fork l r, xs =>
    .fork (decorate l (xs.take l.labels.length)) (decorate r (xs.drop l.labels.length))

private theorem decorate_labels (t : Tree) (xs : List ℕ) (h : xs.length = t.labels.length) :
    (decorate t xs).labels = xs := by
  induction t generalizing xs with
  | leaf a =>
    cases xs with
    | nil => simp [Tree.labels] at h
    | cons x xs =>
      have hxs : xs.length = 0 := by simpa [Tree.labels] using h
      simp [List.length_eq_zero_iff.mp hxs, decorate, Tree.labels]
  | fork l r hl hr =>
    simp only [Tree.labels, List.length_append] at h
    have h₁ : (xs.take l.labels.length).length = l.labels.length := by
      rw [List.length_take, min_eq_left]
      omega
    have h₂ : (xs.drop l.labels.length).length = r.labels.length := by
      rw [List.length_drop]
      omega
    simp [decorate, Tree.labels, hl _ h₁, hr _ h₂, List.take_append_drop]

private theorem decorate_erased (t : Tree) : decorate (eraseLabels t) t.labels = t := by
  induction t with
  | leaf a => rfl
  | fork l r hl hr =>
    simp [decorate, eraseLabels, Tree.labels, erased_length, List.take_left, List.drop_left, hl, hr]

private theorem erased_decorate (t : Tree) (xs : List ℕ) :
    eraseLabels (decorate t xs) = eraseLabels t := by
  induction t generalizing xs with
  | leaf a => rfl
  | fork l r hl hr => simp [decorate, eraseLabels, hl, hr]

private theorem decorate_score (t : Tree) (xs : List ℕ) : (decorate t xs).score = t.score := by
  rw [← erased_score (decorate t xs), erased_decorate, erased_score]

private def decorationEquiv (N : ℕ) : {t : Tree // ExpandedAt N t} ≃ Plane N × LabelOrder N where
  toFun t := (⟨eraseLabels t.val, by
      rw [PlaneAt, erased_labels, t.property.length_eq, List.length_range]⟩,⟨t.val.labels,t.property⟩)
  invFun x := ⟨decorate x.1.val x.2.val, by
      have equal : x.2.val.length = x.1.val.labels.length := by
        rw [plane_length x.1, x.2.property.length_eq, List.length_range]
      rw [ExpandedAt, decorate_labels _ _ equal]
      exact x.2.property⟩
  left_inv t := Subtype.ext (decorate_erased t.val)
  right_inv x := by
    have equal : x.2.val.length = x.1.val.labels.length := by
      rw [plane_length x.1, x.2.property.length_eq, List.length_range]
    have zero : ∀ z ∈ x.1.val.labels, z = 0 := by
      intro z hz
      have hs : x.1.val.labels = List.replicate (N+1) 0 := x.1.property
      rw [hs] at hz
      exact List.eq_of_mem_replicate hz
    apply Prod.ext
    · exact Subtype.ext ((erased_decorate _ _).trans (erase_plane _ zero))
    · exact Subtype.ext (decorate_labels _ _ equal)

private theorem order_count (N : ℕ) : Nat.card (LabelOrder N) = (N+1).factorial := by
  classical
  let xs := List.range (N+1)
  let ls := xs.permutations.toFinset
  have hc : ls.card = (N+1).factorial := by
    rw [List.toFinset_card_of_nodup (List.nodup_permutations xs (List.nodup_range)),
      List.length_permutations, List.length_range]
  let e : LabelOrder N ≃ ls := Equiv.subtypeEquivRight (fun _ =>
    (List.mem_toFinset.trans List.mem_permutations).symm)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, hc]

private theorem order_finite (N : ℕ) : Finite (LabelOrder N) := by
  classical
  let ls := (List.range (N+1)).permutations.toFinset
  let e : LabelOrder N ≃ ls := Equiv.subtypeEquivRight (fun _ =>
    (List.mem_toFinset.trans List.mem_permutations).symm)
  exact Finite.of_equiv ls e.symm

theorem expanded_finite (N : ℕ) : Finite {t : Tree // ExpandedAt N t} := by
  letI : Finite (LabelOrder N) := order_finite N
  exact Finite.of_equiv (Plane N × LabelOrder N) (decorationEquiv N).symm

private def decoratedScoreEquiv (N s : ℕ) :
    {t : Tree // ExpandedAt N t ∧ t.score = s} ≃
      {t : Tree // PlaneAt N t ∧ t.score = s} × LabelOrder N where
  toFun t :=
    let x := decorationEquiv N ⟨t.val,t.property.1⟩
    (⟨x.1.val,x.1.property,(erased_score t.val).trans t.property.2⟩,x.2)
  invFun x :=
    let t := (decorationEquiv N).symm (⟨x.1.val,x.1.property.1⟩,x.2)
    ⟨t.val,t.property,(decorate_score x.1.val x.2.val).trans x.1.property.2⟩
  left_inv t := Subtype.ext (decorate_erased t.val)
  right_inv x := by
    have h := (decorationEquiv N).apply_symm_apply
      ((⟨x.1.val,x.1.property.1⟩,x.2) : Plane N × LabelOrder N)
    apply Prod.ext
    · exact Subtype.ext (congrArg (fun y : Plane N × LabelOrder N => y.1.val) h)
    · exact congrArg (fun y : Plane N × LabelOrder N => y.2) h

theorem expanded_plane_frequency (N s : ℕ) :
    frequency ExpandedAt N s = (N+1).factorial * frequency PlaneAt N s := by
  unfold frequency
  rw [Nat.card_congr (decoratedScoreEquiv N s), Nat.card_prod, order_count, Nat.mul_comm]

end MomentSweep
