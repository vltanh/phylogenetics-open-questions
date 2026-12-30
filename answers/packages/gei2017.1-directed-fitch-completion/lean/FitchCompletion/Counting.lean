module

public import FitchCompletion.Construction

@[expose] public section

namespace FitchCompletion

theorem sumOn_append {V : Type} (xs ys : List V) (f : V → Nat) :
    sumOn (xs ++ ys) f = sumOn xs f + sumOn ys f := by
  induction xs with
  | nil => simp [sumOn]
  | cons x xs ih => simp [sumOn, ih, Nat.add_assoc]

theorem sumOn_map {V W : Type} (xs : List V) (g : V → W) (f : W → Nat) :
    sumOn (xs.map g) f = sumOn xs (fun x => f (g x)) := by
  induction xs <;> simp_all [sumOn]

theorem sumOn_congr {V : Type} (xs : List V) (f g : V → Nat)
    (h : ∀ x ∈ xs, f x = g x) : sumOn xs f = sumOn xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumOn]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

theorem sumOn_add {V : Type} (xs : List V) (f g : V → Nat) :
    sumOn xs (fun x => f x + g x) = sumOn xs f + sumOn xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [sumOn, ih]; omega

theorem sumOn_const {V : Type} (xs : List V) (c : Nat) :
    sumOn xs (fun _ => c) = xs.length * c := by
  induction xs with
  | nil => simp [sumOn]
  | cons x xs ih => simp [sumOn, ih, Nat.add_mul, Nat.add_comm]

theorem sumOn_mono {V : Type} (xs : List V) (f g : V → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : sumOn xs f ≤ sumOn xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    exact Nat.add_le_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem sumOn_lower {V : Type} (xs : List V) (f : V → Nat) (c : Nat)
    (h : ∀ x ∈ xs, c ≤ f x) : xs.length * c ≤ sumOn xs f := by
  rw [← sumOn_const]
  exact sumOn_mono xs _ _ h

theorem sumOn_upper {V : Type} (xs : List V) (f : V → Nat) (c : Nat)
    (h : ∀ x ∈ xs, f x ≤ c) : sumOn xs f ≤ xs.length * c := by
  rw [← sumOn_const]
  exact sumOn_mono xs _ _ h

theorem count_complement {V : Type} (xs : List V) (p : V → Bool) :
    xs.countP p + xs.countP (fun x => !(p x)) = xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih => cases hx : p x <;> simp [hx] <;> omega

theorem block_rows {V : Type} (xs ys zs : List V) (G H : Digraph V) :
    blockCost (xs ++ ys) zs G H = blockCost xs zs G H + blockCost ys zs G H := by
  classical
  exact sumOn_append _ _ _

theorem block_cols {V : Type} (xs ys zs : List V) (G H : Digraph V) :
    blockCost xs (ys ++ zs) G H = blockCost xs ys G H + blockCost xs zs G H := by
  classical
  unfold blockCost
  simp only [List.countP_append]
  exact sumOn_add _ _ _

theorem block_bound {V : Type} (xs ys : List V) (G H : Digraph V) :
    blockCost xs ys G H ≤ xs.length * ys.length := by
  classical
  apply sumOn_upper
  intro x hx
  exact List.countP_le_length

theorem cross_le_total {n M : Nat} (G H : Digraph (Fin n ⊕ Fin M)) :
    blockCost ((List.finRange M).map Sum.inr) ((List.finRange n).map Sum.inl) G H ≤
      blockCost (vertices n M) (vertices n M) G H := by
  unfold vertices
  rw [block_rows, block_cols, block_cols]
  omega

theorem cross_expansion {n M : Nat} (G : Digraph (Fin n)) (H : Digraph (Fin n ⊕ Fin M)) :
    blockCost ((List.finRange M).map Sum.inr) ((List.finRange n).map Sum.inl)
      (amplify G) H =
    sumOn (List.finRange M) (fun a =>
      (List.finRange n).countP (fun v => @decide (H (.inr a) (.inl v)) (Classical.propDecidable _))) := by
  classical
  unfold blockCost
  rw [sumOn_map]
  apply sumOn_congr
  intro a ha
  simp [List.countP_map, Function.comp_def, amplify]

noncomputable def anchorSet {n M : Nat} (H : Digraph (Fin n ⊕ Fin M))
    (a : Fin M) : Fin n → Bool := by
  classical
  exact fun v => decide (¬ H (.inr a) (.inl v))

theorem anchor_partition {n M : Nat} (H : Digraph (Fin n ⊕ Fin M)) (a : Fin M) :
    (List.finRange n).countP (fun v => @decide (H (.inr a) (.inl v)) (Classical.propDecidable _)) +
      selectedCount (anchorSet H a) = n := by
  classical
  have h := count_complement (List.finRange n)
    (fun v => decide (H (.inr a) (.inl v)))
  have he : (List.finRange n).countP (fun v => !decide (H (.inr a) (.inl v))) =
      selectedCount (anchorSet H a) := by
    unfold selectedCount
    apply List.countP_congr
    intro v hv
    simp [anchorSet]
  rw [he] at h
  simpa using h

theorem constructed_cross {n M : Nat} (G : Digraph (Fin n))
    (S : Fin n → Bool) (r : Fin n → Nat) :
    blockCost ((List.finRange M).map Sum.inr) ((List.finRange n).map Sum.inl)
      (amplify G) (constructed S r) = M * (n - selectedCount S) := by
  classical
  rw [cross_expansion]
  have hc : ∀ a : Fin M,
      (List.finRange n).countP (fun v => decide (constructed S r (.inr a) (.inl v))) =
        n - selectedCount S := by
    intro a
    have he : (List.finRange n).countP
        (fun v => decide (constructed S r (.inr a) (.inl v))) =
        (List.finRange n).countP (fun v => !(S v)) := by
      apply List.countP_congr
      intro v hv
      simp [constructed_new_old]
    rw [he]
    have h := count_complement (List.finRange n) S
    simp only [List.length_finRange] at h
    unfold selectedCount
    omega
  rw [sumOn_congr _ _ (fun _ => n-selectedCount S) (fun a _ => hc a), sumOn_const]
  simp

theorem constructed_old_new_zero {n M : Nat} (G : Digraph (Fin n))
    (S : Fin n → Bool) (r : Fin n → Nat) :
    blockCost ((List.finRange n).map Sum.inl) ((List.finRange M).map Sum.inr)
      (amplify G) (constructed S r) = 0 := by
  classical
  unfold blockCost
  rw [sumOn_map]
  have he : ∀ x : Fin n, (List.finRange M).countP
      (fun a => decide (constructed S r (.inl x) (.inr a) ∧
        ¬ amplify G (.inl x) (.inr a))) = 0 := by
    intro x; simp [amplify]
  simp only [List.countP_map, Function.comp_def]
  rw [sumOn_congr _ _ (fun _ => 0) (fun x _ => he x), sumOn_const]
  simp

theorem constructed_new_new_zero {n M : Nat} (G : Digraph (Fin n))
    (S : Fin n → Bool) (r : Fin n → Nat) :
    blockCost ((List.finRange M).map Sum.inr) ((List.finRange M).map Sum.inr)
      (amplify G) (constructed S r) = 0 := by
  classical
  unfold blockCost
  rw [sumOn_map]
  simp only [List.countP_map, Function.comp_def]
  have he : ∀ a : Fin M, (List.finRange M).countP
      (fun b => decide (constructed S r (.inr a) (.inr b) ∧
        ¬ amplify G (.inr a) (.inr b))) = 0 := by
    intro a; simp [constructed_new_new, amplify]
  rw [sumOn_congr _ _ (fun _ => 0) (fun a _ => he a), sumOn_const]
  simp

theorem constructed_cost_bound {n M : Nat} (G : Digraph (Fin n))
    (S : Fin n → Bool) (r : Fin n → Nat) :
    blockCost (vertices n M) (vertices n M) (amplify G) (constructed S r) ≤
      n*n + M*(n-selectedCount S) := by
  unfold vertices
  rw [block_rows, block_cols, block_cols, constructed_old_new_zero,
    constructed_new_new_zero, constructed_cross]
  have h := block_bound ((List.finRange n).map (Sum.inl : Fin n → Fin n ⊕ Fin M))
    ((List.finRange n).map Sum.inl) (amplify G) (constructed S r)
  simp only [List.length_map, List.length_finRange] at h
  omega

end FitchCompletion
