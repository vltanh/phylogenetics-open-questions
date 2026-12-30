module

public import FitchCompletion.Trees

@[expose] public section

namespace FitchCompletion

abbrev zeros (d : Nat) : List Nat := List.replicate d 0
abbrev tip (d t : Nat) : List Nat := zeros d ++ [t]

theorem zeros_prefix_tip (d e t : Nat) (ht : 0 < t) :
    zeros d <+: tip e t ↔ d ≤ e := by
  induction d generalizing e with
  | zero => simp
  | succ d ih =>
    cases e with
    | zero => simp [zeros, tip, List.replicate_succ, List.cons_prefix_cons, Nat.ne_of_lt ht]
    | succ e => simpa [zeros, tip, List.replicate_succ] using ih e

theorem tip_prefix_tip (d e t u : Nat) (ht : 0 < t) (hu : 0 < u) :
    tip d t <+: tip e u ↔ d = e ∧ t = u := by
  induction d generalizing e with
  | zero =>
    cases e with
    | zero => simp [tip, zeros]
    | succ e => simp [tip, zeros, List.replicate_succ, Nat.ne_of_gt ht]
  | succ d ih =>
    cases e with
    | zero => simp [tip, zeros, List.replicate_succ, Nat.ne_of_lt hu]
    | succ e => simpa [tip, zeros, List.replicate_succ] using ih e

theorem tip_not_prefix_zeros (d e t : Nat) (ht : 0 < t) :
    ¬ tip d t <+: zeros e := by
  intro h
  have h' := h.trans (List.prefix_append (zeros e) [t])
  have he : d = e := ((tip_prefix_tip d e t t ht ht).mp h').1
  have hl := h.length_le
  simp [tip, zeros, he] at hl
  omega

theorem zeros_prefix_zeros (d e : Nat) : zeros d <+: zeros e ↔ d ≤ e := by
  constructor
  · intro h; simpa [zeros] using h.length_le
  · intro h
    exact ⟨zeros (e-d), by simp [zeros, List.replicate_append_replicate, Nat.add_sub_of_le h]⟩

theorem mem_le_fold_max (xs : List Nat) (x : Nat) (hx : x ∈ xs) :
    x ≤ xs.foldr Nat.max 0 := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hx) (Nat.le_max_right _ _)

noncomputable def rankBound {n : Nat} (r : Fin n → Nat) : Nat :=
  ((List.finRange n).map r).foldr Nat.max 0 + 1

theorem rank_lt_bound {n : Nat} (r : Fin n → Nat) (v : Fin n) :
    r v < rankBound r := by
  have h := mem_le_fold_max ((List.finRange n).map r) (r v)
    (by simp)
  unfold rankBound
  omega

def tag {n M : Nat} : Fin n ⊕ Fin M → Nat
  | .inl v => v.val + 1
  | .inr a => n + a.val + 1

theorem tag_pos {n M : Nat} (x : Fin n ⊕ Fin M) : 0 < tag x := by
  cases x <;> simp [tag]

theorem tag_injective {n M : Nat} : Function.Injective (@tag n M) := by
  intro x y h
  cases x with
  | inl x =>
    cases y with
    | inl y => simp only [tag, Nat.add_right_cancel_iff] at h; exact congrArg Sum.inl (Fin.ext h)
    | inr y => simp only [tag] at h; have := x.isLt; omega
  | inr x =>
    cases y with
    | inl y => simp only [tag] at h; have := y.isLt; omega
    | inr y => simp only [tag, Nat.add_right_cancel_iff, Nat.add_left_cancel_iff] at h
               exact congrArg Sum.inr (Fin.ext h)

def onSpine {n M : Nat} (S : Fin n → Bool) : Fin n ⊕ Fin M → Bool
  | .inl v => S v
  | .inr _ => true

noncomputable def depth {n M : Nat} (S : Fin n → Bool) (r : Fin n → Nat) :
    Fin n ⊕ Fin M → Nat
  | .inl v => if S v then r v + 1 else 0
  | .inr a => rankBound r + 1 + a.val

noncomputable def witnessPath {n M : Nat} (S : Fin n → Bool) (r : Fin n → Nat)
    (x : Fin n ⊕ Fin M) : List Nat := tip (depth S r x) (tag x)

noncomputable def witnessCut {n M : Nat} (S : Fin n → Bool) (r : Fin n → Nat)
    (x : Fin n ⊕ Fin M) : List Nat :=
  if onSpine S x then zeros (depth S r x) else witnessPath S r x

theorem mem_vertices {n M : Nat} (x : Fin n ⊕ Fin M) : x ∈ vertices n M := by
  cases x <;> simp [vertices, List.mem_finRange]

noncomputable def witnessTree {n M : Nat} (S : Fin n → Bool) (r : Fin n → Nat) :
    MarkedTree (Fin n ⊕ Fin M) where
  path := witnessPath S r
  prefix_free := by
    intro x y h
    apply tag_injective
    exact ((tip_prefix_tip _ _ _ _ (tag_pos x) (tag_pos y)).mp h).2
  marks := (vertices n M).map (witnessCut S r)

noncomputable def constructed {n M : Nat} (S : Fin n → Bool) (r : Fin n → Nat) :
    Digraph (Fin n ⊕ Fin M) := (witnessTree S r).arc

theorem constructed_fitch {n M : Nat} (S : Fin n → Bool) (r : Fin n → Nat) :
    Fitch (@constructed n M S r) := ⟨witnessTree S r, fun _ _ => Iff.rfl⟩

theorem cut_prefix_path {n M : Nat} (S : Fin n → Bool) (r : Fin n → Nat)
    (x : Fin n ⊕ Fin M) : witnessCut S r x <+: witnessPath S r x := by
  unfold witnessCut
  split
  · simp [witnessPath, tip]
  · exact List.prefix_rfl

theorem cut_maximal {n M : Nat} (S : Fin n → Bool) (r : Fin n → Nat)
    (x y : Fin n ⊕ Fin M) (h : witnessCut S r x <+: witnessPath S r y) :
    witnessCut S r x <+: witnessCut S r y := by
  by_cases hy : onSpine S y = true
  · by_cases hx : onSpine S x = true
    · have hd : depth S r x ≤ depth S r y :=
        (zeros_prefix_tip _ _ _ (tag_pos y)).mp (by simpa [witnessCut, witnessPath, hx] using h)
      simpa [witnessCut, hx, hy] using (zeros_prefix_zeros _ _).mpr hd
    · have he : x = y := (witnessTree S r).prefix_free _ _
        (by simpa [witnessTree, witnessCut, hx] using h)
      subst x
      exact List.prefix_rfl
  · simpa [witnessCut, hy] using h

theorem constructed_arc {n M : Nat} (S : Fin n → Bool) (r : Fin n → Nat)
    (x y : Fin n ⊕ Fin M) :
    constructed S r x y ↔ x ≠ y ∧ ¬ witnessCut S r y <+: witnessPath S r x := by
  constructor
  · rintro ⟨hne, p, hp, hpy, hpx⟩
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hp
    exact ⟨hne, fun hyx => hpx ((cut_maximal S r z y hpy).trans hyx)⟩
  · rintro ⟨hne, hyx⟩
    exact ⟨hne, witnessCut S r y,
      List.mem_map.mpr ⟨y, mem_vertices y, rfl⟩, cut_prefix_path S r y, hyx⟩

theorem constructed_spine {n M : Nat} (S : Fin n → Bool) (r : Fin n → Nat)
    (x y : Fin n ⊕ Fin M) (hy : onSpine S y = true) :
    constructed S r x y ↔ x ≠ y ∧ depth S r x < depth S r y := by
  rw [constructed_arc]
  simp [witnessCut, witnessPath, hy, zeros_prefix_tip _ _ _ (tag_pos x)]

theorem constructed_outside {n M : Nat} (S : Fin n → Bool) (r : Fin n → Nat)
    (x y : Fin n ⊕ Fin M) (hy : onSpine S y = false) :
    constructed S r x y ↔ x ≠ y := by
  rw [constructed_arc]
  constructor
  · exact And.left
  · intro hne
    refine ⟨hne, ?_⟩
    intro hp
    exact hne ((witnessTree S r).prefix_free y x
      (by simpa [witnessTree, witnessCut, hy] using hp)).symm

theorem constructed_old_old {n M : Nat} (S : Fin n → Bool) (r : Fin n → Nat)
    (x y : Fin n) :
    constructed S r (Sum.inl x : Fin n ⊕ Fin M) (.inl y) ↔
      x ≠ y ∧ (S x = false ∨ S y = false ∨ r x < r y) := by
  cases hx : S x <;> cases hy : S y
  · simpa [onSpine, hx, hy] using constructed_outside S r
      (Sum.inl x : Fin n ⊕ Fin M) (.inl y) (by simp [onSpine, hy])
  · simpa [onSpine, depth, hx, hy] using constructed_spine S r
      (Sum.inl x : Fin n ⊕ Fin M) (.inl y) (by simp [onSpine, hy])
  · simpa [onSpine, hx, hy] using constructed_outside S r
      (Sum.inl x : Fin n ⊕ Fin M) (.inl y) (by simp [onSpine, hy])
  · simpa [onSpine, depth, hx, hy] using constructed_spine S r
      (Sum.inl x : Fin n ⊕ Fin M) (.inl y) (by simp [onSpine, hy])

theorem constructed_old_new {n M : Nat} (S : Fin n → Bool) (r : Fin n → Nat)
    (x : Fin n) (a : Fin M) : constructed S r (.inl x) (.inr a) := by
  rw [constructed_spine S r _ _ (by simp [onSpine])]
  refine ⟨by simp, ?_⟩
  have hb := rank_lt_bound r x
  simp only [depth]
  split <;> omega

theorem constructed_new_old {n M : Nat} (S : Fin n → Bool) (r : Fin n → Nat)
    (a : Fin M) (x : Fin n) : constructed S r (.inr a) (.inl x) ↔ S x = false := by
  cases hx : S x
  · simpa [onSpine, hx] using constructed_outside S r
      (Sum.inr a : Fin n ⊕ Fin M) (.inl x) (by simp [onSpine, hx])
  · rw [constructed_spine S r _ _ (by simp [onSpine, hx])]
    have hb := rank_lt_bound r x
    simp only [Sum.inr_ne_inl, ne_eq, not_false_eq_true, true_and, depth, hx,
      Bool.true_eq, ↓reduceIte, Bool.false_eq_true, iff_false]
    omega

theorem constructed_new_new {n M : Nat} (S : Fin n → Bool) (r : Fin n → Nat)
    (a b : Fin M) : constructed S r (.inr a) (.inr b) ↔ a.val < b.val := by
  rw [constructed_spine S r _ _ (by simp [onSpine])]
  simp only [depth, Nat.add_lt_add_iff_left, Sum.inr.injEq, ne_eq]
  constructor
  · exact And.right
  · intro h; exact ⟨fun he => by subst a; omega, h⟩

end FitchCompletion
