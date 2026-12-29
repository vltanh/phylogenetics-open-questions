module

public import ConstrainedSearch.Defs

set_option autoImplicit false

@[expose] public section

namespace ConstrainedSearchChallenge
open ConstrainedSearch
variable {V H I : Type}

theorem arc_rank (N : Network V H) (x : Choice H) {u v : V} (e : N.arc x u v) :
    N.rank v < N.rank u := by
  sorry

theorem path_change (N : Network V H) (x y : Choice H) (h : H) (a : apart x y h)
    {v z : V} (p : N.below x v z) (q : ¬N.below y v z) :
    N.below x v (N.parent h (x h)) ∧ N.below x (N.ret h) z ∧ ¬N.below y v (N.ret h) := by
  sorry

theorem lost_side (N : Network V H) (x y : Choice H) (h : H) (a : apart x y h)
    {v z : V} (p : N.below x v z) (q : ¬N.below y v z) : N.side v h := by
  sorry

theorem cycle_support (N : Network V H) (one : N.unique) (root : N.rooted) (v : V)
    (h : H) (s : N.side v h) : N.onCycle v h := by
  sorry

theorem cycle_local (N : Network V H) (one : N.unique) (root : N.rooted)
    (sep : N.separate) : N.locality := by
  sorry

theorem key_exact [Fintype H] (N : Network V H) (v : V) (i : Option H)
    (cover : ∀ h, N.side v h → i = some h) (z : V) :
    depends (fun x => N.below x v z) i := by
  sorry

theorem sampled [Fintype H] [DecidableEq H] (N : Network V H) (v : V) (i : Option H)
    (cover : ∀ h, N.side v h → i = some h) (x : Choice H) (z : V) :
    z ∈ (N.sample v i).val x ↔ N.below x v z := by
  sorry

theorem local_step (N : Network V H) (T : V → Row H V) (ok : N.checked T)
    (x : Choice H) (v z : V) : z ∈ (T v).val x ↔ N.step T x v z := by
  sorry

theorem sound (N : Network V H) (T : V → Row H V) (ok : N.checked T)
    (x : Choice H) (v z : V) : z ∈ (T v).val x ↔ N.below x v z := by
  sorry

theorem complete [Fintype H] [DecidableEq H] (N : Network V H) (locality : N.locality) :
    ∃ i : V → Option H, N.checked (fun v => N.sample v (i v)) := by
  sorry

theorem laminar (N : Network V H) (one : N.unique) (T : V → Row H V) (ok : N.checked T)
    (x : Choice H) (u v : V) : ¬crosses ((T u).val x) ((T v).val x) := by
  sorry

theorem crossing_witness (N : Network V H) (T : V → Row H V) (ok : N.checked T)
    (bin : N.binary) (root : N.rooted) (p : Pair V) (tax : N.taxa p)
    (a : p.left.Nonempty) (b : p.right.Nonempty) :
    binaryOn T p := by
  sorry

theorem incompatible (N : Network V H) (one : N.unique) (T : V → Row H V)
    (ok : N.checked T) (x : Choice H) (p q : Pair V) (conflict : exclusive p q) :
    shows T p x → ¬shows T q x := by
  sorry

theorem one_switch (N : Network V H) (one : N.unique) (T : V → Row H V)
    (ok : N.checked T) (bin : N.binary) (root : N.rooted) (p : Pair V)
    (tax : N.taxa p) (a : p.left.Nonempty) (b : p.right.Nonempty) :
    (∀ x, shows T p x) ∨ (∀ x, ¬shows T p x) ∨
      ∃ h d, ∀ z, shows T p z ↔ z h = d := by
  sorry

theorem complemented (f : Choice H → Prop) (u : unary f) :
    unary (fun x => ¬f x) := by
  sorry

theorem displayed_literal (N : Network V H) (one : N.unique) (T : V → Row H V)
    (ok : N.checked T) (bin : N.binary) (root : N.rooted) (p : Pair V)
    (tax : N.taxa p) (a : p.left.Nonempty) (b : p.right.Nonempty) (want : Bool) :
    unary (fun x => shows T p x ↔ want = true) := by
  sorry

theorem actual_literal [Fintype H] (N : Network V H) (one : N.unique)
    (root : N.rooted) (bin : N.binary) (sep : N.separate)
    (p : Pair V) (tax : N.taxa p) (a : p.left.Nonempty) (b : p.right.Nonempty)
    (want : Bool) : unary (fun x => N.displays p x ↔ want = true) := by
  sorry

theorem sample_rule [DecidableEq H] (f : Choice H → Prop) (u : unary f) (x : Choice H) :
    f x ↔ active f ∧ ∀ h, allows f h (x h) := by
  sorry

theorem joint_sample [DecidableEq H] (F : I → Choice H → Prop) (u : ∀ i, unary (F i)) (x : Choice H) :
    (∀ i, F i x) ↔ (∀ i, active (F i)) ∧ cylinder (permits F) x := by
  sorry

theorem feasible [DecidableEq H] (F : I → Choice H → Prop) (u : ∀ i, unary (F i)) :
    (∃ x, ∀ i, F i x) ↔ (∀ i, active (F i)) ∧ ∀ h, ∃ b, permits F h b := by
  sorry

theorem pairwise_test [DecidableEq H] (F : I → Choice H → Prop) (u : ∀ i, unary (F i)) :
    (∃ x, ∀ i, F i x) ↔ ∀ i j, ∃ x, F i x ∧ F j x := by
  sorry

theorem constrained [Fintype H] [DecidableEq H] (N : Network V H) (one : N.unique)
    (root : N.rooted) (bin : N.binary) (sep : N.separate) (P : I → Pair V)
    (tax : ∀ i, N.taxa (P i)) (a : ∀ i, (P i).left.Nonempty)
    (b : ∀ i, (P i).right.Nonempty) (want : I → Bool) :
    let F := fun i x => N.displays (P i) x ↔ want i = true
    (∃ x, ∀ i, F i x) ↔ (∀ i, active (F i)) ∧ ∀ h, ∃ d, permits F h d := by
  sorry

theorem product [DecidableEq H] [Fintype H] (F : I → Choice H → Prop) (u : ∀ i, unary (F i))
    (p : H → Bool → ℝ) :
    mass (fun x => ∀ i, F i x) p = factor F p := by
  sorry

theorem search [DecidableEq H] {A : Type} (F : A → I → Choice H → Prop)
    (u : ∀ a i, unary (F a i)) (cost : A → ℝ) (w : A) :
    rankedMin (fun a => ∃ x, ∀ i, F a i x) cost w ↔
      rankedMin (fun a => (∀ i, active (F a i)) ∧ ∀ h, ∃ b, permits (F a) h b) cost w := by
  sorry

end ConstrainedSearchChallenge
