module

public import ConstrainedSearch

set_option autoImplicit false

@[expose] public section

namespace ConstrainedSearchChallenge
open ConstrainedSearch
variable {V H I : Type}

theorem arc_rank (N : Network V H) (x : Choice H) {u v : V} (e : N.arc x u v) :
    N.rank v < N.rank u := by
  exact ConstrainedSearch.arc_rank N x e

theorem path_change (N : Network V H) (x y : Choice H) (h : H) (a : apart x y h)
    {v z : V} (p : N.below x v z) (q : ¬N.below y v z) :
    N.below x v (N.parent h (x h)) ∧ N.below x (N.ret h) z ∧ ¬N.below y v (N.ret h) := by
  exact ConstrainedSearch.path_change N x y h a p q

theorem lost_side (N : Network V H) (x y : Choice H) (h : H) (a : apart x y h)
    {v z : V} (p : N.below x v z) (q : ¬N.below y v z) : N.side v h := by
  exact ConstrainedSearch.lost_side N x y h a p q

theorem cycle_support (N : Network V H) (one : N.unique) (root : N.rooted) (v : V)
    (h : H) (s : N.side v h) : N.onCycle v h := by
  exact ConstrainedSearch.cycle_support N one root v h s

theorem cycle_local (N : Network V H) (one : N.unique) (root : N.rooted)
    (sep : N.separate) : N.locality := by
  exact ConstrainedSearch.cycle_local N one root sep

theorem key_exact [Fintype H] (N : Network V H) (v : V) (i : Option H)
    (cover : ∀ h, N.side v h → i = some h) (z : V) :
    depends (fun x => N.below x v z) i := by
  exact ConstrainedSearch.key_exact N v i cover z

theorem sampled [Fintype H] [DecidableEq H] (N : Network V H) (v : V) (i : Option H)
    (cover : ∀ h, N.side v h → i = some h) (x : Choice H) (z : V) :
    z ∈ (N.sample v i).val x ↔ N.below x v z := by
  exact ConstrainedSearch.sampled N v i cover x z

theorem local_step (N : Network V H) (T : V → Row H V) (ok : N.checked T)
    (x : Choice H) (v z : V) : z ∈ (T v).val x ↔ N.step T x v z := by
  exact ConstrainedSearch.local_step N T ok x v z

theorem sound (N : Network V H) (T : V → Row H V) (ok : N.checked T)
    (x : Choice H) (v z : V) : z ∈ (T v).val x ↔ N.below x v z := by
  exact ConstrainedSearch.sound N T ok x v z

theorem complete [Fintype H] [DecidableEq H] (N : Network V H) (locality : N.locality) :
    ∃ i : V → Option H, N.checked (fun v => N.sample v (i v)) := by
  exact ConstrainedSearch.complete N locality

theorem laminar (N : Network V H) (one : N.unique) (T : V → Row H V) (ok : N.checked T)
    (x : Choice H) (u v : V) : ¬crosses ((T u).val x) ((T v).val x) := by
  exact ConstrainedSearch.laminar N one T ok x u v

theorem crossing_witness (N : Network V H) (T : V → Row H V) (ok : N.checked T)
    (bin : N.binary) (root : N.rooted) (p : Pair V) (tax : N.taxa p)
    (a : p.left.Nonempty) (b : p.right.Nonempty) :
    binaryOn T p := by
  exact ConstrainedSearch.crossing_witness N T ok bin root p tax a b

theorem incompatible (N : Network V H) (one : N.unique) (T : V → Row H V)
    (ok : N.checked T) (x : Choice H) (p q : Pair V) (conflict : exclusive p q) :
    shows T p x → ¬shows T q x := by
  exact ConstrainedSearch.incompatible N one T ok x p q conflict

theorem one_switch (N : Network V H) (one : N.unique) (T : V → Row H V)
    (ok : N.checked T) (bin : N.binary) (root : N.rooted) (p : Pair V)
    (tax : N.taxa p) (a : p.left.Nonempty) (b : p.right.Nonempty) :
    (∀ x, shows T p x) ∨ (∀ x, ¬shows T p x) ∨
      ∃ h d, ∀ z, shows T p z ↔ z h = d := by
  exact ConstrainedSearch.one_switch N one T ok bin root p tax a b

theorem complemented (f : Choice H → Prop) (u : unary f) :
    unary (fun x => ¬f x) := by
  exact ConstrainedSearch.complemented f u

theorem displayed_literal (N : Network V H) (one : N.unique) (T : V → Row H V)
    (ok : N.checked T) (bin : N.binary) (root : N.rooted) (p : Pair V)
    (tax : N.taxa p) (a : p.left.Nonempty) (b : p.right.Nonempty) (want : Bool) :
    unary (fun x => shows T p x ↔ want = true) := by
  exact ConstrainedSearch.displayed_literal N one T ok bin root p tax a b want

theorem actual_literal [Fintype H] (N : Network V H) (one : N.unique)
    (root : N.rooted) (bin : N.binary) (sep : N.separate)
    (p : Pair V) (tax : N.taxa p) (a : p.left.Nonempty) (b : p.right.Nonempty)
    (want : Bool) : unary (fun x => N.displays p x ↔ want = true) := by
  exact ConstrainedSearch.actual_literal N one root bin sep p tax a b want

theorem sample_rule [DecidableEq H] (f : Choice H → Prop) (u : unary f) (x : Choice H) :
    f x ↔ active f ∧ ∀ h, allows f h (x h) := by
  exact ConstrainedSearch.sample_rule f u x

theorem joint_sample [DecidableEq H] (F : I → Choice H → Prop) (u : ∀ i, unary (F i)) (x : Choice H) :
    (∀ i, F i x) ↔ (∀ i, active (F i)) ∧ cylinder (permits F) x := by
  exact ConstrainedSearch.joint_sample F u x

theorem feasible [DecidableEq H] (F : I → Choice H → Prop) (u : ∀ i, unary (F i)) :
    (∃ x, ∀ i, F i x) ↔ (∀ i, active (F i)) ∧ ∀ h, ∃ b, permits F h b := by
  exact ConstrainedSearch.feasible F u

theorem pairwise_test [DecidableEq H] (F : I → Choice H → Prop) (u : ∀ i, unary (F i)) :
    (∃ x, ∀ i, F i x) ↔ ∀ i j, ∃ x, F i x ∧ F j x := by
  exact ConstrainedSearch.pairwise_test F u

theorem constrained [Fintype H] [DecidableEq H] (N : Network V H) (one : N.unique)
    (root : N.rooted) (bin : N.binary) (sep : N.separate) (P : I → Pair V)
    (tax : ∀ i, N.taxa (P i)) (a : ∀ i, (P i).left.Nonempty)
    (b : ∀ i, (P i).right.Nonempty) (want : I → Bool) :
    let F := fun i x => N.displays (P i) x ↔ want i = true
    (∃ x, ∀ i, F i x) ↔ (∀ i, active (F i)) ∧ ∀ h, ∃ d, permits F h d := by
  exact ConstrainedSearch.constrained N one root bin sep P tax a b want

theorem product [DecidableEq H] [Fintype H] (F : I → Choice H → Prop) (u : ∀ i, unary (F i))
    (p : H → Bool → ℝ) :
    mass (fun x => ∀ i, F i x) p = factor F p := by
  exact ConstrainedSearch.product F u p

theorem search [DecidableEq H] {A : Type} (F : A → I → Choice H → Prop)
    (u : ∀ a i, unary (F a i)) (cost : A → ℝ) (w : A) :
    rankedMin (fun a => ∃ x, ∀ i, F a i x) cost w ↔
      rankedMin (fun a => (∀ i, active (F a i)) ∧ ∀ h, ∃ b, permits (F a) h b) cost w := by
  exact ConstrainedSearch.search F u cost w

end ConstrainedSearchChallenge
