module
public import IndelMoments.Defs
public import IndelMoments.TreeLaw

@[expose] public section

namespace IndelMoments.Tree

noncomputable section

/- A fork has no evolutionary channel. Repeated forks therefore represent a
polytomy by bracketing independent branches, without adding zero-rate channels
or assuming the biological tree is binary. Only `edge` applies a channel. -/

-- Shared mathematical definition relocated unchanged to IndelMoments.Defs.

-- Shared mathematical definition relocated unchanged to IndelMoments.Defs.

-- Shared mathematical definition relocated unchanged to IndelMoments.Defs.

-- Shared mathematical definition relocated unchanged to IndelMoments.Defs.

-- Shared mathematical definition relocated unchanged to IndelMoments.Defs.

-- Shared mathematical definition relocated unchanged to IndelMoments.Defs.

-- Shared mathematical definition relocated unchanged to IndelMoments.Defs.

/- A context specifies every ancestral edge and all discarded sibling subtrees
above a selected branching point. The hole itself performs no evolution. -/
-- Shared mathematical definition relocated unchanged to IndelMoments.Defs.

-- Shared mathematical definition relocated unchanged to IndelMoments.Defs.

-- Shared mathematical definition relocated unchanged to IndelMoments.Defs.

-- Shared mathematical definition relocated unchanged to IndelMoments.Defs.

-- Shared mathematical definition relocated unchanged to IndelMoments.Defs.

theorem generate_valid (t : Evolution) (ht : t.Valid) (x : List Bool) :
    Valid (generate t x) := by
  revert x
  revert ht
  induction t with
  | tip => intro ht x; exact point_valid _
  | edge θ t ih =>
    intro ht x
    exact bind_valid _ _ (channel_valid θ ht.1 x) (fun y => ih ht.2 y)
  | fork t u iht ihu =>
    intro ht x
    exact bind_valid _ _ (iht ht.1 x) (fun a =>
      bind_valid _ _ (ihu ht.2 x) (fun b => point_valid (a, b)))

theorem tip_marginal {t : Evolution} (route : TipRoute t) (ht : t.Valid)
    (x : List Bool) (f : List Bool → ℝ) :
    mean (generate t x) (fun observed => f (tipValue route observed)) =
      mean (along (tipPath route) x) f := by
  revert x
  revert ht
  induction route with
  | tip => intro ht x; simp only [generate, tipValue, tipPath, along]
  | edge θ route ih =>
    intro ht x
    simp only [generate, tipValue, tipPath, along, mean_bind]
    apply mean_congr
    intro y
    exact ih ht.2 y
  | @left t u route ih =>
    intro ht x
    simp only [generate, tipValue, tipPath, mean_bind, mean_mapped]
    have he (a : Observation t) : mean (generate u x)
        (fun _ => f (tipValue route a)) = f (tipValue route a) :=
      mean_const _ (generate_valid u ht.2 x).1 _
    rw [mean_congr (generate t x) he]
    exact ih ht.1 x
  | @right t u route ih =>
    intro ht x
    simp only [generate, tipValue, tipPath, mean_bind, mean_mapped]
    rw [mean_const _ (generate_valid t ht.1 x).1]
    exact ih ht.2 x

theorem fork_tip_marginal {t u : Evolution} (left : TipRoute t) (right : TipRoute u)
    (ht : t.Valid) (hu : u.Valid) (x : List Bool)
    (f : List Bool → List Bool → ℝ) :
    mean (generate (.fork t u) x)
      (fun observed => f (tipValue left observed.1) (tipValue right observed.2)) =
      mean (along (tipPath left) x) (fun a =>
        mean (along (tipPath right) x) (fun b => f a b)) := by
  simp only [generate, mean_bind, mean_mapped]
  calc
    _ = mean (generate t x) (fun observed =>
          mean (along (tipPath right) x) (fun b => f (tipValue left observed) b)) := by
      apply mean_congr
      intro observed
      exact tip_marginal right hu x (f (tipValue left observed))
    _ = _ := tip_marginal left ht x (fun a =>
      mean (along (tipPath right) x) (fun b => f a b))

/-- Bracketing a polytomy does not insert an evolutionary edge and does not
change its joint distribution after the corresponding product reassociation. -/
theorem fork_association (t u v : Evolution) (x : List Bool)
    (f : Observation t → Observation u → Observation v → ℝ) :
    mean (generate (.fork t (.fork u v)) x)
      (fun observed => f observed.1 observed.2.1 observed.2.2) =
    mean (generate (.fork (.fork t u) v) x)
      (fun observed => f observed.1.1 observed.1.2 observed.2) := by
  simp only [generate, mean_bind, mean_mapped]

theorem plug_valid_focus (context : TreeContext) (t : Evolution)
    (ht : (plug context t).Valid) : t.Valid := by
  revert ht
  induction context with
  | hole => intro ht; exact ht
  | edge θ context ih => intro ht; exact ih ht.2
  | left context sibling ih => intro ht; exact ih ht.1
  | right sibling context ih => intro ht; exact ih ht.2

theorem context_marginal (context : TreeContext) (t : Evolution)
    (ht : (plug context t).Valid) (x : List Bool) (f : Observation t → ℝ) :
    mean (generate (plug context t) x) (fun observed => f (focusValue context observed)) =
      mean (along (contextPath context) x) (fun z => mean (generate t z) f) := by
  revert x
  revert ht
  induction context with
  | hole => intro ht x; simp only [plug, focusValue, contextPath, along, mean_point]
  | edge θ context ih =>
    intro ht x
    simp only [plug, generate, focusValue, contextPath, along, mean_bind]
    apply mean_congr
    intro y
    exact ih ht.2 y
  | left context sibling ih =>
    intro ht x
    simp only [plug, generate, focusValue, contextPath, mean_bind, mean_mapped]
    have he (a : Observation (plug context t)) : mean (generate sibling x)
        (fun _ => f (focusValue context a)) = f (focusValue context a) :=
      mean_const _ (generate_valid sibling ht.2 x).1 _
    rw [mean_congr (generate (plug context t) x) he]
    exact ih ht.1 x
  | right sibling context ih =>
    intro ht x
    simp only [plug, generate, focusValue, contextPath, mean_bind, mean_mapped]
    rw [mean_const _ (generate_valid sibling ht.1 x).1]
    exact ih ht.2 x

/-- All unobserved branches of the full finite generative tree are integrated
out. The resulting two-tip distribution is the actual channel fork at the
selected branching point. Equality holds for every test function, not merely
the moments subsequently used for parameter recovery. -/
theorem tree_pair_marginal (context : TreeContext) {t u : Evolution}
    (left : TipRoute t) (right : TipRoute u)
    (ht : (plug context (.fork t u)).Valid) (x : List Bool)
    (f : List Bool → List Bool → ℝ) :
    mean (generate (plug context (.fork t u)) x) (fun observed =>
      let focused := focusValue context observed
      f (tipValue left focused.1) (tipValue right focused.2)) =
      mean (forkLaw (contextPath context) (tipPath left) (tipPath right) x)
        (fun observed => f observed.1 observed.2) := by
  rw [context_marginal context (.fork t u) ht x (fun focused =>
    f (tipValue left focused.1) (tipValue right focused.2))]
  simp only [forkLaw, mean_bind, mean_mapped]
  apply mean_congr
  intro z
  have hfocus := plug_valid_focus context (.fork t u) ht
  exact fork_tip_marginal left right hfocus.1 hfocus.2 z f

/-- The same marginal reduction holds for any finite random root sequence.
Together with `generate_valid`, a valid root law defines a genuine joint law
on every observed leaf string. Formal part of `prop:tree-fork`. -/
theorem tree_pair_random_root (context : TreeContext) {t u : Evolution}
    (left : TipRoute t) (right : TipRoute u)
    (ht : (plug context (.fork t u)).Valid) (root : Law (List Bool))
    (f : List Bool → List Bool → ℝ) :
    mean (bind root (generate (plug context (.fork t u)))) (fun observed =>
      let focused := focusValue context observed
      f (tipValue left focused.1) (tipValue right focused.2)) =
      mean (bind root (forkLaw (contextPath context) (tipPath left) (tipPath right)))
        (fun observed => f observed.1 observed.2) := by
  simp only [mean_bind]
  apply mean_congr
  intro x
  exact tree_pair_marginal context left right ht x f

theorem random_tree_valid (t : Evolution) (ht : t.Valid) (root : Law (List Bool))
    (hroot : Valid root) : Valid (bind root (generate t)) := by
  exact bind_valid _ _ hroot (generate_valid t ht)

end

end IndelMoments.Tree
