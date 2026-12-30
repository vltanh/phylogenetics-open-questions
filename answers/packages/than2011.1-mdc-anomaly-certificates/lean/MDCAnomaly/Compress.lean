module

public import MDCAnomaly.Defs

@[expose] public section
namespace MDCAnomaly
open MDCAnomaly.Tree

private theorem pure_fork (A : ℕ) (x y : Tree) :
    pure A (fork x y) = (pure A x && pure A y) := by
  apply Bool.eq_iff_iff.mpr
  simp only [pure, mask, beq_iff_eq, Bool.and_eq_true]
  constructor
  · intro h
    constructor <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
      have e := congrArg (fun n : ℕ => n.testBit i) h <;>
      simp only [Nat.testBit_and, Nat.testBit_or] at * <;>
      cases hx : (mask x).testBit i <;> cases hy : (mask y).testBit i <;> cases ha : A.testBit i <;>
      simp_all
  · rintro ⟨hx, hy⟩
    rw [Nat.and_or_distrib_right, hx, hy]

@[simp] private theorem p_nil (A : ℕ) : project A [] = 0 := by simp [project]

@[simp] private theorem p_cons (A : ℕ) (x : Tree) (f : Forest) :
    project A (x :: f) = tag A x + project A f := by simp [project]

private theorem pieces_eq {A : ℕ} {x : Tree} (h : pure A x = true) :
    purePieces x A = 1 := by
  unfold pure at h
  rw [purePieces.eq_def, h]
  rfl

private theorem add_pair (A : ℕ) (x y : Tree) (s : State) :
    tag A (fork x y) + s = advance (pure A x) (pure A y) (tag A x + (tag A y + s)) := by
  have h : purePieces (fork x y) A =
      if pure A (fork x y) then 1 else purePieces x A + purePieces y A := by
    rw [purePieces]
    rfl
  simp only [tag, h, pure_fork]
  cases hx : pure A x <;> cases hy : pure A y <;>
    simp [advance, Prod.ext_iff, Nat.add_comm, Nat.add_assoc, Nat.add_left_comm,
      *]
  · exact pieces_eq hy
  · rw [pieces_eq hx, Nat.add_comm]

private theorem project_count (A : ℕ) (f : Forest) :
    (project A f).1 + (project A f).2.1 = f.length := by
  induction f with
  | nil => rfl
  | cons x xs ih =>
    rw [p_cons, List.length_cons]
    cases hx : pure A x <;> simp [tag, hx] <;> omega

theorem project_payoff (A : ℕ) (f : Forest) :
    payoff (project A f) = extra A f := by
  have h : (project A f).1 + (project A f).2.2 = (f.map fun t => purePieces t A).sum := by
    induction f with
    | nil => rfl
    | cons x xs ih =>
      rw [p_cons, List.map_cons, List.sum_cons, ← ih]
      cases hx : pure A x with
      | false => simp [tag, hx]; omega
      | true => simp [tag, hx, pieces_eq hx]; omega
  rw [payoff, extra, h]

private theorem fixed_count (A : ℕ) (x : Tree) (f : Forest) (F : State → ℝ) (a : State) :
    fixedPair x f (fun g => F (a + project A g)) =
      let s := a + (tag A x + project A f)
      ((project A f).1 : ℝ) * F (advance (pure A x) true s) +
        ((project A f).2.1 : ℝ) * F (advance (pure A x) false s) := by
  induction f generalizing a with
  | nil => simp [fixedPair]
  | cons y ys ih =>
    have hp : a + project A (fork x y :: ys) =
        advance (pure A x) (pure A y) (a + (tag A x + project A (y :: ys))) := by
      rw [p_cons, p_cons, ← add_assoc, add_comm _ (tag A (fork x y)), add_assoc,
        add_pair]
      congr 1
      ac_rfl
    have eq : a + tag A y + (tag A x + project A ys) =
        a + (tag A x + project A (y :: ys)) := by rw [p_cons]; ac_rfl
    rw [fixedPair, hp]
    simp only [p_cons, ← add_assoc]
    have e := ih (a + tag A y)
    simp only [p_cons, ← add_assoc] at eq e
    rw [e, eq]
    cases hy : pure A y <;> simp only [tag, hy] <;> norm_num <;> ring

private theorem pair_count (A : ℕ) (f : Forest) (F : State → ℝ) (a : State) :
    pairSum f (fun g => F (a + project A g)) =
      step (project A f).1 (project A f).2.1 (a + project A f) F := by
  induction f generalizing a with
  | nil => simp [pairSum, step]
  | cons x xs ih =>
    rw [pairSum, fixed_count]
    simp only [p_cons, ← add_assoc]
    rw [ih]
    have h : advance false true = advance true false := rfl
    cases hx : pure A x <;>
      simp only [step, tag, hx, h] <;>
      norm_num [Nat.one_add, Nat.choose_succ_succ] <;> ring

theorem project_pair (A : ℕ) (f : Forest) (F : State → ℝ) :
    pairSum f (fun g => F (project A g)) =
      step (project A f).1 (project A f).2.1 (project A f) F := by
  simpa using pair_count A f F 0

theorem project_paths (A : ℕ) (r : ℕ) (f : Forest) (F : State → ℝ) :
    paths r f (fun g => F (project A g)) = compressed r (project A f) F := by
  induction r generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [paths, ih, compressed]
    exact project_pair A f (fun t => compressed n t F)

theorem project_branch (A : ℕ) (q : ℝ) (f : Forest) (F : State → ℝ) :
    branch q f (fun g => F (project A g)) = pop q (project A f) F := by
  simp only [branch, pop, project_paths, project_count]

theorem project_walk (A : ℕ) (q : ℕ → ℝ) (s : Tree) (F : State → ℝ) :
    walk q s (fun g => F (project A g)) = flow q A s F := by
  induction s generalizing F with
  | leaf i => simp [walk, flow]
  | fork a b ih jh =>
    have h (f g : Forest) : project A (f ++ g) = project A f + project A g := by
      simp [project]
    let p := q (mask (fork a b))
    simp only [walk, flow, project_branch, h]
    rw [← ih (fun x => flow q A b (fun y => pop p (x + y) F))]
    congr 1
    funext f
    exact jh (fun y => pop p (project A f + y) F)

theorem one_clade (A : ℕ) (q : ℕ → ℝ) (s : Tree) :
    walk q s (fun f => (extra A f : ℝ)) = cladeWeight q s A := by
  simp only [cladeWeight, ← project_walk, project_payoff]

end MDCAnomaly
