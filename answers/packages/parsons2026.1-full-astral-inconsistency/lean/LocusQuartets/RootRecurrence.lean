module

public import LocusQuartets.RootSum

@[expose] public section

namespace LocusQuartets.Root

/-- Reducing the masks before each sum makes equal subproblems share a
common index during kernel evaluation. -/
def atMask (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0
  | k+1 => f (k+1)

theorem atMask_eq (f : ℕ → ℕ) (m : ℕ) : atMask f m = f m := by
  cases m <;> rfl

def rankings : ℕ → ℕ → ℕ
  | 0, m => if size m == 1 then 1 else 0
  | d+1, m => atMask (fun m =>
    if size m == 1 then 1 else
    ((cuts m).map fun (x,y) => atMask (fun a => atMask (fun b =>
       shuffles a b * rankings d a * rankings d b) y) x).sum) m

/-- The three terms count votes at the last merger, in its left subtree
and in its right subtree. -/
def tally (p : Pattern) (agg : Bool) (s : Split) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d+1, m => atMask (fun m =>
    if colors p m < 3 || size m == 1 then 0 else
    ((cuts m).map fun (x,y) => atMask (fun a => atMask (fun b =>
      shuffles a b * (localVote p agg s a b * rankings d a * rankings d b +
        carry p agg a b * tally p agg s d a * rankings d b +
        carry p agg b a * rankings d a * tally p agg s d b)) y) x).sum) m

theorem rankings_eq (d m : ℕ) : rankings d m = weight (histories d m) := by
  induction d generalizing m with
  | zero =>
    simp only [rankings, histories]
    split <;> simp [weight]
  | succ d ih =>
    by_cases h : size m = 1
    · rw [rankings, atMask_eq, histories]
      simp [h, weight]
    · rw [rankings, atMask_eq, weight_sum m d h]
      simp only [beq_iff_eq, h, ite_false, atMask_eq, ih]

theorem tally_eq (p : Pattern) (agg : Bool) (s : Split) (d m : ℕ) :
    tally p agg s d m = points p agg s (histories d m) := by
  induction d generalizing m with
  | zero =>
    simp only [tally, histories]
    split <;> simp [points, complete, score]
  | succ d ih =>
    rw [tally, atMask_eq]
    by_cases h : size m = 1
    · rw [histories]
      simp [h, points, complete, score]
    · by_cases small : colors p m < 3
      · rw [points_small agg s m _ small]
        simp [small]
      · rw [points_sum p agg s m d h]
        simp only [small, decide_false, Bool.false_or, beq_iff_eq, h, ite_false, atMask_eq,
          rankings_eq, ih]

theorem count_eq (m : ℕ) : count m = rankings (size m - 1) m :=
  (rankings_eq _ _).symm

theorem votes_eq (p : Pattern) (agg : Bool) (s : Split) (m : ℕ) (h : colors p m = 4) :
    votes p agg s m = tally p agg s (size m - 1) m := by
  rw [tally_eq, points_votes _ _ _ h]

end LocusQuartets.Root
