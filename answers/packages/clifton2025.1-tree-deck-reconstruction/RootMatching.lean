module
public import RootHistogram
public import MultideckBounds
import Mathlib.Tactic
@[expose] public section
namespace TreeReconstruction
open LeafGrowth UniversalHeight

def Shares (A B C D:Tree) := code A=code C ∨ code A=code D ∨ code B=code C ∨ code B=code D

theorem pendant_range (A B:Tree) (k:ℕ) (room:leaves A<k-1) (high:3≤k) :
    leaves A*(leaves B).choose (k-1) ≤ hist .leaf k (.node A B) ∧
    hist .leaf k (.node A B) ≤ leaves A*(leaves B).choose (k-1)+(leaves B).choose k := by
  rw [hist_node _ _ _ _ (by change 1<k;omega),hist_zero (by omega : leaves A<k)]
  simp only [tip_mult,leaves,Nat.choose_eq_zero_of_lt room,mul_zero,add_zero,zero_add]
  have:=hist_bound .leaf k B (by change 2*1<k;omega)
  omega

private theorem visible_large (A B:Tree) (k:ℕ) (small:leaves B<k) (enough:k≤leaves A+leaves B) :
    0<hist B k (.node A B) := by
  rw [hist_node _ _ _ _ small]
  have positive:=Nat.mul_pos (self_positive B) (Nat.choose_pos (by omega : k-leaves B≤leaves A))
  omega

private theorem seen {t A B:Tree} {k:ℕ} (at':leaves t<k) (a:leaves A<k) (b:leaves B<k)
    (visible:0<hist t k (.node A B)) : Emb t A ∨ Emb t B := by
  rw [hist_node _ _ _ _ at',hist_zero a,hist_zero b] at visible
  by_contra! none
  have x:multiplicity t A=0:=by by_contra! h;exact none.1 ((positive_iff ..).mp (by omega))
  have y:multiplicity t B=0:=by by_contra! h;exact none.2 ((positive_iff ..).mp (by omega))
  simp [x,y] at visible

private theorem both_large {A B C D:Tree} {k n:ℕ} (ab:leaves A≤leaves B) (cd:leaves C≤leaves D)
    (sz:leaves A+leaves B=n) (sz':leaves C+leaves D=n) (kn:k≤n)
    (smallB:leaves B<k) (smallD:leaves D<k) (eq:SameMulti k (.node A B) (.node C D)) : Shares A B C D := by
  have eB:=visible_large A B k smallB (by omega)
  have eD:=visible_large C D k smallD (by omega)
  rw [hist_eq eq] at eB;rw [←hist_eq eq] at eD
  have u:=seen smallB (by omega : leaves C<k) smallD eB
  have v:=seen smallD (by omega : leaves A<k) smallB eD
  have bd:leaves B=leaves D:=by rcases u with x|x <;> rcases v with y|y <;>
                                have:=x.leaves_le <;> have:=y.leaves_le <;> omega
  rcases u with x|x
  · have:=x.leaves_le
    exact Or.inr (Or.inr (.inl (full_shape x (by omega))))
  · exact Or.inr (Or.inr (.inr (full_shape x bd)))

private theorem same_small {A B C D:Tree} {k:ℕ} (ac:leaves A=leaves C) (bd:leaves B=leaves D)
    (twice:2*leaves A<k)
    (majority:(leaves B).choose k < (leaves B).choose (k-leaves A))
    (obs:SameMulti k (.node A B) (.node C D)) : code A=code C := by
  have a:=leaves_pos A
  by_contra different
  have absent:multiplicity A C=0:=by
    by_contra! pos
    exact different (full_shape ((positive_iff ..).mp (by omega)) ac)
  have eq:=hist_eq obs A
  rw [hist_node _ _ _ _ (by omega),hist_node _ _ _ _ (by omega),
      hist_zero (by omega : leaves A<k),hist_zero (by omega : leaves C<k),
      Nat.choose_eq_zero_of_lt (show leaves A<k-leaves A by omega),
      Nat.choose_eq_zero_of_lt (show leaves C<k-leaves A by omega),absent] at eq
  simp only [mul_zero,zero_mul,add_zero,zero_add,←bd] at eq
  have p:=self_positive A
  have large: (leaves B).choose (k-leaves A) ≤ multiplicity A A*(leaves B).choose (k-leaves A) := by
    simpa using Nat.mul_le_mul_right ((leaves B).choose (k-leaves A)) (show 1≤multiplicity A A from p)
  have bound:=hist_bound A k D twice;rw [←bd] at bound;omega

/-- If a small original branch can disappear from the sample, the count
of pendant-root cards identifies its size, and the size-a daughter of the
original tree then has strictly more occurrences than all promoted cards. -/
theorem root_share {n k d:ℕ} {A B C D:Tree} (nd:n=k+d) (room:3*d+2≤n)
    (high:4≤k) (sz:leaves A+leaves B=n) (sz':leaves C+leaves D=n)
    (ab:leaves A≤leaves B) (cd:leaves C≤leaves D)
    (interval:∀{a c:ℕ},0<a→a<c→a≤d+1→c≤n-c→
       c*(n-c).choose (k-1)+(n-c).choose k < a*(n-a).choose (k-1))
    (major:∀{a:ℕ},0<a→a≤d→(n-a).choose k < (n-a).choose (k-a))
    (obs:SameMulti k (.node A B) (.node C D)) : Shares A B C D := by
  have a:=leaves_pos A;have c:=leaves_pos C
  by_cases small:leaves A≤d ∨ leaves C≤d
  · have left:=pendant_range A B k (by omega) (by omega)
    have right:=pendant_range C D k (by omega) (by omega)
    rw [hist_eq obs] at left
    have b:n-leaves A=leaves B:=by omega
    have e:n-leaves C=leaves D:=by omega
    have ac:leaves A=leaves C:=by
      rcases lt_trichotomy (leaves A) (leaves C) with less|eq|gt
      · have h:=interval a less (by omega) (by omega)
        rw [b,e] at h;omega
      · exact eq
      · have h:=interval c gt (by omega) (by omega)
        rw [b,e] at h;omega
    have mx:=major a (show leaves A≤d by omega);rw [b] at mx
    exact .inl (same_small ac (by omega) (by omega) mx obs)
  · apply both_large ab cd sz sz' (by omega) (by omega) (by omega) obs

end TreeReconstruction
