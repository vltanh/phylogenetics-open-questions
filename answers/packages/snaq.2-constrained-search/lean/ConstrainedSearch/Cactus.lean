module

public import ConstrainedSearch.Filter

@[expose] public section

namespace ConstrainedSearch

open Relation
variable {V H : Type}

/-- `lem:cycle` A vertex separating the parents lies on their cycle. -/
theorem cycle_support (N : Network V H) (one : N.unique) (root : N.rooted) (v : V)
    (h : H) (s : N.side v h) : N.onCycle v h := by
  classical
  obtain ⟨x,p,q⟩ := s
  obtain ⟨r,rt⟩ := root x
  have good : ∃ n, ∃ a, N.rank a = n ∧ N.meets x h a :=
    ⟨_,r,rfl,fun _ => rt _⟩
  obtain ⟨a,g,b⟩ := Nat.find_spec good
  have path : N.below x a v := by
    rcases ancestors N one x (b (x h)) p with k|k
    · exact k
    exact (q (k.trans (b _))).elim
  refine .inr ⟨x,a,b,?_,path,x h,p⟩
  intro w hw
  rw [g]
  exact Nat.find_min' good ⟨w,rfl,hw⟩

/-- `lem:cycle` Disjoint cycles limit each vertex to a single influence. -/
theorem cycle_local (N : Network V H) (one : N.unique) (root : N.rooted)
    (sep : N.separate) : N.locality := by
  exact fun v i j a b => sep v i j (cycle_support N one root v i a)
    (cycle_support N one root v j b)

/-- `thm:literal` The literal property holds for reachability in the original network. -/
theorem actual_literal [Fintype H] (N : Network V H) (one : N.unique)
    (root : N.rooted) (bin : N.binary) (sep : N.separate)
    (p : Pair V) (tax : N.taxa p) (a : p.left.Nonempty) (b : p.right.Nonempty)
    (want : Bool) : unary (fun x => N.displays p x ↔ want = true) := by
  classical
  obtain ⟨i,t⟩ := complete N (cycle_local N one root sep)
  let T : V → Row H V := fun v => N.sample v (i v)
  have rows (x : Choice H) (v : V) : {z | N.below x v z} = (T v).val x :=
    Set.ext fun z => (sound N T t x v z).symm
  have eq : N.displays p = shows T p := by
    funext x
    unfold Network.displays shows
    simp only [rows]
  rw [eq]
  exact displayed_literal N one T t bin root p tax a b want

variable {I : Type}

/-- `thm:filter` The sample test decides actual simultaneous display and exclusion. -/
theorem constrained [Fintype H] [DecidableEq H] (N : Network V H) (one : N.unique)
    (root : N.rooted) (bin : N.binary) (sep : N.separate) (P : I → Pair V)
    (tax : ∀ i, N.taxa (P i)) (a : ∀ i, (P i).left.Nonempty)
    (b : ∀ i, (P i).right.Nonempty) (want : I → Bool) :
    let F := fun i x => N.displays (P i) x ↔ want i = true
    (∃ x, ∀ i, F i x) ↔ (∀ i, active (F i)) ∧ ∀ h, ∃ d, permits F h d := by
  exact feasible _ fun i => actual_literal N one root bin sep (P i) (tax i) (a i) (b i) (want i)

end ConstrainedSearch
