module

public import QfmExact.Passes
public import QfmExact.Count

@[expose] public section

namespace QfmExact

open Finset

variable {t : Tree} {L R p : Rooted} {A B C D X : Side} {d : ℕ}

variable {i j : Input} {m : ℕ → ℕ} {W : Side}

variable {L : Side} {moves : List ℕ} {x : ℕ} {z : ℤ} {k : ℕ}

theorem feasible_prefix (f : Feasible i A) (p : Trail i A L moves)
    (q : IsPrefixCut A moves C) : Feasible i C := by
  induction moves generalizing A L with
  | nil =>
    obtain ⟨j,h,e⟩ := q
    simp [after] at e
    exact e.symm ▸ f
  | cons x ms ih =>
    obtain ⟨h,u⟩ := trail_cons.mp p
    rcases prefix_cons.mp q with rfl|k
    · exact f
    · exact ih h.1.2 u k

theorem refinement_exists (i : Input) (A : Side) (f : Feasible i A) :
    ∃ C, Refines i A C := by
  let F := i.taxa.powerset
  have ne : F.Nonempty := ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  obtain ⟨K,_,hm⟩ := exists_max_image F i.score ne
  suffices ∀ n : ℕ, (i.score K - i.score A).toNat ≤ n → ∃ C, Refines i A C by
    exact this _ le_rfl
  intro n
  induction n using Nat.strong_induction_on generalizing A with
  | ind n ih =>
    intro lim
    obtain ⟨moves,tr⟩ := trail_exists i A ∅
    have p := pass_iff.mpr (And.intro f tr)
    obtain ⟨k,hk,hi⟩ := exists_max_image (range (moves.length+1))
      (fun j => i.score (after A (moves.take j))) ⟨0,by simp⟩
    let B := after A (moves.take k)
    have seen : IsPrefixCut A moves B := ⟨k,Nat.le_of_lt_succ (mem_range.mp hk),rfl⟩
    have maxB : ∀ C, IsPrefixCut A moves C → i.score C ≤ i.score B := by
      rintro _ ⟨j,h,rfl⟩
      exact hi j (mem_range.mpr (Nat.lt_succ_of_le h))
    rcases lt_or_ge (i.score A) (i.score B) with inc|stop
    · have fB := feasible_prefix f tr seen
      have bound := hm B (mem_powerset.mpr fB.1)
      have lt : (i.score K - i.score B).toNat < n := by omega
      obtain ⟨C,r⟩ := ih _ lt B fB le_rfl
      exact ⟨C,.improve p seen inc maxB r⟩
    exact ⟨A,.stop p (fun _ q => le_trans (maxB _ q) stop)⟩

theorem Refines.stopPass (f : Refines i A C) :
    ∃ moves, Pass i C moves ∧ ∀ B, IsPrefixCut C moves B → i.score B ≤ i.score C := by
  induction f with
  | stop p h => exact ⟨_,p,h⟩
  | improve _ _ _ _ _ ih => exact ih

theorem Same.trans (h : Same i j) {k : Input} (r : Same j k) : Same i k :=
  ⟨h.1.trans r.1,fun f => (h.2 f).trans (r.2 f)⟩

theorem Same.pass (h : Same i j) (p : Pass i A moves) : Pass j A moves := by
  unfold Pass Feasible Eligible RankLE at *
  simp only [Feasible,h.1,h.score,h.sat] at p
  exact p

theorem Same.refine (h : Same i j) (r : Refines i A C) : Refines j A C := by
  induction r with
  | stop p low =>
    simp only [h.score] at low
    exact .stop (h.pass p) low
  | improve p pf inc hm _ ih =>
    simp only [h.score] at inc hm
    exact .improve (h.pass p) pf inc hm ih

theorem Same.init (h : Same i j) : AdmissibleStart i A ↔ AdmissibleStart j A := by
  simp only [AdmissibleStart,Feasible,h.1,h.sat]

theorem checked_improvement (tree : Tree) (mass : ℕ → ℕ) (checked : Checked tree mass)
    (start : Side) (moves : List ℕ) (nonedge : start ∉ tree.splits)
    (p : Pass (Input.ofTree tree mass) start moves) :
    ∃ cut, IsPrefixCut start moves cut ∧
      (Input.ofTree tree mass).score start < (Input.ofTree tree mass).score cut := by
  exact (pass_screen_iff _ _ p.1).mp (checked start p.1 nonedge) moves p

end QfmExact
