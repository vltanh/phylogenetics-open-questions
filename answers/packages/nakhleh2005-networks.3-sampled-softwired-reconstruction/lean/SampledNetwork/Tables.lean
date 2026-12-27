module

public import SampledNetwork.Displays

set_option autoImplicit false

@[expose] public section

namespace SampledNetwork
open Relation Finset
open scoped Classical BigOperators

noncomputable section



structure Table (n k : ℕ) where
  edge : Fin n → Fin n → Bool
  root : Fin n
  leaf : Fin k ↪ Fin n
  time : Fin n → ℕ

namespace Table

variable {n k : ℕ} (A : Table n k)

def net : Network (Fin n) (Fin k) where
  arc u v := A.edge u v
  root := A.root
  leaf := A.leaf

def input (v : Fin n) := (univ.filter fun u => A.edge u v = true).card
def output (u : Fin n) := (univ.filter fun v => A.edge u v = true).card

lemma ins (v : Fin n) : A.net.indegree v = A.input v := by
  unfold Network.indegree input
  congr 1
  apply filter_congr
  exact fun _ _ => Iff.rfl

lemma outs (v : Fin n) : A.net.outdegree v = A.output v := by
  unfold Network.outdegree output
  congr 1
  apply filter_congr
  exact fun _ _ => Iff.rfl

abbrev good :=
  (∀ u v, A.edge u v → u < v) ∧
  A.input A.root = 0 ∧ A.output A.root = 2 ∧
  (∀ v, A.output v = 0 ↔ ∃ x, A.leaf x = v) ∧
  (∀ x, A.input (A.leaf x) = 1) ∧
  (∀ v, v ≠ A.root → 0 < A.output v →
    (A.input v = 1 ∧ A.output v = 2) ∨ (A.input v = 2 ∧ A.output v = 1)) ∧
  (∀ v, A.input v ≠ 2 → 0 < A.output v → ∃ w, A.edge v w ∧ A.input w = 1) ∧
  (∀ u v, A.edge u v → if A.input v = 2 then A.time u = A.time v else A.time u < A.time v)

abbrev all_trees := ∀ v, 0 < A.output v → ∃ w, A.edge v w ∧ A.input w = 1

lemma binary (a : A.good) : A.net.binary := by
  obtain ⟨less,ri,ro,leaves,li,rest,child,_⟩ := a
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have strict {u v} (e : TransGen A.net.arc u v) : u < v := by
      induction e with
      | single b => exact less _ _ b
      | tail _ b ih => exact ih.trans (less _ _ b)
    exact fun _ e => lt_irrefl _ (strict e)
  · intro v
    apply reach_iff.mpr
    induction v using (measure Fin.val).wf.induction with
    | h v ih =>
      by_cases root : v = A.root
      · subst v
        exact .refl
      have cnt : 0 < A.net.indegree v := by
        rw [A.ins]
        by_cases leaf : A.output v = 0
        · obtain ⟨i,rfl⟩ := (leaves v).mp leaf
          rw [li]
          decide
        rcases rest _ root (Nat.pos_of_ne_zero leaf) with ⟨e,_⟩|⟨e,_⟩ <;> omega
      obtain ⟨u,m⟩ := card_pos.mp (show 0 < (A.net.pa v).card from cnt)
      have e := Network.mem_pa.mp m
      exact (ih u (less _ _ e)).tail e
  · rw [A.ins]; exact ri
  · rw [A.outs]; exact ro
  · intro v; rw [A.outs]; exact leaves v
  · intro i; rw [A.ins]; exact li i
  · intro v; rw [A.ins,A.outs]; exact rest v
  intro v
  unfold Network.retic
  simp only [ins,outs]
  exact child v

lemma tree (a : A.good) (b : A.all_trees) : A.net.binaryTreeChild := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,_⟩ := A.binary a
  refine ⟨h1,h2,h3,h4,h5,h6,h7,?_⟩
  intro v
  simp only [ins,outs]
  exact b v

lemma temporal (a : A.good) : A.net.temporal A.time := by
  intro u v
  rw [A.ins]
  exact a.2.2.2.2.2.2.2 u v

abbrev exits (f : Fin n → Fin n) :=
  ∀ v, if A.input v = 2 then ∃ u, A.edge v u ∧ f v = f u else f v = v

lemma exit_eq (a : A.good) (f : Fin n → Fin n) (cert : A.exits f)
    {u v} (r : A.net.Exit u v) : f u = v := by
  induction r with
  | @last x n =>
    rw [Network.retic,A.ins] at n
    simpa [n] using cert x
  | @next x y z r b _ ih =>
    have one := (A.binary a).retic_out r
    rw [Network.retic,A.ins] at r
    obtain ⟨w,c,e⟩ := (ite_eq_left r).mp (cert x)
    exact e.trans (by rw [Network.one_ch one c b]; exact ih)

lemma skeleton (a : A.good) (f : Fin n → Fin n) (cert : A.exits f) (u v : Fin n) :
    A.net.skeletonArc u v ↔ A.input u ≠ 2 ∧ ∃ w, A.edge u w ∧ f w = v := by
  rw [Network.skel_iff,Network.retic,A.ins]
  refine and_congr_right fun _ => exists_congr fun w => and_congr_right fun _ => ?_
  obtain ⟨z,d⟩ := (A.binary a).exit w
  exact ⟨A.exit_eq a f cert,fun e => (e.symm.trans (A.exit_eq a f cert d)).symm ▸ d⟩

end Table

end

end SampledNetwork
