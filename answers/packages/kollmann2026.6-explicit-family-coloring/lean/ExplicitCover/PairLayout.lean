module

public import ExplicitCover.PairRows

set_option autoImplicit false

@[expose] public section

namespace ExplicitCover
open ExplicitCover.Tree Finset

namespace Pairs
noncomputable section
open scoped Classical

variable {T U V : Tree} {F C : Family} {k x y z : ℕ} {A : Finset ℕ} {o : Orientation}

abbrev free (g : Job C k → ℕ) := fun i => g (.inr i)
abbrev forced (g : Job C k → ℕ) := fun i => g (.inl i)

def Must (U : Tree) (g : Job C k → ℕ) (j : Job C k) (x : ℕ) : Prop :=
  x ∈ U.leaves ∧ Sum.elim (fun A => x ∈ A.val) (fun i => x = free g i) j

lemma must_count (a : x ∈ U.leaves) (g : Job C k → ℕ) :
    count (fun j => Must U g j x) = demand C x + bag (free g) x := by
  rw [count_plus]
  congr 1
  · have w : (fun i => Must U g (.inl i) x) = (fun i : ↥C => x ∈ i.val) := by
      funext i
      simp [Must,a]
    rw [w,count,Nat.card_eq_fintype_card,demand]
  apply count_congr
  intro i
  simp [Must,a,eq_comm]

lemma must_unique (s : Split U V C) (d : Disjoint U.leaves V.leaves)
    (g : Job C k → ℕ) (j : Job C k) (x y : ℕ) (a : Must U g j x) (b : Must U g j y) : x = y := by
  cases j with
  | inl i => exact s.unique d i.property a.1 b.1 a.2 b.2
  | inr i => exact Eq.trans (show x = free g i from a.2) (Eq.symm b.2)

def Fits (U : Tree) (g : Job C k → ℕ) (v : Fin k → ℕ) :=
  ∀ x ∈ U.leaves, demand C x + bag (free g) x ≤ bag v x

lemma Fits.get (s : Split U V C) (d : Disjoint U.leaves V.leaves)
    (b : C.card ≤ k) {g : Job C k → ℕ} {v : Fin k → ℕ} (h : Fits U g v) :
    ∃ f : Job C k ≃ Fin k, ∀ j x, Must U g j x → v (f j) = x := by
  apply fill_jobs _ _ ((job_size b).trans (Fintype.card_fin _).symm) (must_unique s d g)
  intro x
  by_cases hx : x ∈ U.leaves
  · rw [must_count hx]
    exact h _ hx
  simp [count_sum,Must,hx]

lemma fits_of (g : Job C k → ℕ) (v : Fin k → ℕ) (e : Job C k ≃ Fin k)
    (a : ∀ j x, Must U g j x → v (e j) = x) : Fits U g v := by
  intro x hx
  rw [← must_count hx,← bag_comp e v]
  exact count_le _ _ (fun i => a i x)

def lost (U V : Tree) (R : Rows k) (i : Fin k) :=
  if R i [] then L U R i else Rgt V R i

def Legal (U V : Tree) (g : Job C k → ℕ) :=
  (∀ A : ↥C, forced g A ∈ A.val) ∧ (∀ i, free g i ∈ (fork U V).leaves)

structure Layout (U V : Tree) (C : Family) (R : Rows k) (e : Job C k ≃ Fin k)
    (g : Job C k → ℕ) : Prop where
  cross : ∀ A : ↥C, A.val = {L U R (e (.inl A)),Rgt V R (e (.inl A))}
  first : ∀ j, g j = lost U V R (e j)

variable {R : Rows k} {e : Job C k ≃ Fin k} {g : Job C k → ℕ}

lemma Layout.pos (m : Layout U V C R e g) (j : Job C k) :
    g j = L U R (e j) ∨ g j = Rgt V R (e j) := by
  rw [m.first j,lost]
  split <;> simp

lemma Layout.legal (m : Layout U V C R e g) : Legal U V g := by
  constructor
  · intro i
    have w := m.pos (.inl i)
    simpa only [forced,m.cross i,mem_insert,mem_singleton] using w
  intro i
  rw [fork_leaves]
  unfold free
  rcases m.pos (.inr i) with w|w
  · rw [w]; exact mem_union_left _ (last_in ..)
  rw [w]; exact mem_union_right _ (last_in ..)

lemma Layout.capacity (m : Layout U V C R e g) (d : Disjoint U.leaves V.leaves) :
    Fits U g (L U R) ∧ Fits V g (Rgt V R) := by
  constructor
  · apply fits_of _ _ e
    intro j x p
    have ne := separated d p.1 (last_in V (below R true (e j)))
    rcases j with A|i
    · have z : x ∈ A.val := p.2
      rw [m.cross,mem_insert,mem_singleton] at z
      exact (z.resolve_right ne).symm
    have z : x = free g i := p.2
    exact ((m.pos (.inr i)).resolve_right (fun h => ne (z.trans h))).symm.trans z.symm
  apply fits_of _ _ e
  intro j x p
  have ne := separated d.symm p.1 (last_in U (below R false (e j)))
  rcases j with A|i
  · have z : x ∈ A.val := p.2
    rw [m.cross,mem_insert,mem_singleton] at z
    exact (z.resolve_left ne).symm
  have z : x = free g i := p.2
  exact ((m.pos (.inr i)).resolve_left (fun h => ne (z.trans h))).symm.trans z.symm

lemma Layout.balance (m : Layout U V C R e g) (x : ℕ) :
    bag (out (fork U V) R) x + bag g x = bag (L U R) x + bag (Rgt V R) x := by
  rw [← bag_comp e,← bag_comp e (L U R),← bag_comp e (Rgt V R)]
  simp only [bag,count_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Function.comp_apply,m.first,lost,out,L,Rgt,below,(canonical_rule U V (R (e i))).2]
  cases R (e i) [] <;> simp [win, add_comm] <;> congr 1

lemma missing (a : x ∉ U.leaves) (R : Rows k) : bag (out U R) x = 0 := by
  have n (i) : out U R i ≠ x := by
    intro e
    exact a (e ▸ last_in U (R i))
  simp [bag,count_sum,n]

lemma Layout.bal (m : Layout U V C R e g) (d : Disjoint U.leaves V.leaves) :
    (∀ x ∈ U.leaves, bag (out (fork U V) R) x + bag g x = bag (L U R) x) ∧
    (∀ x ∈ V.leaves, bag (out (fork U V) R) x + bag g x = bag (Rgt V R) x) := by
  constructor
  · intro x hx
    rw [m.balance, missing (disjoint_left.mp d hx), add_zero]
  intro x hx
  rw [m.balance, missing (disjoint_right.mp d hx), zero_add]

end
end Pairs

end ExplicitCover
