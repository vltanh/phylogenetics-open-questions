module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Tactic

/-! Quartet scores, subset dynamic programming, and conditioning symmetric pair kernels. -/
@[expose] public section
namespace QuartetAlgorithms
open Finset

inductive Tree (α : Type*) where
  | leaf (x : α)
  | fork (l r : Tree α)
deriving DecidableEq, Repr

namespace Tree
variable {α : Type*}

def leaves [DecidableEq α] : Tree α → Finset α
  | leaf x => {x}
  | fork l r => l.leaves ∪ r.leaves

def Legal [DecidableEq α] : Tree α → Prop
  | leaf _ => True
  | fork l r => l.Legal ∧ r.Legal ∧ Disjoint l.leaves r.leaves

theorem leaves_nonempty [DecidableEq α] (t : Tree α) : t.leaves.Nonempty := by
  induction t with
  | leaf _ => simp [leaves]
  | fork l r ih _ => exact ih.mono (subset_union_left ..)

end Tree

/-- A four-bit mask records the selected quartet taxa ab|cd in any subtree. -/
abbrev Mask := Fin 16
def combine (a b : Mask) : Mask := ⟨a.val ||| b.val, Nat.or_lt_two_pow (n := 4) a.isLt b.isLt⟩
def complement (a : Mask) : Mask := ⟨15-a.val,by omega⟩

def paired (m : Mask) : Bool := m = 3 || m = 12
def single (m : Mask) : Bool := m = 1 || m = 2 || m = 4 || m = 8

def bonus (a b : Mask) : Nat :=
  let c := complement (combine a b)
  if (paired a && single b && single c) || (single a && paired b && single c)
        || (single a && single b && paired c) then 1 else 0

variable {α : Type*}
def mask (tag : α → Mask) : Tree α → Mask
  | .leaf x => tag x
  | .fork l r => combine (mask tag l) (mask tag r)

/-- A split displays ab|cd if a rooted edge cuts off exactly a,b or exactly c,d.
    Orienting a root edge only duplicates that edge, leaving this test invariant. -/
def separates (tag : α → Mask) : Tree α → Bool
  | .leaf x => paired (tag x)
  | .fork l r => paired (combine (mask tag l) (mask tag r)) || separates tag l || separates tag r

def charge (tag : α → Mask) : Tree α → Nat
  | .leaf _ => 0
  | .fork l r => charge tag l + charge tag r + bonus (mask tag l) (mask tag r)

def Consistent (tag : α → Mask) : Tree α → Prop
  | .leaf x => tag x ∈ ([0,1,2,4,8] : List Mask)
  | .fork l r => Consistent tag l ∧ Consistent tag r ∧ ((mask tag l).val &&& (mask tag r).val) = 0

private def states : List (Mask × Bool × Nat) :=
  [(0,false,0),(1,false,0),(2,false,0),(3,true,1),(4,false,0),(5,false,0),(6,false,0),
   (7,false,0),(7,true,2),(8,false,0),(9,false,0),(10,false,0),(11,false,0),(11,true,2),
   (12,true,1),(13,false,0),(13,true,2),(14,false,0),(14,true,2),(15,false,0),(15,true,2)]

private def merge (u v : Mask × Bool × Nat) : Mask × Bool × Nat :=
  (combine u.1 v.1, paired (combine u.1 v.1) || u.2.1 || v.2.1,
   u.2.2 + v.2.2 + bonus u.1 v.1)

private theorem closed : ∀ u ∈ states, ∀ v ∈ states, u.1.val &&& v.1.val = 0 → merge u v ∈ states := by
  decide +kernel

private theorem reachable (tag : α → Mask) (t : Tree α) (valid : Consistent tag t) :
    (mask tag t,separates tag t,charge tag t) ∈ states := by
  induction t with
  | leaf x =>
    have base : ∀ i ∈ ([0,1,2,4,8] : List Mask), (i,paired i,0) ∈ states := by decide +kernel
    exact base (tag x) valid
  | fork l r il ir => exact closed _ (il valid.1) _ (ir valid.2.1) valid.2.2

theorem charge_eq_twice_display (tag : α → Mask) (t : Tree α) (valid : Consistent tag t)
    (full : mask tag t = 15) : charge tag t = if separates tag t then 2 else 0 := by
  have h := reachable tag t valid
  rw [full] at h
  have endstates : ∀ u ∈ states, u.1 = 15 → u.2.2 = if u.2.1 then 2 else 0 := by decide +kernel
  exact endstates _ h rfl


/-- An arbitrary finite collection of full quartet taggings, with signed or real weights,
    satisfies the same twice-display identity after summation. -/
theorem weighted_charge_eq {J W : Type*} [Semiring W] (votes : Finset J)
    (tags : J → α → Mask) (weights : J → W) (t : Tree α)
    (valid : ∀ j ∈ votes, Consistent (tags j) t)
    (full : ∀ j ∈ votes, mask (tags j) t = 15) :
    (∑ j ∈ votes, (charge (tags j) t : W) * weights j) =
      2 * ∑ j ∈ votes, (if separates (tags j) t then weights j else 0) := by
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [charge_eq_twice_display (tags j) t (valid j hj) (full j hj)]
  split <;> simp

def hasBit (s : Mask) (i : Fin 4) := s.val &&& (2^i.val) ≠ 0

private theorem hasBit_combine (u v : Mask) (i : Fin 4) :
    hasBit (combine u v) i ↔ hasBit u i ∨ hasBit v i := by
  revert u v i; unfold hasBit; decide +kernel

theorem bit_iff_leaf [DecidableEq α] (tag : α → Mask) (t : Tree α) (i : Fin 4) :
    hasBit (mask tag t) i ↔ ∃ x ∈ t.leaves, hasBit (tag x) i := by
  induction t with
  | leaf x => simp [Tree.leaves,mask]
  | fork l r il ir => simp only [mask,Tree.leaves,hasBit_combine,il,ir,mem_union]; aesop

theorem consistent_of_legal [DecidableEq α] (tag : α → Mask) (t : Tree α) (legal : t.Legal)
    (singleton : ∀ x, tag x ∈ ([0,1,2,4,8] : List Mask))
    (owner : ∀ x y i, hasBit (tag x) i → hasBit (tag y) i → x=y) : Consistent tag t := by
  induction t with
  | leaf x => exact singleton x
  | fork l r il ir =>
    refine ⟨il legal.1,ir legal.2.1,?_⟩
    have bit_disjoint (u v : Mask) :
        (∀ i : Fin 4, ¬ (hasBit u i ∧ hasBit v i)) → u.val &&& v.val = 0 := by
      revert u v; unfold hasBit; decide +kernel
    apply bit_disjoint
    rintro i ⟨a,b⟩
    obtain ⟨x,hx,col⟩ := (bit_iff_leaf tag l i).mp a
    obtain ⟨y,hy,col'⟩ := (bit_iff_leaf tag r i).mp b
    exact disjoint_left.mp legal.2.2 hx (owner x y i col col' ▸ hy)

theorem full_of_coverage [DecidableEq α] (tag : α → Mask) (t : Tree α)
    (sampled : ∀ i, ∃ x ∈ t.leaves, hasBit (tag x) i) : mask tag t = 15 := by
  have complete (s : Mask) : (∀ i, hasBit s i) → s = 15 := by
    revert s; unfold hasBit; decide +kernel
  exact complete _ (fun i => (bit_iff_leaf tag t i).mpr (sampled i))

/-- A general branch potential induces a Bellman upper bound on every legal tree. -/
def treeValue {W : Type*} [AddCommMonoid W] [DecidableEq α] (g : Finset α → Finset α → W) : Tree α → W
  | .leaf _ => 0
  | .fork l r => treeValue g l + treeValue g r + g l.leaves r.leaves

theorem bellman_bound {W : Type*} [AddCommMonoid W] [PartialOrder W] [IsOrderedAddMonoid W]
    [DecidableEq α] (g : Finset α → Finset α → W) (D : Finset α → W) (base : ∀ x, 0 ≤ D {x})
    (step : ∀ {A B : Finset α}, A.Nonempty → B.Nonempty → Disjoint A B →
      D A + D B + g A B ≤ D (A ∪ B))
    (t : Tree α) (valid : t.Legal) : treeValue g t ≤ D t.leaves := by
  induction t with
  | leaf x => exact base x
  | fork l r il ir =>
    have h := step l.leaves_nonempty r.leaves_nonempty valid.2.2
    simp only [treeValue,Tree.leaves]
    exact (add_le_add (add_le_add (il valid.1) (ir valid.2.1)) le_rfl).trans h

theorem bellman_attained {W : Type*} [AddCommMonoid W] [DecidableEq α]
    (U : Finset α) (g : Finset α → Finset α → W) (D : Finset α → W) (base : ∀ x ∈ U, D {x} = 0)
    (split : ∀ S ⊆ U, 2 ≤ S.card → ∃ A B : Finset α, A.Nonempty ∧ B.Nonempty ∧
       Disjoint A B ∧ A ∪ B = S ∧ D S = D A + D B + g A B) :
    ∀ S ⊆ U, S.Nonempty → ∃ t : Tree α, t.Legal ∧ t.leaves = S ∧ treeValue g t = D S := by
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    intro sub ne
    by_cases one : S.card = 1
    · obtain ⟨x,rfl⟩ := card_eq_one.mp one
      exact ⟨.leaf x,trivial,rfl,(base x (sub (mem_singleton_self x))).symm⟩
    obtain ⟨A,B,an,bn,dj,rfl,val⟩ := split S sub (by have := ne.card_pos; omega)
    have union_size := card_union_of_disjoint dj
    have sa : A ⊂ A ∪ B := Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_left, fun eq => by have := congrArg card eq; have := bn.card_pos; omega⟩
    have sb : B ⊂ A ∪ B := Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_right, fun eq => by have := congrArg card eq; have := an.card_pos; omega⟩
    obtain ⟨l,vl,el,cl⟩ := ih A sa (sa.subset.trans sub) an
    obtain ⟨r,vr,er,cr⟩ := ih B sb (sb.subset.trans sub) bn
    exact ⟨.fork l r,⟨vl,vr,by simpa [el,er] using dj⟩,by simp [Tree.leaves,el,er],
      by simp [treeValue,cl,cr,el,er,val]⟩

/-- Distinct positions in the ordered quartet 0,1,2,3 are paired in one resolution.
    XOR gives codes 1 for 01|23, 2 for 02|13 and 3 for 03|12. -/
def pairCode (u v : Fin 4) : Nat := u.val ^^^ v.val

def crossEqual (w : Fin 3 → ℤ) (u v : Fin 4) : Prop :=
  ∀ i j : Fin 3, i.val+1 ≠ pairCode u v → j.val+1 ≠ pairCode u v → w i = w j

private theorem pair_appears (s : Finset (Fin 4)) (hs : 3 ≤ s.card) (i : Fin 3) :
    ∃ u ∈ s, ∃ v ∈ s, u ≠ v ∧ pairCode u v = i.val+1 := by
  revert s; decide +revert +kernel

theorem neutral_of_independent_triple (w : Fin 3 → ℤ) (s : Finset (Fin 4)) (hs : 3 ≤ s.card)
    (indep : ∀ u ∈ s, ∀ v ∈ s, u ≠ v → crossEqual w u v) :
    ∀ i j, w i = w j := by
  intro i j
  have other : ∀ i j : Fin 3, ∃ k : Fin 3, i.val ≠ k.val ∧ j.val ≠ k.val := by decide +kernel
  obtain ⟨k,hik,hjk⟩ := other i j
  obtain ⟨u,hu,v,hv,ne,eq⟩ := pair_appears s hs k
  exact indep u hu v hv ne i j (by omega) (by omega)

/-- The local class indicates 01|23, 02|13, 03|12, or no charge. -/
def vertexClass (i j a b : Fin 3) : Fin 4 :=
  if ({i,j,a,b} : Finset (Fin 3)).card ≠ 3 then 3
  else if i=j ∨ a=b then 0 else if i=a ∨ j=b then 1 else 2

def exchange : Fin 4 → Fin 4 := ![0,2,1,3]

private theorem exchange_free (i j a b : Fin 3) :
    vertexClass j i a b = exchange (vertexClass i j a b) := by
  revert i j a b; decide +kernel

theorem symmetric_local_cost (w : Fin 4 → ℤ) (crossed : w 1 = w 2) (i j a b : Fin 3) :
    w (vertexClass j i a b) = w (vertexClass i j a b) := by
  have inv (r : Fin 4) : w (exchange r) = w r := by
    fin_cases r <;> simp [exchange,crossed]
  rw [exchange_free,inv]

/-- Multiplying the symmetric 3-by-3 pair kernel by two avoids rational coefficients. -/
def unary (P : Fin 3 → Fin 3 → ℤ) (i : Fin 3) : ℤ :=
  P i (i+1) + P i (i+2) - P (i+1) (i+2)

def diagonal (P : Fin 3 → Fin 3 → ℤ) (i : Fin 3) : ℤ := 2*P i i - 2*unary P i

theorem pair_separates (P : Fin 3 → Fin 3 → ℤ) (symm : ∀ i j, P i j = P j i)
    (i j : Fin 3) : 2*P i j = unary P i + unary P j + if i=j then diagonal P i else 0 := by
  have h01 := symm 0 1
  have h02 := symm 0 2
  have h12 := symm 1 2
  fin_cases i <;> fin_cases j <;> norm_num [diagonal,unary] <;> linarith


/-- The degree-four overhead of restricting a coefficient table can be absorbed in
    the cost of visiting all binary assignments. -/
def restrictionWork : Nat → Nat
  | 0 => 1
  | n+1 => 2 * restrictionWork n + (n+1)^4

theorem restriction_work_exact (n : Nat) :
    restrictionWork n + (n^4+8*n^3+36*n^2+104*n+150) = 151*2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [restrictionWork,pow_succ (2:Nat) n]
    nlinarith

theorem total_assignments [DecidableEq α] (U : Finset α) :
    ∑ S ∈ U.powerset, 2^S.card = 3^U.card := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert a U out ih =>
    rw [sum_powerset_insert out,card_insert_of_notMem out,pow_succ]
    have term (S) (mem : S ∈ U.powerset) : (2:Nat)^(insert a S).card = 2^S.card*2 := by
      rw [card_insert_of_notMem (fun ha => out (mem_powerset.mp mem ha)),pow_succ]
    rw [sum_congr rfl term,←sum_mul,ih]
    omega

theorem rank_filter_complement [DecidableEq α] {S A B : Finset α} (a : A ⊆ S) (b : B ⊆ S) :
    (A ∪ B = S ∧ A.card+B.card=S.card) ↔ B=S\A := by
  constructor
  · rintro ⟨eq,size⟩
    have both := card_union_add_card_inter A B
    rw [eq,←size] at both
    have inter : A ∩ B = ∅ := card_eq_zero.mp (by omega)
    ext x
    constructor
    · intro hb
      exact mem_sdiff.mpr ⟨b hb,fun ha => by have := mem_inter.mpr ⟨ha,hb⟩; simp [inter] at this⟩
    · intro hx
      have hs : x ∈ A ∪ B := eq ▸ (mem_sdiff.mp hx).1
      exact (mem_union.mp hs).resolve_left (mem_sdiff.mp hx).2
  · rintro rfl
    exact ⟨union_sdiff_of_subset a,by rw [card_sdiff_of_subset a]; have := card_le_card a; omega⟩

end QuartetAlgorithms
