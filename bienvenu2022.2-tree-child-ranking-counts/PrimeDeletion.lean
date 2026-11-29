module
public import Mathlib.Tactic
public import Mathlib.Algebra.CharP.Lemmas
public import OrderWords

@[expose] public noncomputable section
namespace NetworkRankings
open Finset
attribute [local instance] Classical.propDecidable

variable {V : Type*} [DecidableEq V]
abbrev State (V : Type*) := V → ℕ
abbrev Op (V : Type*) (p : ℕ) := Module.End (ZMod p) (State V → ZMod p)

def dec (r : State V) (i : V) := Function.update r i (r i-1)
def full (S : Finset V) (p : ℕ) : State V := fun i => if i∈S then p else 0
def allowed (port : V→V→ℕ) (S : Finset V) (i : V) (t : ℕ) :=
  0<t ∧ ∀ j∈S, port i j ≠ t

def step (p : ℕ) (port : V→V→ℕ) (S : Finset V) (i : V) : Op V p where
  toFun f r := if allowed port S i (r i) then f (dec r i) else 0
  map_add' f g := by funext r; split <;> simp_all
  map_smul' c f := by funext r; split <;> simp_all

theorem step_apply (p : ℕ) (port : V→V→ℕ) (S : Finset V) (i : V) (f : State V→ZMod p) (r : State V) :
    (step p port S i f) r = if allowed port S i (r i) then f (dec r i) else 0 := rfl

theorem dec_comm (r : State V) (i j : V) (h : i≠j) : dec (dec r i) j = dec (dec r j) i := by
  simp [dec,Function.update_of_ne h,Function.update_of_ne h.symm,Function.update_comm h]

theorem step_commute (p : ℕ) (port : V→V→ℕ) (S : Finset V) (i j : V) :
    Commute (step p port S i) (step p port S j) := by
  by_cases eq : i=j
  · rw [eq]
  · apply LinearMap.ext
    intro f; funext r
    rw [mul_apply_eq_comp,mul_apply_eq_comp]
    simp only [step_apply]
    have ij : dec r i j=r j := Function.update_of_ne (Ne.symm eq) _ _
    have ji : dec r j i=r i := Function.update_of_ne eq _ _
    rw [ij,ji,dec_comm r _ _ eq]
    split_ifs <;> rfl

omit [DecidableEq V] in
private theorem op_nat_zero (p : ℕ) : (p : Op V p)=0 := by
  apply LinearMap.ext
  intro f; funext r
  simp [Pi.smul_apply,nsmul_eq_mul]

theorem commuting_sum_pow (p : ℕ) (hp : p.Prime) (S : Finset V) (D : V→Op V p)
    (comm : ∀ i j, Commute (D i) (D j)) : (∑ i∈S,D i)^p=∑ i∈S,(D i)^p := by
  induction S using Finset.induction_on with
  | empty => simp [hp.ne_zero]
  | insert a S ha ih =>
    rw [sum_insert ha,sum_insert ha]
    have c := Commute.sum_right S D (D a) (fun j _=>comm a j)
    rw [c.add_pow_prime_eq' hp,op_nat_zero,zero_mul,add_zero,ih]

/-- The action of k successive deletions from a single coordinate. -/
theorem pure_powers (p : ℕ) (port : V→V→ℕ) (S : Finset V) (i : V) (r : State V)
    (f : State V→ZMod p) (k : ℕ) :
    (((step p port S i)^k) f) (Function.update r i k) =
    if ∀ t, 0<t → t≤k → allowed port S i t then f (Function.update r i 0) else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_apply_eq_comp,step_apply,Function.update_self]
    have eq : dec (Function.update r i (k+1)) i = Function.update r i k := by simp [dec]
    rw [eq,ih]
    by_cases first : allowed port S i (k+1) <;>
      by_cases other : ∀ t, 0<t → t≤k → allowed port S i t <;>
      split_ifs <;> first | rfl | (exfalso; grind [Nat.le_iff_lt_or_eq])

def live (port : V→V→ℕ) (i j : V) := 0<port i j

theorem one_block (p : ℕ) (port : V→V→ℕ) (small : ∀ i j,port i j≤p)
    (S : Finset V) (i : V) (hi : i∈S) (f : State V→ZMod p) :
    (((step p port S i)^p) f) (full S p) =
      if terminal (live port) S i then f (full (S.erase i) p) else 0 := by
  have eq : Function.update (full S p) i p=full S p := by
    funext j; by_cases h : j=i <;> simp [h,full,hi]
  have remove : Function.update (full S p) i 0=full (S.erase i) p := by
    funext j; by_cases h : j=i <;> simp [h,full]
  conv_lhs => rw [←eq,pure_powers,remove]
  have hh : (∀ t, 0<t → t≤p → allowed port S i t) ↔ terminal (live port) S i := by
    unfold allowed terminal live; grind
  rw [hh]

/-- An exact rank-counting recurrence on prefixes of the p-element chains. -/
def ChainEquation (p : ℕ) (port : V→V→ℕ) (F : State V→ZMod p) : Prop :=
  ∀ (S : Finset V), S.Nonempty → ∀ r : State V, (∀i, i∈S ↔ 0<r i) → (∀i,r i≤p) →
    F r = ∑ i∈S, if allowed port S i (r i) then F (dec r i) else 0

/-- For k further deletions, every chain initially of length at least k is
still present up to the final deletion. All interchain blocking is fixed. -/
theorem frozen_steps (p : ℕ) (port : V→V→ℕ) (F : State V→ZMod p)
    (law : ChainEquation p port F) (S : Finset V) (nonempty : S.Nonempty)
    (k : ℕ) (r : State V) (low : ∀i∈S,k≤r i) (zero : ∀i∉S,r i=0) (bound : ∀i,r i≤p) :
    F r=(((∑ i∈S,step p port S i)^k) F) r := by
  induction k generalizing r with
  | zero => simp
  | succ k ih =>
    have support (i : V) : i∈S ↔ 0<r i := by by_cases h : i∈S <;> grind
    rw [law S nonempty r support bound,pow_succ',mul_apply_eq_comp,LinearMap.sum_apply,Finset.sum_apply]
    apply sum_congr rfl
    intro i hi
    rw [step_apply]
    split_ifs with h
    · apply ih
      · intro j hj
        by_cases e : j=i <;> simp [dec,e] <;> grind
      · intro j hj
        have different : j≠i := by grind
        simp [dec,different,zero j hj]
      · intro j
        by_cases e : j=i <;> simp [dec,e] <;> grind
    · rfl

/-- The p-step recurrence collapses exactly to the last-element recurrence
on the original poset, over residue classes modulo the prime p. -/
theorem block_cancellation (p : ℕ) (hp : p.Prime) (port : V→V→ℕ) (small : ∀ i j,port i j≤p)
    (F : State V→ZMod p) (law : ChainEquation p port F) (S : Finset V) (nonempty : S.Nonempty) :
    F (full S p)= ∑ i∈S, if terminal (live port) S i then F (full (S.erase i) p) else 0 := by
  have fr := frozen_steps p port F law S nonempty p (full S p)
    (by intro i hi; simp [full,hi]) (by intro i hi; simp [full,hi]) (by intro i; by_cases h:i∈S <;> simp [full,h])
  rw [commuting_sum_pow p hp S _ (step_commute p port S),LinearMap.sum_apply,Finset.sum_apply] at fr
  exact fr.trans (sum_congr rfl (fun i hi => one_block p port small S i hi F))

end NetworkRankings
