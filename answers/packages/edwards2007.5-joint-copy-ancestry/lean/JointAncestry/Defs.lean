module

public import Mathlib

@[expose] public section
noncomputable section
open scoped Classical
namespace JointAncestry

structure Law (X : Type*) [Fintype X] where
  prob : X → ℝ
  positive : ∀ x, 0 ≤ prob x
  total : ∑ x, prob x = 1

def avg {X : Type*} [Fintype X] (p : Law X) (f : X → ℝ) : ℝ :=
  ∑ x, p.prob x * f x

def atom {X : Type*} [Fintype X] (x : X) : Law X where
  prob y := if x = y then 1 else 0
  positive y := by split <;> norm_num
  total := by simp

def bind {X Y : Type*} [Fintype X] [Fintype Y]
    (p : Law X) (K : X → Law Y) : Law Y where
  prob y := avg p fun x => (K x).prob y
  positive _ := Finset.sum_nonneg fun x _ => mul_nonneg (p.positive x) ((K x).positive _)
  total := by
    unfold avg
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, Law.total, mul_one]

def push {X Y : Type*} [Fintype X] [Fintype Y] (p : Law X) (f : X → Y) : Law Y :=
  bind p fun x => atom (f x)

abbrev Genome (S : Type*) := S → Option Bool
abbrev Routing (S : Type*) := S → Option S

def spin : Option Bool → ℝ
  | none => 0
  | some true => 1
  | some false => -1

def signBit (b : Bool) : ℝ := if b then -1 else 1

/-- Reusing a parental slot copies it. A missing parent gives absence. -/
def transmit {S : Type*} (g : Genome S) (r : Routing S) (b : S → Bool) : Genome S :=
  fun i => ((r i).bind g).map (fun z => Bool.xor z (b i))

def offspring {S : Type*} [Fintype S] (p : Law (Genome S)) (r : Law (Routing S))
    (m : Law (S → Bool)) : Law (Genome S) :=
  bind p fun g => bind r fun u => push m (transmit g u)

def census {S : Type*} [Fintype S] (p : Law (Genome S)) (m : Law (S → Bool)) :
    List (Law (Routing S)) → Law (Genome S)
  | [] => p
  | r :: t => offspring (census p m t) r m

def pair {S : Type*} [Fintype S] (p : Law (Genome S)) (i j : S) : ℝ :=
  avg p (fun g => spin (g i) * spin (g j))

def extendPair {S : Type*} (M : S → S → ℝ) : Option S → Option S → ℝ
  | some x, some y => M x y
  | _, _ => 0

def attenuation {S : Type*} (q : ℝ) (i j : S) : ℝ := if i = j then 1 else q

def mutation {S : Type*} [Fintype S] (m : Law (S → Bool)) (q : ℝ) : Prop :=
  ∀ i j, avg m (fun b => signBit (b i) * signBit (b j)) = attenuation q i j

def update {S : Type*} [Fintype S] (q : ℝ) (r : Law (Routing S))
    (M : S → S → ℝ) (i j : S) : ℝ :=
  attenuation q i j * avg r (fun u => extendPair M (u i) (u j))

def moments {S : Type*} [Fintype S] (q : ℝ) (M : S → S → ℝ) :
    List (Law (Routing S)) → S → S → ℝ
  | [] => M
  | r :: t => update q r (moments q M t)

def bounded {S : Type*} (M : S → S → ℝ) : Prop := ∀ x y, 0 ≤ M x y ∧ M x y ≤ 1


end JointAncestry
end
