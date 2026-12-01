module

public import TripletShelling

@[expose] public noncomputable section

namespace TripletShelling

open Finset
attribute [local instance] Classical.propDecidable

variable {P L : Type*} [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L]

def through (blocks : L → Finset P) (x : P) : Finset L := univ.filter fun e => x ∈ blocks e
def deg (blocks : L → Finset P) (x : P) := (through blocks x).card
def neigh (blocks : L → Finset P) (x : P) := (through blocks x).biUnion fun e => (blocks e).erase x

omit [Fintype P] [DecidableEq L] in
theorem mem_neigh {blocks : L → Finset P} {x y : P} :
    y ∈ neigh blocks x ↔ y≠x ∧ ∃ e, x∈blocks e ∧ y∈blocks e := by
  simp [neigh,through]
  grind

omit [Fintype P] [DecidableEq L] in
theorem near_symm {blocks : L → Finset P} {x y : P} :
    y ∈ neigh blocks x ↔ x ∈ neigh blocks y := by
  simp only [mem_neigh]; grind

/-- The incidence structure of an edge-disjoint triangle system whose shadow
has at most one common neighbor on every edge. -/
structure Geometry (P L : Type*) [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L] where
  blocks : L → Finset P
  triple : ∀ e, (blocks e).card=3
  linear : ∀ e f a b, a≠b → a∈blocks e → b∈blocks e → a∈blocks f → b∈blocks f → e=f
  outside : ∀ e x, x∉blocks e → ((blocks e) ∩ neigh blocks x).card ≤ 1

omit [Fintype P] in
theorem incidence_sum (blocks : L → Finset P) (S : Finset P) (weight : P → ℕ) :
    (∑ e, ∑ x ∈ S ∩ blocks e, weight x) = ∑ x ∈ S, deg blocks x * weight x := by
  simp_rw [← Finset.filter_mem_eq_inter,Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp [deg,through,Finset.sum_ite,Finset.filter_not,Finset.sum_const]

theorem Geometry.partition (G : Geometry P L) (x : P) :
    (↑(through G.blocks x) : Set L).PairwiseDisjoint (fun e => (G.blocks e).erase x) := by
  intro e he f hf ne
  simp only [Finset.mem_coe,through,Finset.mem_filter,Finset.mem_univ,true_and] at he hf
  apply Finset.disjoint_left.mpr
  intro y ey fy
  have ey' := Finset.mem_erase.mp ey
  have fy' := Finset.mem_erase.mp fy
  exact ne (G.linear e f y x ey'.1 ey'.2 he fy'.2 hf)

theorem Geometry.neighbors_card (G : Geometry P L) (x : P) :
    (neigh G.blocks x).card = 2*deg G.blocks x := by
  rw [neigh,Finset.card_biUnion (G.partition x)]
  calc
    _ = ∑ _e ∈ through G.blocks x, 2 := by
      apply Finset.sum_congr rfl
      intro e he
      have hx : x ∈ G.blocks e := (Finset.mem_filter.mp he).2
      rw [Finset.card_erase_of_mem hx,G.triple]
    _ = _ := by simp [deg,Nat.mul_comm]

theorem Geometry.meet_own (G : Geometry P L) (e : L) (x : P) (mem : x∈G.blocks e) :
    (G.blocks e ∩ neigh G.blocks x).card = 2 := by
  have eq : G.blocks e ∩ neigh G.blocks x = (G.blocks e).erase x := by
    ext y
    simp only [mem_inter,mem_erase,mem_neigh]
    grind
  rw [eq,card_erase_of_mem mem,G.triple]

private theorem unit_bound {A : Type*} [Fintype A] (s : Finset A) :
    (∑ x : A, if x∈s then 2 else 1) = Fintype.card A+s.card := by
  calc
    _ = ∑ x : A, (1+(if x∈s then 1 else 0)) := by
      apply sum_congr rfl; intro x _; split_ifs <;> decide
    _ = _ := by simp [Finset.sum_add_distrib]

theorem Geometry.local_point (G : Geometry P L) (x : P) :
    (∑ u ∈ neigh G.blocks x, deg G.blocks u) ≤ Fintype.card L + deg G.blocks x := by
  have id := incidence_sum G.blocks (neigh G.blocks x) (fun _ => 1)
  simp only [sum_const,smul_eq_mul,mul_one] at id
  rw [←id]
  change _ ≤ Fintype.card L + (through G.blocks x).card
  rw [←unit_bound (through G.blocks x)]
  apply sum_le_sum
  intro e _
  rw [inter_comm]
  by_cases he : x∈G.blocks e
  · simp [through,he,G.meet_own _ _ he]
  · simpa [through,he] using G.outside e x he

theorem Geometry.local_line (G : Geometry P L) (e : L) :
    2 * (∑ x ∈ G.blocks e, deg G.blocks x) ≤ Fintype.card P+3 := by
  have id := incidence_sum (neigh G.blocks) (G.blocks e) (fun _ => 1)
  simp only [sum_const,smul_eq_mul,mul_one] at id
  have dk (u : P) : deg (neigh G.blocks) u = (neigh G.blocks u).card := by
    unfold deg through
    apply congrArg Finset.card
    ext w
    simp only [mem_filter,mem_univ,true_and]; exact near_symm
  simp_rw [dk,G.neighbors_card,←Finset.mul_sum] at id
  rw [←id, ←G.triple e,← unit_bound (G.blocks e)]
  apply sum_le_sum
  intro x _
  by_cases hx : x∈G.blocks e
  · simp [hx,G.meet_own e x hx]
  · simpa [hx] using G.outside e x hx

theorem Geometry.mass (G : Geometry P L) : (∑ x : P, deg G.blocks x)=3*Fintype.card L := by
  have eq := incidence_sum G.blocks univ (fun _=>1)
  simpa [G.triple,Nat.mul_comm] using eq.symm

theorem Geometry.square_bound (G : Geometry P L) :
    2 * (∑ x : P, (deg G.blocks x)^2) ≤ Fintype.card L * (Fintype.card P+3) := by
  have line := Finset.sum_le_sum (s := (univ : Finset L)) (fun e _ => G.local_line e)
  have incid := incidence_sum G.blocks univ (deg G.blocks)
  simp only [univ_inter,←pow_two] at incid
  simpa [←Finset.mul_sum,incid] using line

private theorem tangent2 (d : ℕ) : 3*d ≤ d^2 + 2 := by
  rcases Nat.lt_or_ge d 2 with h|h
  · interval_cases d <;> decide
  · nlinarith [Nat.mul_self_le_mul_self (show 1≤d-1 by omega),Nat.sub_add_cancel (show 1≤d by omega)]

private theorem tangent3 (d : ℕ) : 5*d ≤ d^2 + 6 := by
  rcases Nat.lt_or_ge d 3 with h|h
  · interval_cases d <;> decide
  · have := Nat.mul_self_le_mul_self (show 1≤d-2 by omega)
    have neg : 0≤(d-3)*(d-2) := Nat.zero_le _
    have a := Nat.sub_add_cancel h
    have b := Nat.sub_add_cancel (show 2≤d by omega)
    nlinarith

private theorem tangent_gap (d : ℕ) (h : d ≠ 2 ∧ d ≠ 3) : 5*d+2 ≤ d^2+6 := by
  rcases Nat.lt_or_ge d 4 with sm|sm
  · interval_cases d <;> omega
  · have a := Nat.sub_add_cancel sm
    have b := Nat.sub_add_cancel (show 1≤d by omega)
    nlinarith [Nat.zero_le ((d-4)*(d-1))]

private theorem small_arithmetic (n m sq : ℕ) (lo : 4≤n) (nm : m+2=n)
    (ub : 2*sq≤m*(n+3)) (a : 9*m≤sq+2*n) (b : 15*m≤sq+6*n) : 13≤n := by
  by_contra! h
  interval_cases n <;> norm_num at * <;> omega

theorem Geometry.at_least_thirteen (G : Geometry P L) (lo : 4≤Fintype.card P)
    (nm : Fintype.card L+2=Fintype.card P) : 13≤Fintype.card P := by
  have a := Finset.sum_le_sum (s := (univ : Finset P)) (fun x _ => tangent2 (deg G.blocks x))
  have b := Finset.sum_le_sum (s := (univ : Finset P)) (fun x _ => tangent3 (deg G.blocks x))
  simp only [←Finset.mul_sum,Finset.sum_add_distrib,G.mass,sum_const,card_univ,smul_eq_mul] at a b
  apply small_arithmetic _ _ _ lo nm G.square_bound <;> omega

theorem Geometry.degrees13 (G : Geometry P L) (n : Fintype.card P=13) (m : Fintype.card L=11)
    (u : P) : deg G.blocks u = 2 ∨ deg G.blocks u = 3 := by
  by_contra! bad
  have point (x : P) : 5*deg G.blocks x + (if x=u then 2 else 0) ≤ (deg G.blocks x)^2+6 := by
    by_cases eq : x=u
    · simpa [eq] using tangent_gap (deg G.blocks u) bad
    · simpa [eq] using tangent3 (deg G.blocks x)
  have total := Finset.sum_le_sum (s := (univ : Finset P)) (fun x _ => point x)
  simp [Finset.sum_add_distrib,←Finset.mul_sum,G.mass,n,m] at total
  have other := G.square_bound
  rw [n,m] at other
  omega

def high (G : Geometry P L) := univ.filter fun u => deg G.blocks u=3

theorem Geometry.degree_region (G : Geometry P L) (n : Fintype.card P=13) (m : Fintype.card L=11)
    (S : Finset P) : (∑ x ∈ S,deg G.blocks x) = 2*S.card + (S ∩ high G).card := by
  have val (x : P) : deg G.blocks x = 2 + (if x∈high G then 1 else 0) := by
    rcases G.degrees13 n m x with h|h <;> simp [high,h]
  simp_rw [val,Finset.sum_add_distrib]
  simp [Nat.mul_comm]

theorem Geometry.high_near (G : Geometry P L) (n : Fintype.card P=13) (m : Fintype.card L=11)
    (x : P) (hx : x∈high G) : (neigh G.blocks x ∩ high G).card ≤ 2 := by
  have upper := G.local_point x
  have dx : deg G.blocks x=3 := (Finset.mem_filter.mp hx).2
  rw [G.degree_region n m,G.neighbors_card,dx,m] at upper
  omega

theorem Geometry.high_incidence (G : Geometry P L) (S : Finset P) (x : P) (hx : x∈S) :
    (neigh G.blocks x ∩ S).card = ∑ e ∈ through G.blocks x, ((G.blocks e ∩ S).card - 1) := by
  have eq : neigh G.blocks x ∩ S =
      (through G.blocks x).biUnion (fun e => (G.blocks e ∩ S).erase x) := by
    ext y
    simp only [neigh,Finset.mem_inter,Finset.mem_biUnion,Finset.mem_erase]
    grind
  have dis : (↑(through G.blocks x) : Set L).PairwiseDisjoint (fun e => (G.blocks e ∩ S).erase x) := by
    intro e he f hf diff
    apply Finset.disjoint_left.mpr
    intro y hy hz
    apply Finset.disjoint_left.mp (G.partition _ he hf diff)
    · exact Finset.mem_erase.mpr ⟨(mem_erase.mp hy).1,(mem_inter.mp (mem_erase.mp hy).2).1⟩
    · exact Finset.mem_erase.mpr ⟨(mem_erase.mp hz).1,(mem_inter.mp (mem_erase.mp hz).2).1⟩
  rw [eq,Finset.card_biUnion dis]
  apply sum_congr rfl
  intro e he
  exact card_erase_of_mem (mem_inter.mpr ⟨(mem_filter.mp he).2,hx⟩)

theorem Geometry.high_pairs (G : Geometry P L) (S : Finset P) :
    (∑ x ∈ S, (neigh G.blocks x ∩ S).card) =
    ∑ e : L, (G.blocks e ∩ S).card * ((G.blocks e ∩ S).card-1) := by
  calc
    _ = ∑ x ∈ S, ∑ e ∈ through G.blocks x,((G.blocks e ∩ S).card-1) :=
      Finset.sum_congr rfl (fun x hx => G.high_incidence S x hx)
    _ = _ := by
      simp_rw [through,Finset.sum_filter]
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro e _
      rw [← Finset.sum_filter]
      simp [Finset.filter_mem_eq_inter,inter_comm]

/-- No triangle geometry with n-2 lines and the one-common-neighbor condition
exists at 4 through 13 taxa. -/
theorem Geometry.at_least_fourteen (G : Geometry P L) (lo : 4≤Fintype.card P)
    (nm : Fintype.card L+2=Fintype.card P) : 14≤Fintype.card P := by
  have lb := G.at_least_thirteen lo nm
  by_contra! small
  have n : Fintype.card P=13 := by omega
  have m : Fintype.card L=11 := by omega
  let H := high G
  have dh : ∀ x∈H, deg G.blocks x=3 := fun _ hx => (Finset.mem_filter.mp hx).2
  have cardH : H.card=7 := by
    have z := G.degree_region n m univ
    rw [G.mass,m,Finset.card_univ,n,univ_inter] at z
    change (high G).card=7; omega
  have total := G.high_pairs H
  have ub := Finset.sum_le_sum (s := H) (fun x hx => G.high_near n m x hx)
  change (∑ x ∈ H, (neigh G.blocks x ∩ H).card) ≤ _ at ub
  simp only [sum_const,smul_eq_mul,cardH] at ub
  have ht := incidence_sum G.blocks H (fun _=>1)
  simp only [sum_const,smul_eq_mul,mul_one] at ht
  have hconst : (∑ x∈H,deg G.blocks x)=21 := by
    rw [sum_congr rfl dh]; simp [cardH]
  rw [hconst] at ht
  have each (q : ℕ) : 2*q ≤ q*(q-1)+2 := by
    cases q with
    | zero => decide
    | succ q => simp only [Nat.succ_sub_one]; nlinarith [tangent2 q]
  have low := Finset.sum_le_sum (s := (univ : Finset L)) (fun e _ => each ((G.blocks e ∩ H).card))
  simp only [← Finset.mul_sum,Finset.sum_add_distrib,sum_const,smul_eq_mul,card_univ,m] at low
  have hc : (∑ e:L, (G.blocks e ∩ H).card)=21 := by simpa only [inter_comm H] using ht
  rw [hc,←total] at low
  omega

end TripletShelling
