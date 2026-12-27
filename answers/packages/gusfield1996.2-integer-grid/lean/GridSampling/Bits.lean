module
public import GridSampling.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! The fixed endpoints and adjacent selected levels determine the strip counts. -/
@[expose] public noncomputable section
namespace GridSampling
open scoped BigOperators
abbrev Vec (n : ℕ) := Fin n → Bool
abbrev prepend {n : ℕ} (a : Bool) (z : Vec n) : Vec (n+1) := Fin.cons a z
def ind (a : Bool) : ℕ := if a then 1 else 0
def k {n : ℕ} (z : Vec n) : ℕ := ∑ i, ind (z i)
def node {n : ℕ} (a : Bool) (z : Vec n) : ℕ → Bool
  | 0 => a
  | i+1 => if h : i < n then z ⟨i,h⟩ else true
def adj {n : ℕ} (a : Bool) (z : Vec n) : ℕ :=
  ∑ i ∈ Finset.range (n+1), ind (node a z i && node a z (i+1))
def pick {n : ℕ} (a : Bool) (z : Vec n) (t : ℕ) :=
  ((List.range (n+2)).filter (node a z)).map (·+t)
def unitCount (s : List ℕ) :=
  ((s.zip s.tail).filter (fun ab => decide (ab.1+1=ab.2))).length

variable {n : ℕ}
@[simp] theorem k_nil (z : Vec 0) : k z = 0 := by simp [k]
@[simp] theorem k_cons (b : Bool) (z : Vec n) :
    k (prepend b z) = ind b + k z := by simp [k,Fin.sum_univ_succ,prepend]

theorem node_succ (a b : Bool) (z : Vec n) (i : ℕ) :
    node a (prepend b z) (i+1) = node b z i := by
  cases i with
  | zero => simp [node,prepend]
  | succ i =>
    by_cases h : i < n
    · rw [node,node,dite_eq_left (by omega),dite_eq_left h]
      exact Fin.cons_succ (α:=fun _ => Bool) b z ⟨i,h⟩
    simp [node,h]

@[simp] theorem adj_nil (a : Bool) (z : Vec 0) : adj a z = ind a := by simp [adj,node]
@[simp] theorem adj_cons (a b : Bool) (z : Vec n) :
    adj a (prepend b z) = ind (a && b) + adj b z := by
  rw [adj,Finset.sum_range_succ',add_comm]
  simp only [node_succ,show node a (prepend b z) 0 = a from rfl,show node b z 0 = b from rfl]
  rfl

theorem bit_node (z : Vec n) (i : ℕ) (hi : i ≤ n+1) :
    bit (M:=n+1) z i = node true z i := by
  cases i with
  | zero => simp [bit,node]
  | succ i =>
    by_cases h : i < n
    · simp [bit,node,h,ne_of_lt h]
    have : i=n := by omega
    subst i
    simp [bit,node]

theorem ones_k (z : Vec n) : ones (M:=n+1) z = k z := by
  simp only [ones,Finset.card_filter,k,ind]
  rfl

theorem misses_adj (z : Vec n) : misses (M:=n+1) z = adj true z := by
  rw [misses,Finset.card_filter,adj]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Finset.mem_range] at hi
  simp only [ind,Bool.and_eq_true,bit_node z i (by omega),bit_node z (i+1) (by omega)]

theorem pick_cons (a b : Bool) (z : Vec n) (t : ℕ) :
    pick a (prepend b z) t = if a then t :: pick b z (t+1) else pick b z (t+1) := by
  unfold pick
  rw [List.range_succ_eq_map,List.filter_cons,List.filter_map]
  have f : node a (prepend b z) ∘ Nat.succ = node b z := funext (node_succ a b z)
  have e : (fun i : ℕ => i+t) ∘ Nat.succ = (fun i => i+(t+1)) := by
    funext; simp; omega
  rw [show node a (prepend b z) 0 = a from rfl]
  cases a <;> simp only [f,List.map_map,e,
    ite_true,Bool.false_eq_true,ite_false,List.map_cons,zero_add]

theorem pick_ge (a : Bool) (z : Vec n) (t d : ℕ) (h : d ∈ pick a z t) : t ≤ d := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  omega

theorem unit_cons (t : ℕ) (l : List ℕ) :
    unitCount (t::l) = unitCount l + if l.head? = some (t+1) then 1 else 0 := by
  cases l with
  | nil => simp [unitCount]
  | cons a l =>
    by_cases h : a=t+1
    · simp [unitCount,h]
    simp [unitCount,h,Ne.symm h]

theorem head_pick (a : Bool) (z : Vec n) (t : ℕ) :
    (pick a z t).head? = some t ↔ a = true := by
  cases n with
  | zero => cases a <;> simp [pick,List.range_succ,node]
  | succ n =>
    let b := z 0
    let r : Vec n := Fin.tail z
    have e : z = prepend b r := by funext i; cases i using Fin.cases <;> simp [b,r,prepend,Fin.tail]
    rw [e,pick_cons]
    cases a
    · simp
      intro h
      have := pick_ge b r (t+1) t (List.mem_of_mem_head? (by simp [h]))
      omega
    simp

theorem pick_counts (a : Bool) (z : Vec n) (t : ℕ) :
    (pick a z t).length = ind a + k z + 1 ∧ unitCount (pick a z t) = adj a z := by
  induction n generalizing a t with
  | zero => cases a <;> simp [pick,List.range_succ,node,List.filter_cons,ind,unitCount,add_comm]
  | succ n ih =>
    let b := z 0
    let r : Vec n := Fin.tail z
    have e : z = prepend b r := by funext i; cases i using Fin.cases <;> simp [b,r,prepend,Fin.tail]
    obtain ⟨hl,hu⟩ := ih b r (t+1)
    rw [e,pick_cons,k_cons,adj_cons]
    cases a <;> simp [hl,unit_cons,head_pick,hu,ind,add_comm]

theorem counts_from_gaps (M : ℕ) (hM : 2 ≤ M) (z : Bits M) :
    let selected := ((List.range (M+1)).filter (fun i => bit z i)).map (·+3)
    let gaps := selected.zip selected.tail
    gaps.length = strips z ∧
      (gaps.filter (fun ab => decide (ab.1+1=ab.2))).length = misses z := by
  cases M with
  | zero => omega
  | succ n =>
    have e : ((List.range (n+2)).filter (bit (M:=n+1) z)).map (·+3) = pick true (n:=n) z 3 := by
      unfold pick
      congr 1
      apply List.filter_congr
      intro i hi
      simp at hi
      rw [bit_node z i (by omega)]
    dsimp only
    rw [e,misses_adj, strips,ones_k]
    obtain ⟨h,h'⟩ := pick_counts (n:=n) true z 3
    refine ⟨?_,h'⟩
    simp [h,ind]
end GridSampling
