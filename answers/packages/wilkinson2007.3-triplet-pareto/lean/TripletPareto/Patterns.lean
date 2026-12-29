module

public import TripletPareto.TableCheck
public import TripletPareto.PackData

set_option autoImplicit false

@[expose] public section

namespace TripletPareto
noncomputable section
open scoped Classical

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem first_bit (q : Triple) (qs : List Triple) (f : Triple → Bool) :
    (resolution (q :: qs) f).testBit 0 = f q := by
  rw [resolution,Nat.testBit_zero,Nat.add_mul_mod_self_left]
  cases f q <;> decide

theorem skip_bit (q : Triple) (qs : List Triple) (f : Triple → Bool) (i : Nat) :
    (resolution (q :: qs) f).testBit i.succ = (resolution qs f).testBit i := by
  rw [resolution,Nat.testBit_succ,Nat.add_mul_div_left _ _ (by decide)]
  split <;> simp

theorem empty_code (qs : List Triple) (f : Triple → Bool) (h : ∀ q, f q = false) :
    resolution qs f = 0 := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp [resolution,h,ih]

theorem code_union (qs : List Triple) (f g : Triple → Bool) :
    resolution qs (fun q => f q || g q) = resolution qs f ||| resolution qs g := by
  induction qs with
  | nil => simp [resolution]
  | cons q qs ih =>
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero => rw [Nat.testBit_or,first_bit,first_bit,first_bit]
    | succ j => rw [Nat.testBit_or,skip_bit,skip_bit,skip_bit,ih,Nat.testBit_or]

theorem code_tree (l r : Tree) :
    patternOf (.fork l r) = patternOf l ||| patternOf r ||| splitBits (leaves l) (leaves r) := by
  unfold patternOf splitBits
  rw [← code_union,← code_union]
  apply congrArg (resolution _)
  funext q
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true,decide_eq_true_eq]
  unfold Displays
  rw [hits]
  by_cases h : Cross q (leaves l) (leaves r) <;> simp [h]
  omega

theorem empty_pattern : patternOf .empty = 0 := by
  apply empty_code
  intro q
  simp [Displays,hits]

theorem leaf_pattern (x : Taxon) : patternOf (.leaf x) = 0 := by
  apply empty_code
  intro q
  simp [Displays,hits]

theorem first_request (t : Tree) :
    (patternOf t).testBit 0 = true ↔ Displays t (0,1,2) := by
  have e : validTriples = (0,1,2) :: validTriples.tail := by decide +kernel
  unfold patternOf
  rw [e,first_bit,decide_eq_true_eq]

theorem atomic_empty : atomic 0 := by decide +kernel

theorem atomic_single : ∀ x, atomic (singleton x) := by decide +kernel

theorem empty_split : ∀ M, splitBits 0 M = 0 ∧ splitBits M 0 = 0 := by decide +kernel

theorem swap_split (A B : Mask) : splitBits A B = splitBits B A := by
  apply congrArg (resolution _)
  funext q
  apply decide_eq_decide.mpr
  exact or_comm

theorem neutral : ∀ M, union 0 M = M ∧ union M 0 = M := by decide +kernel

theorem cut_pair : ∀ A B, A ≠ 0 → B ≠ 0 → disjoint A B = true →
    ¬ atomic (union A B) ∧
    ((A ∈ cuts (union A B) ∧ chooseOther (union A B) A = B) ∨
     (B ∈ cuts (union A B) ∧ chooseOther (union A B) B = A)) := by
  decide +kernel

theorem cut_reduces : ∀ M, ∀ A ∈ cuts M,
    A.val < M.val ∧ (chooseOther M A).val < M.val ∧
    disjoint A (chooseOther M A) = true ∧ union A (chooseOther M A) = M := by
  decide +kernel

theorem combine_pattern {A B : Mask} {x y : Nat}
    (a : x ∈ patterns A) (b : y ∈ patterns B) (d : disjoint A B = true) :
    x ||| y ||| splitBits A B ∈ patterns (union A B) := by
  by_cases u : A = 0
  · subst A
    rw [checked_patterns,stepPatterns,ite_eq_left atomic_empty] at a
    simp only [List.mem_singleton] at a
    simpa only [a,(neutral _).1,(empty_split _).1,Nat.zero_or,Nat.or_zero] using b
  by_cases v : B = 0
  · subst B
    rw [checked_patterns,stepPatterns,ite_eq_left atomic_empty] at b
    simp only [List.mem_singleton] at b
    simpa only [b,(neutral _).2,(empty_split _).2,Nat.or_zero] using a
  obtain ⟨s,c⟩ := cut_pair A B u v d
  rw [checked_patterns,stepPatterns,ite_eq_right s]
  rcases c with ⟨m,e⟩|⟨m,e⟩
  · refine List.mem_flatMap.mpr ⟨A,m,?_⟩
    rw [e]
    exact List.mem_flatMap.mpr ⟨_,a,List.mem_map.mpr ⟨_,b,rfl⟩⟩
  refine List.mem_flatMap.mpr ⟨B,m,?_⟩
  rw [e,Nat.or_comm x y,swap_split A B]
  exact List.mem_flatMap.mpr ⟨_,b,List.mem_map.mpr ⟨_,a,rfl⟩⟩

/-- `lem:enumerate` The split table covers every valid tree, including trees with empty branches. -/
theorem pattern_mem (t : Tree) (v : Valid t) : patternOf t ∈ patterns (leaves t) := by
  induction t with
  | empty => rw [leaves,empty_pattern,checked_patterns,stepPatterns,ite_eq_left atomic_empty]; simp
  | leaf x => rw [leaves,leaf_pattern,checked_patterns,stepPatterns,ite_eq_left (atomic_single x)]; simp
  | fork a b ia ib =>
    rw [leaves,code_tree]
    exact combine_pattern (ia v.1) (ib v.2.1) v.2.2

set_option maxHeartbeats 500000

/-- `lem:realize` Every table pattern has a realizing tree on the indicated leaf set. -/
theorem pattern_realized (M : Mask) (w : Nat) (m : w ∈ patterns M) :
    ∃ t, completeTree M t ∧ patternOf t = w := by
  rw [checked_patterns,stepPatterns] at m
  split at m
  · rename_i a
    obtain rfl := List.mem_singleton.mp m
    rcases a with rfl|⟨x,rfl⟩
    · exact ⟨.empty,⟨trivial,rfl⟩,empty_pattern⟩
    exact ⟨.leaf x,⟨trivial,rfl⟩,leaf_pattern _⟩
  obtain ⟨A,c,p⟩ := List.mem_flatMap.mp m
  obtain ⟨x,ha,t⟩ := List.mem_flatMap.mp p
  obtain ⟨y,hb,rfl⟩ := List.mem_map.mp t
  obtain ⟨a,b,d,e⟩ := cut_reduces _ _ c
  obtain ⟨l,⟨vl,el⟩,hl⟩ := pattern_realized _ _ ha
  obtain ⟨r,⟨vr,er⟩,hr⟩ := pattern_realized _ _ hb
  refine ⟨.fork l r,⟨⟨vl,vr,?_⟩,?_⟩,?_⟩
  · rw [el,er]
    exact d
  · rw [leaves,el,er]
    exact e
  rw [code_tree,hl,hr,el,er]
termination_by M.val
decreasing_by
  · exact a
  exact b

theorem in_ballots {M : Mask} {t : Tree} (p : preserves M t) : patternOf t ∈ ballots M := by
  obtain ⟨⟨v,rfl⟩,d⟩ := p
  exact List.mem_filter.mpr ⟨pattern_mem _ v,(first_request _).mpr d⟩

theorem in_challengers {M : Mask} {t : Tree}
    (v : completeTree M t) (n : ¬Displays t (0,1,2)) : patternOf t ∈ challengers M := by
  obtain ⟨u,rfl⟩ := v
  have f : (patternOf t).testBit 0 = false :=
    Bool.eq_false_iff.mpr (fun h => n ((first_request _).mp h))
  refine List.mem_filter.mpr ⟨pattern_mem _ u,?_⟩
  change (!(patternOf t).testBit 0) = true
  rw [f]
  rfl

theorem realize_ballot {M : Mask} {w : Nat} (h : w ∈ ballots M) :
    ∃ t, preserves M t ∧ patternOf t = w := by
  obtain ⟨a,b⟩ := List.mem_filter.mp h
  obtain ⟨t,k,rfl⟩ := pattern_realized _ _ a
  exact ⟨t,⟨k,(first_request _).mp b⟩,rfl⟩

end
end TripletPareto
