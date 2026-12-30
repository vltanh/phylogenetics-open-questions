module

public import GallCoverage.Model

set_option autoImplicit false

@[expose] public section

namespace GallCoverageProof

open GallCoverageDraft Finset

lemma convex_choose {u v : ℕ} (le : u ≤ v) (t d : ℕ) :
    (u+t).choose d + v.choose d ≤ u.choose d + (v+t).choose d := by
  cases d with
  | zero => simp
  | succ d =>
    induction t with
    | zero => simp
    | succ t ih =>
      rw [← Nat.add_assoc,← Nat.add_assoc v, Nat.choose_succ_succ, Nat.choose_succ_succ (v+t)]
      simp only [Nat.succ_eq_add_one]
      have := Nat.choose_le_choose d (Nat.add_le_add_right le t)
      omega

lemma merge_choose {s u v : ℕ} (pos : 0 < s) (hu : u ≤ s) (hv : v < s) (d : ℕ)
    (hd : 0 < d) :
    u.choose d + v.choose d ≤ ((u+v)/s)*s.choose d + ((u+v)%s).choose d := by
  by_cases h : u+v < s
  · rw [Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h,Nat.zero_mul,zero_add]
    have h' := convex_choose (Nat.zero_le u) v d
    rw [zero_add,Nat.choose_eq_zero_of_lt hd] at h'
    omega
  let r := u+v-s
  have ru : r ≤ u := by unfold r; omega
  have eq : r+(s-u) = v := by unfold r; omega
  have h' := convex_choose ru (s-u) d
  rw [eq,Nat.add_sub_of_le hu] at h'
  have rs : r < s := by unfold r; omega
  rw [show u+v = r+s by unfold r; omega, Nat.add_div_right _ pos, Nat.div_eq_of_lt rs,
    Nat.add_mod_right, Nat.mod_eq_of_lt rs, zero_add, Nat.one_mul]
  omega

lemma carry_choose {s u : ℕ} (pos : 0 < s) (hu : u ≤ s) (n d : ℕ)
    (hd : 0 < d) :
    u.choose d + ((n/s)*s.choose d + (n%s).choose d) ≤
      ((u+n)/s)*s.choose d + ((u+n)%s).choose d := by
  have h := merge_choose pos hu (Nat.mod_lt n pos) d hd
  rw [show u+n = (u+n%s)+s*(n/s) by rw [Nat.add_assoc,Nat.mod_add_div],
    Nat.add_mul_div_left _ _ pos, Nat.add_mul_mod_self_left,Nat.add_mul]
  omega

variable {X : Type*} [DecidableEq X]

lemma first_disjoint (g : Finset X) (gs : List (Finset X))
    (pair : (g::gs).Pairwise Disjoint) :
    Disjoint g (gs.toFinset.biUnion id) := by
  refine disjoint_left.mpr ?_
  intro x hx xu
  obtain ⟨t,ht,xt⟩ := mem_biUnion.mp xu
  exact disjoint_left.mp ((List.pairwise_cons.mp pair).1 t (List.mem_toFinset.mp ht)) hx xt

lemma sum_choose_union (s d : ℕ) (capacity : 0 < s) (hd : 0 < d)
    (gs : List (Finset X)) (pair : gs.Pairwise Disjoint)
    (small : ∀ g ∈ gs, g.card ≤ s) :
    (gs.map (fun b => b.card.choose d)).sum ≤
      (gs.toFinset.biUnion id).card / s * s.choose d +
      ((gs.toFinset.biUnion id).card % s).choose d := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    rw [List.map_cons,List.sum_cons,List.toFinset_cons,biUnion_insert,id,
      card_union_of_disjoint (first_disjoint _ _ pair)]
    refine (Nat.add_le_add_left (ih (List.pairwise_cons.mp pair).2
      (fun t ht => small t (List.mem_cons_of_mem _ ht))) _).trans ?_
    exact carry_choose capacity (small _ (by simp)) _ d hd

/-- `lem:partition` -/
theorem partition_bound {X : Type*} [DecidableEq X]
    (taxa : Finset X) (s d : ℕ) (capacity : 0 < s) (hd : 0 < d)
    (groups : List (Finset X)) (partition : partitionsTaxa taxa s groups) :
    (groups.map (fun b => b.card.choose d)).sum ≤
      (taxa.card / s) * s.choose d + (taxa.card % s).choose d := by
  have h := sum_choose_union s d capacity hd groups partition.1 partition.2.2
  rw [partition.2.1] at h
  exact h

/-- `lem:partition` -/
theorem partition_triple_bound {X : Type*} [DecidableEq X]
    (taxa : Finset X) (s : ℕ) (capacity : 3 ≤ s) (groups : List (Finset X))
    (partition : partitionsTaxa taxa s groups) :
    (groups.map (fun b => b.card.choose 3)).sum ≤
      (taxa.card / s) * s.choose 3 + (taxa.card % s).choose 3 := by
  exact partition_bound taxa s 3 (by omega) (by decide) groups partition

end GallCoverageProof
