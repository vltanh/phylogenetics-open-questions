module

public import FixedTreeParsimony.Buds

set_option autoImplicit false

@[expose] public section

namespace FixedTreeParsimony

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

namespace Cut

variable {f : Site} {s : Bool} {c : Site} {z : Site} {h : Vals Bool} {σ : Vertex → Bool}
    {n i : ℕ} {b : Bool}

structure Painted (σ : Vertex → Bool) (c : Site) (s : Bool) (z : Site) (h : Vals Bool) : Prop where
  dnr : ∀ i, σ (donor i) = z i
  recp : ∀ i, σ (recv i) = z i
  common : ∀ i, σ (spine i) = s
  split : ∀ i, σ (forkPt i) = s
  branch : ∀ i b, σ (hub i b) = s
  fork : ∀ i b, σ (hinge i b) = h i b
  tip : ∀ x, σ (.inr x) = c x
  link : ∀ i b, c (tax i b 0) = z i

theorem paint (s : Bool) (h : Vals Bool) (hz : ∀ i b, c (tax i b 0) = z i) :
    ∃ σ, Painted σ c s z h := by
  obtain ⟨σ,h1,h2,h3,h4,h5,h6,h7⟩ := name_values z z (fun _ => s) (fun _ => s)
    (fun _ _ => s) h c
  exact ⟨σ,h1,h2,h3,h4,h5,h6,h7,hz⟩

theorem Painted.at_tips (hp : Painted σ c s z h) (n : ℕ) (f : Site) :
    AtTips (witness n f) c σ := by
  intro v _ x hv
  change tags v = some x at hv
  cases v with
  | inl u => contradiction
  | inr y =>
    simp at hv
    exact hp.tip _ |>.trans (congrArg c hv)

def billArc (σ : Vertex → Bool) (n : ℕ) (e : Arc) :=
  if ∃ i ∈ range n, e.2 = recv i then 0 else diff (σ e.1) (σ e.2)

def tally (σ : Vertex → Bool) (n : ℕ) (A : Finset Arc) := ∑ e ∈ A, billArc σ n e

theorem bill_le (σ : Vertex → Bool) (n : ℕ) (e : Arc) :
    billArc σ n e ≤ diff (σ e.1) (σ e.2) := by unfold billArc; split <;> omega

theorem expense (hp : Painted σ c s z h) (n : ℕ) (f : Site) :
    changes (witness n f).takeTransfers σ ≤ tally σ n (drawing f n).arcs := by
  let P := fun e : Arc => σ e.1 ≠ σ e.2 ∧ ¬∃ i ∈ range n, e.2 = recv i
  have he (e) : billArc σ n e = if P e then 1 else 0 := by
    unfold P billArc diff
    split <;> split <;> grind
  simp only [tally,he,sum_boole,Nat.cast_id]
  apply card_le_card
  intro e hm
  obtain ⟨hh,hn⟩ := mem_filter.mp hm
  rcases take_arcs.mp hh with ⟨i,_,rfl⟩|⟨h1,h2⟩
  · exact (hn ((hp.dnr i).trans (hp.recp i).symm)).elim
  · exact mem_filter.mpr ⟨h1,hn,by rintro ⟨j,hj,he⟩; exact h2 _ hj he⟩

theorem tally_union (A B : Finset Arc) :
    tally σ n (A ∪ B) ≤ tally σ n A + tally σ n B := by
  unfold tally
  exact (Nat.le_add_right _ _).trans_eq sum_union_inter

theorem tally_ins (a : Arc) (A : Finset Arc) :
    tally σ n (insert a A) ≤ billArc σ n a + tally σ n A := by
  simpa [tally] using tally_union (σ := σ) (n := n) {a} A

theorem tally_link (x y : Vertex) (A : Finset Arc) :
    tally σ n (line x [y] ∪ A) ≤ diff (σ x) (σ y) + tally σ n A := by
  simp only [line_cons,line_nil,insert_union,empty_union]
  exact (tally_ins _ _).trans (Nat.add_le_add_right (bill_le σ n _) _)

theorem tally_combine (x y z : Vertex) (A B : Finset Arc) :
    tally σ n ((line x [y] ∪ A) ∪ (line x [z] ∪ B)) ≤
      diff (σ x) (σ y) + tally σ n A + (diff (σ x) (σ z) + tally σ n B) :=
  (tally_union _ _).trans (Nat.add_le_add (tally_link _ _ _) (tally_link _ _ _))

@[simp] theorem diff_same (s : Bool) : diff s s = 0 := by simp [diff]
@[simp] theorem tally_empty : tally σ n ∅ = 0 := by simp [tally]

def armSum (f c : Site) (s : Bool) (z : Site) (h : Vals Bool) (i : ℕ) (b : Bool) :=
  diff s (h i b) + (if b = f i then 0 else diff (h i b) (z i)) +
    diff (h i b) (c (tax i b 1)) + diff s (c (tax i b 2))

theorem main_cost (hp : Painted σ c s z h) (hi : i < n) (f : Site) :
    tally σ n (line (hinge i b) [point f i b,.inr (tax i b 0)]) ≤
      if b = f i then 0 else diff (h i b) (z i) := by
  rw [line_cons]
  have he : σ (point f i b) = z i := by unfold point; split <;> simp [hp.dnr,hp.recp]
  have ht : tally σ n (line (point f i b) [.inr (tax i b 0)]) ≤ 0 := by
    simpa [he,hp.tip,hp.link] using
      (tally_link (σ := σ) (n := n) (point f i b) (.inr (tax i b 0)) ∅)
  apply (tally_ins _ _).trans
  rw [Nat.eq_zero_of_le_zero ht,add_zero]
  by_cases hb : b = f i
  · rw [ite_eq_left hb,billArc,ite_eq_left ⟨_,mem_range.mpr hi,by simp [point,hb]⟩]
  · rw [ite_eq_right hb]
    exact (bill_le _ _ _).trans_eq (by simp [he,hp.fork])

theorem branch_cost (hp : Painted σ c s z h) (hi : i < n) (f : Site) (b : Bool) :
    tally σ n (branch f i b).arcs ≤ armSum f c s z h i b := by
  have hm := main_cost (b := b) hp hi f
  have hg := tally_link (σ := σ) (n := n) (hinge i b) (.inr (tax i b 1)) ∅
  have hh := tally_union (σ := σ) (n := n)
    (line (hinge i b) [point f i b,.inr (tax i b 0)])
    (line (hinge i b) [.inr (tax i b 1)] ∪ ∅)
  simp only [branch,Draw.arcs,List.nil_append,Draw.top,List.cons_append]
  refine (tally_combine _ _ _ _ _).trans ?_
  simp only [union_empty,hp.tip,hp.branch,hp.fork,tally_empty,add_zero,armSum] at *
  omega

theorem pair_cost (hp : Painted σ c s z h) (hi : i < n) (f : Site) :
    tally σ n (pairDraw f i).arcs ≤ armSum f c s z h i false + armSum f c s z h i true := by
  rw [pairDraw,Draw.arcs]
  refine (tally_combine _ _ _ _ _).trans ?_
  have ht (b) : (branch f i b).top = hub i b := rfl
  simp only [ht,hp.branch,hp.split,diff_same,zero_add]
  exact Nat.add_le_add (branch_cost hp hi f false) (branch_cost hp hi f true)

theorem total_cost (hp : Painted σ c s z h) (n : ℕ) (f : Site) :
    changes (witness n f).takeTransfers σ ≤
      (∑ i ∈ range n, (armSum f c s z h i false + armSum f c s z h i true)) + diff s (c 0) := by
  have ht (j : ℕ) (hj : j ≤ n) :
      diff s (σ (drawing f j).top) + tally σ n (drawing f j).arcs ≤
      (∑ i ∈ range j, (armSum f c s z h i false + armSum f c s z h i true)) + diff s (c 0) := by
    induction j with
    | zero => simp [drawing,Draw.top,Draw.arcs,hp.tip]
    | succ j ih =>
      rw [drawing,Draw.arcs,sum_range_succ]
      have htop (x : Vertex) (l r : Draw) : (Draw.join x [] l [] r).top = x := rfl
      rw [htop,hp.common,diff_same,zero_add]
      apply (tally_combine _ _ _ _ _).trans
      have hh : (pairDraw f j).top = forkPt j := rfl
      rw [hp.common,hh,hp.split,diff_same,zero_add]
      have h1 := pair_cost hp hj f
      have h2 := ih (by omega)
      omega
  exact (expense hp n f).trans ((Nat.le_add_left _ _).trans (ht n le_rfl))

theorem force_cost (f : Site) (i : ℕ) (hi : i < n) :
    ∃ σ, AtTips (witness n f) (force i) σ ∧ changes (witness n f).takeTransfers σ ≤ 1 := by
  let z := fun j => decide (j = i)
  let h := fun (_ : ℕ) (_ : Bool) => false
  obtain ⟨σ,hσ⟩ := paint (c := force i) (z := z) false h (by intros; simp [force,z])
  refine ⟨σ,hσ.at_tips n f,(total_cost hσ n f).trans ?_⟩
  have he (j : ℕ) :
      armSum f (force i) false z h j false + armSum f (force i) false z h j true =
      if i = j then 1 else 0 := by
    by_cases hj : i = j <;> cases hh : f j <;>
      simp [armSum,force,diff,z,h,hh,hj,eq_comm]
  simp only [he,sum_ite_eq_of_mem _ _ _ (mem_range.mpr hi)]
  simp [force]

def failed (f : Site) (e : ℕ × ℕ) (p : Bool) := !(accepts f e p)

def insideState (f : Site) (e : ℕ × ℕ) (p : Bool) (i : ℕ) (b : Bool) :=
  if b = f i then !(designated e p i b) else true

theorem rejected {e : ℕ × ℕ} {p : Bool} (hd : designated e p i b = true)
    (hb : b ≠ f i) : failed f e p = true := by
  unfold failed accepts
  simp only [Bool.not_eq_true',decide_eq_false_iff_not]
  rintro ⟨hx,hy⟩
  rcases of_decide_eq_true hd with ⟨h1,h2⟩|⟨h1,h2⟩
  · exact hb (by rw [h1,h2,hx])
  · exact hb (by rw [h1,h2,hy])

theorem arm_test (f : Site) (e : ℕ × ℕ) (p : Bool) (i : ℕ) (b : Bool) :
    armSum f (test e p) (failed f e p) (fun _ => true) (insideState f e p) i b = 1 := by
  simp only [armSum,insideState,test,encoded_inner,encoded_outer]
  by_cases hb : b = f i
  · subst b
    cases designated e p i (f i) <;> cases failed f e p <;> simp [diff]
  · rw [ite_eq_right hb,ite_eq_right hb]
    cases hd : designated e p i b
    · cases failed f e p <;> decide
    · rw [rejected hd hb]
      decide

theorem test_cost (f : Site) (n : ℕ) (e : ℕ × ℕ) (p : Bool) :
    ∃ σ, AtTips (witness n f) (test e p) σ ∧
    changes (witness n f).takeTransfers σ ≤ 2*n + extra f e p := by
  obtain ⟨σ,hσ⟩ := paint (c := test e p) (z := fun _ => true)
    (failed f e p) (insideState f e p) (by intros; simp [test])
  refine ⟨σ,hσ.at_tips n f,(total_cost hσ n f).trans ?_⟩
  simp only [arm_test,sum_const,card_range,smul_eq_mul]
  simp [test,extra,failed,diff,Nat.mul_comm]

end Cut

end
end FixedTreeParsimony
