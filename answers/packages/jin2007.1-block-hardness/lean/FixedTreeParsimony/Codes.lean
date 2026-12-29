module

public import FixedTreeParsimony.Screen

set_option autoImplicit false

@[expose] public section

namespace FixedTreeParsimony

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

namespace Cut

variable {n i j : ℕ} {b : Bool} {c : Site} {σ : Colour}

@[simp] theorem encoded_zero (F : ℕ → Bool → ℕ → Bool) : encodeSite F 0 = false := by
  simp [encodeSite]

theorem encoded_read (F : ℕ → Bool → ℕ → Bool) (i : ℕ) (b : Bool) (hj : j < 3) :
    encodeSite F (tax i b j) = F i b j := by
  unfold encodeSite
  have hs : tax i b j ≠ 0 := by unfold tax; omega
  have h1 : (tax i b j - 1) / 6 = i := by cases b <;> simp [tax,pos] <;> omega
  have h2 : decide (3 ≤ (tax i b j - 1) % 6) = b := by
    cases b <;> simp [tax,pos] <;> omega
  have h3 : (tax i b j - 1) % 3 = j := by unfold tax; omega
  rw [ite_eq_right hs,h1,h2,h3]

@[simp] theorem encoded_main (F : ℕ → Bool → ℕ → Bool) (i : ℕ) (b : Bool) :
    encodeSite F (tax i b 0) = F i b 0 := encoded_read F i b (by decide)
@[simp] theorem encoded_inner (F : ℕ → Bool → ℕ → Bool) (i : ℕ) (b : Bool) :
    encodeSite F (tax i b 1) = F i b 1 := encoded_read F i b (by decide)
@[simp] theorem encoded_outer (F : ℕ → Bool → ℕ → Bool) (i : ℕ) (b : Bool) :
    encodeSite F (tax i b 2) = F i b 2 := encoded_read F i b (by decide)

theorem base_labels (n : ℕ) : onTaxa (base n) (6*n+1) := by
  induction n with
  | zero => simp [base,onTaxa,leafLabels]
  | succ n ih =>
    have h1 : ∀ x, x ∈ leafLabels (base n) ↔ x < 6*n+1 := by
      intro x
      rw [←List.mem_toFinset,ih.2,mem_range]
    have h2 : ∀ x, x ∈ leafLabels (pair n) ↔ 6*n+1 ≤ x ∧ x < 6*(n+1)+1 := by
      intro x
      simp [pair,bud,leafLabels,tax,pos]
      omega
    rw [base,onTaxa,leafLabels]
    constructor
    · rw [List.nodup_append]
      refine ⟨?_,ih.1,?_⟩
      · simp [pair,bud,leafLabels,tax,pos,List.nodup_cons]
        omega
      · intro x hx y hy
        rw [h1] at hy
        rw [h2] at hx
        omega
    · ext x
      rw [List.mem_toFinset,List.mem_append,h1,h2,mem_range]
      omega

def block (n i : ℕ) (u : Address) : Address := List.replicate (n-(i+1)) true ++ u
def shift (n i : ℕ) (e : Edge) : Edge := (block n i e.1,block n i e.2)

theorem block_top (n : ℕ) (u) : block (n+1) n u = u := by simp [block]
theorem block_tail (hi : i < n) (u) :
    block (n+1) i u = true :: block n i u := by
  simp only [block,show n+1-(i+1) = n-(i+1)+1 by omega,List.replicate_succ,List.cons_append]

def place (b : Bool) (u : Address) : Address := false :: b :: u
def start (b : Bool) := place b []
def joint (b : Bool) := place b [false]
def mainTip (b : Bool) := place b [false,false]
def innerTip (b : Bool) := place b [false,true]
def outerTip (b : Bool) := place b [true]

def rowEdges (w : Cost) (b : Bool) : ℕ :=
  w ([false], start b) + w (start b,joint b) + w (start b,outerTip b) +
  w (joint b,mainTip b) + w (joint b,innerTip b)
def rowSum (w : Cost) : ℕ :=
  w (stem false) + w (stem true) + rowEdges w false + rowEdges w true
def localSum (n i : ℕ) (w : Cost) : ℕ := rowSum (w ∘ shift n i)

theorem score_step (w : Cost) (n : ℕ) :
    count (base (n+1)) w = rowSum w + count (base n) (w ∘ down true) := by
  unfold count
  rw [base,fork_sum,pair,fork_sum,bud,bud,fork_sum,fork_sum,fork_sum,fork_sum]
  simp only [no_leaf_edges,sum_empty,add_zero]
  simp only [rowSum,rowEdges,down,stem,place,start,joint,outerTip,mainTip,innerTip,
    Function.comp_apply]
  omega

theorem score_total (w : Cost) (n : ℕ) :
    count (base n) w = ∑ i ∈ range n, localSum n i w := by
  induction n generalizing w with
  | zero => simp [base,count]
  | succ n ih =>
    rw [score_step,ih,sum_range_succ,add_comm]
    congr 1
    · apply sum_congr rfl
      intro i hi
      have h : (w ∘ down true) ∘ shift n i = w ∘ shift (n+1) i := by
        ext e
        simp [Function.comp_apply,shift,down,block_tail (mem_range.mp hi)]
      exact congrArg rowSum h
    · have h : w = w ∘ shift (n+1) n := by
        ext e
        simp [shift,block_top]
      exact congrArg rowSum h

theorem local_le (w : Cost) (hi : i < n) :
    localSum n i w ≤ count (base n) w := by
  rw [score_total]
  exact single_le_sum (f := fun i => localSum n i w) (fun i _ => Nat.zero_le _) (mem_range.mpr hi)

theorem match_side (h : Match (base (n+1)) c σ) :
    Match (base n) c (fun v => σ (true::v)) :=
  fun _ hu x hx => h _ (addresses_branch.mpr hu) x hx

theorem sample (h : Match (base n) c σ) (hi : i < n) (b : Bool) :
    σ (block n i (mainTip b)) = c (tax i b 0) ∧
    σ (block n i (innerTip b)) = c (tax i b 1) ∧
    σ (block n i (outerTip b)) = c (tax i b 2) := by
  induction n generalizing σ with
  | zero => omega
  | succ n ih =>
    by_cases he : i = n
    · subst i
      simp only [block_top]
      cases b <;> exact ⟨h _ (by simp [mainTip,place,base,pair,arm,bud]) _ rfl,
        h _ (by simp [innerTip,place,base,pair,arm,bud]) _ rfl,
        h _ (by simp [outerTip,place,base,pair,arm,bud]) _ rfl⟩
    · have hh : i < n := by omega
      simp only [block_tail hh]
      exact ih (match_side h) hh

theorem sample_zero (h : Match (base n) c σ) :
    σ (List.replicate n true) = c 0 := by
  induction n generalizing σ with
  | zero => exact h [] (addresses_root _) 0 rfl
  | succ n ih =>
    rw [List.replicate_succ]
    exact ih (match_side h)

end Cut

end
end FixedTreeParsimony
