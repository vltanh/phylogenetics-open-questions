import SparseSplits
import SlotLaw

namespace CollessCounts
open Finset

/-- Distinct daughter populations are distinguished by their sizes. With
equal populations the daughter shapes form an unordered pair. -/
def pairValue (row : ℕ → ℚ) (s a : ℕ) : ℚ :=
  if a=s-a then (row a * row a + row a)/2 else row a * row (s-a)

private instance (s a : ℕ) : Decidable (ProperSplit s a) := by
  unfold ProperSplit; infer_instance

private theorem range_splits (d s : ℕ) (fit : s≤2^d) :
    ((range (s/2)).filter (fun i => ProperSplit s (i+1))).map
      ⟨Nat.succ,Nat.succ_injective⟩ = (splitList d s).toFinset := by
  ext a
  simp only [mem_map,mem_filter,mem_range,Function.Embedding.coeFn_mk,List.mem_toFinset,
    splitList_spec d s a fit]
  constructor
  · rintro ⟨i,⟨_,good⟩,rfl⟩; exact good
  · intro good
    have half := good.2.1
    have pos := good.1
    exact ⟨a-1,⟨by omega,by simpa only [show a-1+1=a by omega] using good⟩,by omega⟩

/-- The sparse transition gives the cardinality at the next height,
including the contribution of putting every mark on the same side. -/
theorem sparse_step (d s h : ℕ) (fit : s≤2^d) (two : 2≤s) :
    slotSeq s (h+1) = slotSeq s h +
      ∑ a ∈ (splitList d s).toFinset, pairValue (fun t => slotSeq t h) s a := by
  have law := congrFun (slotLaw.2 s two) h
  change slotSeq s (h+1)-slotSeq s h = _ at law
  have eq : (∑ i ∈ range (s/2), splitTerm slotSeq (i+1) (s-(i+1)) h) =
      ∑ a ∈ (splitList d s).toFinset, pairValue (fun t => slotSeq t h) s a := by
    rw [←range_splits d s fit,Finset.sum_map,Finset.sum_filter]
    apply sum_congr rfl
    intro i hi
    have small := mem_range.mp hi
    have pos : 0 < i+1 := by omega
    have bound : 2*(i+1)≤s := by omega
    simp only [Function.Embedding.coeFn_mk,ProperSplit,pos,bound,true_and,splitTerm,
      min_eq_left (show i+1≤s-(i+1) by omega),show i+1+(s-(i+1))=s by omega,pairValue]
    split_ifs with good same
    · simp only [Pi.smul_apply,Pi.mul_apply,Pi.add_apply,smul_eq_mul,←same]; ring
    · rfl
    · rfl
  simp only [Finset.sum_apply] at law
  rw [←eq,←law]
  ring

end CollessCounts
