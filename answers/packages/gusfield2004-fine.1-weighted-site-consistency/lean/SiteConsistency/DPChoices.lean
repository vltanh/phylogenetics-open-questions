module
public import SiteConsistency.DPValue
@[expose] public noncomputable section
namespace SiteConsistency.DP

abbrev Choice := Option Nat × (Finset Span × Finset Span)

def choices (B : Finset Span) (w : Span → Nat) (a b : Nat) : Finset Choice := by
  classical
  exact (if optimum B w (a+1) b=bestChild B w a b then
      (bestSets B w (a+1) b).image (fun H => (none,H,∅)) else ∅) ∪
    (ends B a b).biUnion (fun k =>
      if optimum B w a k+optimum B w (k+1) b=bestChild B w a b then
        ((bestSets B w a k).product (bestSets B w (k+1) b)).image (fun p => (some k,p)) else ∅)

def assemble (B : Finset Span) (a b : Nat) (q : Choice) : Finset Span :=
  restore B a b (q.2.1∪q.2.2)

theorem mem_if_empty {α : Type} [DecidableEq α] (p : Prop) [Decidable p] (s : Finset α) (x : α) :
    x∈(if p then s else ∅) ↔ p ∧ x∈s := by
  by_cases hp : p <;> simp [hp]

theorem choice_none (B : Finset Span) (w : Span → Nat) (a b : Nat) (L R : Finset Span) :
    (none,L,R)∈choices B w a b ↔
      optimum B w (a+1) b=bestChild B w a b ∧ L∈bestSets B w (a+1) b ∧ R=∅ := by
  classical
  simp only [choices,Finset.mem_union,Finset.mem_biUnion,mem_if_empty,Finset.mem_image,
    Prod.mk.injEq,Option.some_ne_none,false_and,and_false,exists_false,or_false,true_and]
  simp [eq_comm]

theorem choice_some (B : Finset Span) (w : Span → Nat) (a b k : Nat) (L R : Finset Span) :
    (some k,L,R)∈choices B w a b ↔
      k∈ends B a b ∧ optimum B w a k+optimum B w (k+1) b=bestChild B w a b ∧
        L∈bestSets B w a k ∧ R∈bestSets B w (k+1) b := by
  classical
  simp only [choices,Finset.mem_union,Finset.mem_biUnion,mem_if_empty,Finset.mem_image,
    Prod.mk.injEq,Option.some.injEq]
  aesop

end SiteConsistency.DP
