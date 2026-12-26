module
public import SiteConsistency.DPInjection
@[expose] public noncomputable section
namespace SiteConsistency.DP

def skipChoices (B : Finset Span) (w : Span → Nat) (a b : Nat) : Finset Choice := by
  classical
  exact if optimum B w (a+1) b=bestChild B w a b then
    (bestSets B w (a+1) b).image (fun H => (none,H,∅)) else ∅

def splitChoices (B : Finset Span) (w : Span → Nat) (a b k : Nat) : Finset Choice := by
  classical
  exact if optimum B w a k+optimum B w (k+1) b=bestChild B w a b then
    ((bestSets B w a k).product (bestSets B w (k+1) b)).image (fun p => (some k,p)) else ∅

theorem skip_tag {B : Finset Span} {w : Span → Nat} {a b : Nat} {q : Choice}
    (member : q∈skipChoices B w a b) : q.1=none := by
  classical
  rw [skipChoices,mem_if_empty] at member
  obtain ⟨H,hH,rfl⟩ := Finset.mem_image.mp member.2
  rfl

theorem split_tag {B : Finset Span} {w : Span → Nat} {a b k : Nat} {q : Choice}
    (member : q∈splitChoices B w a b k) : q.1=some k := by
  classical
  rw [splitChoices,mem_if_empty] at member
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp member.2
  rfl

theorem sum_choices (B : Finset Span) (w : Span → Nat) (a b : Nat) (f : Choice → Nat) :
    (choices B w a b).sum f =
      (if optimum B w (a+1) b=bestChild B w a b then
        (bestSets B w (a+1) b).sum (fun H => f (none,H,∅)) else 0) +
      (ends B a b).sum (fun k =>
        if optimum B w a k+optimum B w (k+1) b=bestChild B w a b then
          (bestSets B w a k).sum (fun L => (bestSets B w (k+1) b).sum (fun R => f (some k,L,R))) else 0) := by
  classical
  change ((skipChoices B w a b)∪(ends B a b).biUnion (splitChoices B w a b)).sum f=_
  have disj : Disjoint (skipChoices B w a b) ((ends B a b).biUnion (splitChoices B w a b)) := by
    rw [Finset.disjoint_left]
    intro q hq hp
    obtain ⟨k,hk,hp⟩ := Finset.mem_biUnion.mp hp
    have hs := skip_tag hq
    have ht := split_tag hp
    rw [hs] at ht
    contradiction
  have pairwise : Set.PairwiseDisjoint (↑(ends B a b)) (splitChoices B w a b) := by
    intro j hj k hk ne
    change Disjoint (splitChoices B w a b j) (splitChoices B w a b k)
    rw [Finset.disjoint_left]
    intro q hq hp
    have hs := split_tag hq
    have ht := split_tag hp
    rw [hs] at ht
    exact ne (Option.some.inj ht)
  rw [Finset.sum_union disj,Finset.sum_biUnion pairwise]
  congr 1
  · unfold skipChoices
    split_ifs
    · rw [Finset.sum_image]
      intro x hx y hy h
      exact congrArg (fun q : Choice => q.2.1) h
    · simp
  · apply Finset.sum_congr rfl
    intro k hk
    unfold splitChoices
    split_ifs
    · rw [Finset.sum_image (fun x _ y _ h => congrArg (fun q : Choice => q.2) h)]
      exact Finset.sum_product _ _ (fun p => f (some k,p))
    · simp

theorem bestSets_image (B : Finset Span) (w : Span → Nat) (ok : ∀ e∈B,valid e)
    (pos : ∀ e∈B,0<w e) (a b : Nat) (hab : a≤b) :
    bestSets B w a b=(choices B w a b).image (assemble B a b) := by
  classical
  ext H
  constructor
  · intro hH
    obtain ⟨q,hq,rfl⟩ := best_assemble B w ok pos a b hab H hH
    exact Finset.mem_image.mpr ⟨q,hq,rfl⟩
  · intro hH
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hH
    exact assemble_best B w ok pos a b hab q hq

theorem sum_rec (B : Finset Span) (w : Span → Nat) (ok : ∀ e∈B,valid e)
    (pos : ∀ e∈B,0<w e) (a b : Nat) (hab : a≤b) (f : Finset Span → Nat) :
    (bestSets B w a b).sum f =
      (if optimum B w (a+1) b=bestChild B w a b then
        (bestSets B w (a+1) b).sum (fun H => f (restore B a b H)) else 0) +
      (ends B a b).sum (fun k =>
        if optimum B w a k+optimum B w (k+1) b=bestChild B w a b then
          (bestSets B w a k).sum (fun L => (bestSets B w (k+1) b).sum (fun R => f (restore B a b (L∪R)))) else 0) := by
  classical
  rw [bestSets_image B w ok pos a b hab,Finset.sum_image (assemble_injective B w ok pos a b),sum_choices]
  simp only [assemble,Finset.union_empty]

end SiteConsistency.DP
