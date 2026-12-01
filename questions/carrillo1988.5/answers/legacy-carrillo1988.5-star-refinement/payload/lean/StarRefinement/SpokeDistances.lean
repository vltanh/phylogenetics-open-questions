module
public import StarRefinement.MatchingUnique
@[expose] public noncomputable section
namespace StarRefinement

def insertedPairs (w : List α) : List (PairCol α) := w.map (fun x => (none,some x))
def prefixPairs (a b : α) (w : List α) := (some a,some a)::(some b,some b)::insertedPairs w
def singlePrefixPairs (a b : α) (w : List α) := (none,some a)::(some b,some b)::insertedPairs w

theorem prefixPairs_legal (a b : α) (w : List α) : pairLegal (prefixPairs a b w) [a,b] (a::b::w) := by
  simp [pairLegal,prefixPairs,insertedPairs,List.filterMap_map,Function.comp_def]

theorem singlePrefixPairs_legal (a b : α) (w : List α) : pairLegal (singlePrefixPairs a b w) [b] (a::b::w) := by
  simp [pairLegal,singlePrefixPairs,insertedPairs,List.filterMap_map,Function.comp_def]

theorem prefixPairs_cost [DecidableEq α] (a b : α) (w : List α) :
    pairCost unitPrice (prefixPairs a b w) = (w.length:ℝ) := by
  simp [pairCost,prefixPairs,insertedPairs,unitPrice,List.map_map,Function.comp_def]

theorem singlePrefixPairs_cost [DecidableEq α] (a b : α) (w : List α) :
    pairCost unitPrice (singlePrefixPairs a b w) = 1+(w.length:ℝ) := by
  simp [pairCost,singlePrefixPairs,insertedPairs,unitPrice,List.map_map,Function.comp_def]

theorem prefix_distance [DecidableEq α] (a b : α) (w : List α) :
    distance unitPrice [a,b] (a::b::w) = (w.length:ℝ) := by
  have upper := distance_le_pairCost unitPrice [a,b] (a::b::w) (prefixPairs a b w) (prefixPairs_legal a b w)
  rw [prefixPairs_cost] at upper
  have lower := distance_length_lower (α := α) [a,b] (a::b::w)
  simp only [List.length_cons,List.length_nil,Nat.cast_add,Nat.cast_one,Nat.cast_zero] at lower
  linarith

theorem single_prefix_distance [DecidableEq α] (a b : α) (w : List α) :
    distance unitPrice [b] (a::b::w) = 1+(w.length:ℝ) := by
  have upper := distance_le_pairCost unitPrice [b] (a::b::w) (singlePrefixPairs a b w) (singlePrefixPairs_legal a b w)
  rw [singlePrefixPairs_cost] at upper
  have lower := distance_length_lower (α := α) [b] (a::b::w)
  simp only [List.length_cons,List.length_nil,Nat.cast_add,Nat.cast_one,Nat.cast_zero] at lower
  linarith

theorem prefix_unique [DecidableEq α] (a b : α) (w : List α) (ne : a ≠ b) (absent : b ∉ w) :
    ∃! P : List (PairCol α), pairLegal P [a,b] (a::b::w) ∧
      pairCost unitPrice P = distance unitPrice [a,b] (a::b::w) := by
  refine ⟨prefixPairs a b w,⟨prefixPairs_legal a b w,?_⟩,?_⟩
  · rw [prefixPairs_cost,prefix_distance]
  · rintro Q ⟨legal,score⟩
    apply prefix_matching_unique a b w ne absent Q legal
    apply tight_pair_matches
    rw [legal.2.1,legal.2.2,score,prefix_distance]
    simp only [List.length_cons,List.length_nil,Nat.cast_add,Nat.cast_one,Nat.cast_zero]
    ring

theorem single_prefix_unique [DecidableEq α] (a b : α) (w : List α) (ne : a ≠ b) (absent : b ∉ w) :
    ∃! P : List (PairCol α), pairLegal P [b] (a::b::w) ∧
      pairCost unitPrice P = distance unitPrice [b] (a::b::w) := by
  refine ⟨singlePrefixPairs a b w,⟨singlePrefixPairs_legal a b w,?_⟩,?_⟩
  · rw [singlePrefixPairs_cost,single_prefix_distance]
  · rintro Q ⟨legal,score⟩
    apply short_prefix_matching_unique a b w ne absent Q legal
    apply tight_pair_matches
    rw [legal.2.1,legal.2.2,score,single_prefix_distance]
    simp only [List.length_cons,List.length_nil,Nat.cast_add,Nat.cast_one,Nat.cast_zero]
    ring

theorem unique_reverse (d : Price α) (hd : good d) (u v : List α)
    (unique : ∃! P : List (PairCol α), pairLegal P u v ∧ pairCost d P = distance d u v) :
    ∃! Q : List (PairCol α), pairLegal Q v u ∧ pairCost d Q = distance d v u := by
  obtain ⟨P,⟨legal,value⟩,only⟩ := unique
  refine ⟨P.map Prod.swap,⟨pair_swap_legal P u v legal,?_⟩,?_⟩
  · rw [pairCost_swap d hd,value,distance_symm d hd u v]
  · rintro Q ⟨hq,qvalue⟩
    have swapped : pairLegal (Q.map Prod.swap) u v ∧ pairCost d (Q.map Prod.swap) = distance d u v := by
      refine ⟨pair_swap_legal Q v u hq,?_⟩
      rw [pairCost_swap d hd,qvalue,distance_symm d hd v u]
    have eq := congrArg (List.map Prod.swap) (only (Q.map Prod.swap) swapped)
    simpa only [List.map_map,Function.comp_def,Prod.swap_swap,List.map_id'] using eq

end StarRefinement
