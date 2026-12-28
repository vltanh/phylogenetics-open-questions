module
public import SiteConsistency.DPCount
@[expose] public noncomputable section
namespace SiteConsistency.DP

def occurrence (e : Span) (H : Finset Span) : Nat := if e∈H then 1 else 0

def marked (B : Finset Span) (w : Span → Nat) (a b : Nat) (e : Span) : Nat :=
  (bestSets B w a b).sum (occurrence e)

theorem marked_card (B : Finset Span) (w : Span → Nat) (a b : Nat) (e : Span) :
    marked B w a b e=((bestSets B w a b).filter (fun H => e∈H)).card := by
  classical
  exact Finset.sum_boole _ _

theorem occurrence_restore (B : Finset Span) (a b : Nat) (e : Span) (H : Finset Span)
    (ne : e≠(a,b)) : occurrence e (restore B a b H)=occurrence e H := by
  classical
  by_cases edge : (a,b)∈B <;> simp [occurrence,restore,edge,ne]

theorem occurrence_union (e : Span) (L R : Finset Span) (disj : Disjoint L R) :
    occurrence e (L∪R)=occurrence e L+occurrence e R := by
  classical
  by_cases left : e∈L <;> by_cases right : e∈R <;> simp [occurrence,left,right]
  exact False.elim (Finset.disjoint_left.mp disj left right)

theorem marked_rec (B : Finset Span) (w : Span → Nat) (ok : ∀ e∈B,valid e)
    (pos : ∀ e∈B,0<w e) (a b : Nat) (hab : a≤b) (e : Span) (ne : e≠(a,b)) :
    marked B w a b e =
      (if optimum B w (a+1) b=bestChild B w a b then marked B w (a+1) b e else 0) +
      (ends B a b).sum (fun k => if optimum B w a k+optimum B w (k+1) b=bestChild B w a b
        then marked B w a k e*countSets B w (k+1) b+countSets B w a k*marked B w (k+1) b e else 0) := by
  classical
  rw [marked,sum_rec B w ok pos a b hab]
  congr 1
  · split_ifs
    · apply Finset.sum_congr rfl
      intro H hH
      exact occurrence_restore B a b e H ne
    · rfl
  · apply Finset.sum_congr rfl
    intro k hk
    split_ifs
    · calc
        (bestSets B w a k).sum (fun L => (bestSets B w (k+1) b).sum
            (fun R => occurrence e (restore B a b (L∪R)))) =
          (bestSets B w a k).sum (fun L => (bestSets B w (k+1) b).sum
            (fun R => occurrence e L+occurrence e R)) := by
          apply Finset.sum_congr rfl
          intro L hL
          apply Finset.sum_congr rfl
          intro R hR
          rw [occurrence_restore B a b e (L∪R) ne]
          exact occurrence_union e L R (split_disjoint ok
            ((best_iff _ _ _ _ _).mp hL).1 ((best_iff _ _ _ _ _).mp hR).1)
        _ = marked B w a k e*countSets B w (k+1) b+countSets B w a k*marked B w (k+1) b e := by
          simp only [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,marked,countSets]
          rw [← Finset.mul_sum]
          ring
    · rfl

theorem marked_whole (B : Finset Span) (w : Span → Nat) (pos : ∀ e∈B,0<w e)
    (a b : Nat) (edge : (a,b)∈B) : marked B w a b (a,b)=countSets B w a b := by
  classical
  unfold marked countSets
  calc
    (bestSets B w a b).sum (occurrence (a,b)) = (bestSets B w a b).sum (fun _ => 1) := by
      apply Finset.sum_congr rfl
      intro H hH
      simp [occurrence,forced_whole B w pos a b edge H hH]
    _ = _ := by simp

end SiteConsistency.DP
