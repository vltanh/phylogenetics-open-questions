module
public import SiteConsistency.DPMarked
@[expose] public noncomputable section
namespace SiteConsistency.DP

theorem available_empty (B : Finset Span) (ok : ∀ e∈B,valid e) (a b : Nat)
    (empty : b<a) : available B a b=∅ := by
  classical
  ext e
  simp only [available,Finset.mem_filter,Finset.notMem_empty,iff_false]
  rintro ⟨he,lo,hi⟩
  have good := ok e he
  unfold valid at good
  omega

theorem marked_empty (B : Finset Span) (w : Span → Nat) (ok : ∀ e∈B,valid e)
    (a b : Nat) (empty : b<a) (e : Span) : marked B w a b e=0 := by
  classical
  have no := available_empty B ok a b empty
  simp [marked,occurrence,bestSets,optimum,feasible,no,laminar,score]

theorem contexts_exact (B : Finset Span) (w : Span → Nat) (ok : ∀ e∈B,valid e)
    (pos : ∀ e∈B,0<w e) (mark : Span) (edge : mark∈B) (fuel a b : Nat)
    (depth : b+1-a≤fuel) :
    marked B w a b mark=contexts B w mark fuel a b*countSets B w mark.1 mark.2 := by
  classical
  induction fuel generalizing a b with
  | zero =>
    have empty : b<a := by omega
    rw [marked_empty B w ok a b empty]
    simp [contexts,show ¬a≤b by omega]
  | succ fuel ih =>
    by_cases empty : b<a
    · rw [marked_empty B w ok a b empty]
      simp [contexts,empty]
    · have nonempty : a≤b := by omega
      by_cases same : (a,b)=mark
      · subst mark
        rw [marked_whole B w pos a b edge]
        simp [contexts,empty]
      · rw [marked_rec B w ok pos a b nonempty mark (Ne.symm same)]
        simp only [contexts,ite_eq_right empty,ite_eq_right same]
        rw [Nat.add_mul,Finset.sum_mul]
        congr 1
        · split_ifs
          · exact ih (a+1) b (by omega)
          · simp
        · apply Finset.sum_congr rfl
          intro k hk
          split_ifs
          · have kb := ends_bounds ok hk
            rw [ih a k (by omega),ih (k+1) b (by omega)]
            ring
          · simp

theorem marginal (B : Finset Span) (w : Span → Nat) (ok : ∀ e∈B,valid e)
    (pos : ∀ e∈B,0<w e) (a b : Nat) (hab : a≤b) (e : Span) (mem : e∈available B a b) :
    ((bestSets B w a b).filter (fun H => e∈H)).card=
      contexts B w e (b-a+1) a b*countSets B w e.1 e.2 := by
  rw [← marked_card]
  exact contexts_exact B w ok pos e (Finset.mem_filter.mp mem).1 (b-a+1) a b (by omega)

end SiteConsistency.DP
