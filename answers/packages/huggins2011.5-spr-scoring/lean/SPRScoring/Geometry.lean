module
public import SPRScoring.Potential
@[expose] public noncomputable section

namespace SPRScoring
open scoped Classical
open SimpleGraph Finset

theorem graftGeometry {P B : Type} [Fintype P] [Fintype B]
    (H : SimpleGraph P) (G : SimpleGraph B) (hH : H.IsTree) (hG : G.IsTree)
    (s : P) (u v : B) (he : G.Adj u v) (x y : P) (j k : B) :
    (graft H G s u v).dist (leftV x) (leftV y) = H.dist x y ∧
    (graft H G s u v).dist (rightV j) (rightV k) =
      G.dist j k + (if crosses G u v j k then 1 else 0) ∧
    (graft H G s u v).dist (leftV x) (rightV j) = H.dist x s + 1 + hdist G u v j := by
  have z (i : B) : adjusted G u v i i = 0 := by
    have no : ¬crosses G u v i i := by rw [cross_iff];unfold through;rw [dist_self];omega
    simp [adjusted,no]
  refine ⟨exact_dist (x := leftV x) (y := leftV y) (left_potential H G s x u v) dist_self rfl
    (lift_left hH.connected G s x y u v),?_,?_⟩
  · exact exact_dist (x := rightV j) (y := rightV k) (right_potential hH.connected hG he s j) (z j) rfl
      (lift_cross hG.connected he H s j k)
  rw [dist_comm,dist_comm (u := x) (v := s)]
  apply exact_dist (x := rightV j) (y := leftV x) (right_potential hH.connected hG he s j) (z j) rfl
  obtain ⟨a,i⟩ := lift_middle hG.connected he H s j
  obtain ⟨b,l⟩ := lift_left hH.connected G s s x u v
  exact ⟨a.reverse.append (.cons middle_left b),by
    rw [Walk.length_append,Walk.length_reverse,Walk.length_cons,i,l];simp only [height,leftV];omega⟩

theorem subdivisionCharge (W A d : ℝ) :
    W*(d+1)^2 - 2*A*(d+1) - (W*d^2 - 2*A*d) = W*(2*d+1)-2*A := by
  ring

theorem crossMoment {p : ℕ} (W h : ℝ) (a A : Fin p → ℝ) :
    (∑ x, (W*(a x+h)^2-2*A x*(a x+h))) =
    (∑ x, (W*(a x)^2-2*A x*a x)) + (p : ℝ)*W*h^2 +
    2*h*(∑ x, (W*a x-A x)) := by
  have eq (x : Fin p) : W*(a x+h)^2-2*A x*(a x+h) =
      (W*(a x)^2-2*A x*a x) + W*h^2 + 2*h*(W*a x-A x) := by ring
  simp_rw [eq,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

end SPRScoring
