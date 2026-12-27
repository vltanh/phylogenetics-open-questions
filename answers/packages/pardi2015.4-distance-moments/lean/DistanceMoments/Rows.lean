module

public import DistanceMoments.Betweenness
public import DistanceMoments.Matching

set_option autoImplicit false

@[expose] public section

namespace DistanceMoments
noncomputable section
open Finset

variable {X V E H : Type} {N M : Cactus X V E H} {a b c d x y z w : V}
    {e f k : E} {h j : H} {u v : Bool} {es fs : List E} {vs : List V}
    {P T : E → Prop} {U W : V → Prop} {s : Switch H} {α β γ δ : X}
variable [Fintype E] [DecidableEq E] {L R : E → ℝ}
    {F G : Switch H → X × X → List E}


def Cactus.row (N : Cactus X V E H) (L : E → ℝ) (h : H) (α β : X) :=
  N.delta L h (N.leaf α) (N.leaf β)

lemma Cactus.valid.hub_row (n : N.valid) (a : N.attached h x α) (l : ∀ e, 0 < L e) :
    x = N.hybrid h ↔ ∃ β γ, N.row L h α β ≠ 0 ∧ N.row L h α γ ≠ 0 ∧
      N.row L h α β ≠ N.row L h α γ := by
  constructor
  · rintro rfl
    obtain ⟨y,k,b,_,u⟩ := n.witness_offset h l (N.hybrid h)
    obtain ⟨z,m,c,d,v⟩ := n.witness_offset h l y
    obtain ⟨β,j⟩ := n.attachment k
    obtain ⟨γ,r⟩ := n.attachment m
    refine ⟨β,γ,?_⟩
    simp only [row,n.eval_delta a j,n.eval_delta a r]
    exact ⟨u,v,n.distinct_value ⟨k,b⟩ ⟨m,c⟩ l d.symm⟩
  rintro ⟨β,γ,b,c,d⟩
  by_contra t
  obtain ⟨y,j⟩ := n.pick_port h β
  obtain ⟨z,r⟩ := n.pick_port h γ
  simp only [row,n.eval_delta a j,n.eval_delta a r] at b c d
  have i : y = N.hybrid h := by_contra fun w => b (n.delta_zero a.1 j.1 t w L)
  have k : z = N.hybrid h := by_contra fun w => c (n.delta_zero a.1 r.1 t w L)
  exact d (by rw [i,k])

lemma Cactus.valid.rows (n : N.valid) (a : N.attached h x α) (b : N.attached h y β)
    (l : ∀ e, 0 < L e) :
    N.row L h α = N.row L h β ↔ x = y := by
  constructor
  · intro i
    have k : x = N.hybrid h ↔ y = N.hybrid h := by rw [n.hub_row a l,n.hub_row b l,i]
    by_cases v : x = N.hybrid h
    · exact v.trans (k.mp v).symm
    obtain ⟨γ,u⟩ := n.attachment (n.hub h)
    have p := congrFun i γ
    rw [row,row,n.eval_delta a u,n.eval_delta b u,N.delta_swap L h x,N.delta_swap L h y] at p
    exact by_contra fun d => n.distinct_value ⟨a.1,v⟩ ⟨b.1,k.not.mp v⟩ l d p
  rintro rfl
  funext γ
  obtain ⟨z,k⟩ := n.pick_port h γ
  rw [row,row,n.eval_delta a k,n.eval_delta b k]

end
end DistanceMoments
