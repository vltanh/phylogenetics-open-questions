module

public import DistanceMoments.Calibration

set_option autoImplicit false

@[expose] public section

namespace DistanceMoments
noncomputable section
open Finset

variable {X V E H V' E' J : Type} {N : Cactus X V E H} {M : Cactus X V' E' J}
    {L : E → ℝ} {R : E' → ℝ} {p : H → ℝ} {q : J → ℝ}
    {x y z : V} {x' y' z' : V'} {h : H} {α β γ : X}
variable [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E']


namespace Wiring
variable (w : Wiring N M L R p q)

lemma reduced (a : w.port h x x') (b : w.port h y y') :
    N.reduced L p h x y = M.reduced R q (w.idx h) x' y' := by
  have z {v v'} (c : w.port h v v') (o : N.ordinary h v) :
      N.reduced L p h (N.hybrid h) v =
        M.reduced R q (w.idx h) (M.hybrid (w.idx h)) v' := by
    rw [w.n.reduced_hub o,w.m.reduced_hub (w.ord c o),w.offset c]
    rcases w.sign h with ⟨k,d⟩|⟨k,d⟩ <;> rw [k,d] <;> ring
  by_cases m : x = N.hybrid h
  · have t := (w.hub a).mp m
    rw [m,t]
    by_cases r : y = N.hybrid h
    · rw [r,(w.hub b).mp r,N.reduced_self,M.reduced_self]
    exact z b ⟨w.port_left b,r⟩
  have u : N.ordinary h x := ⟨w.port_left a,m⟩
  by_cases r : y = N.hybrid h
  · rw [r,(w.hub b).mp r,N.reduced_swap,M.reduced_swap]
    exact z a u
  have v : N.ordinary h y := ⟨w.port_left b,r⟩
  rw [w.n.reduced_ord u v w.l,w.m.reduced_ord (w.ord a u) (w.ord b v) w.r,w.span a b]

end Wiring

variable [Fintype H] {F : Switch H → X × X → List E}

variable {p : H → ℝ}

def Cactus.net (N : Cactus X V E H) (L : E → ℝ) (p : H → ℝ) (h : H) (α β : X) :=
  N.localLen L h false (N.leaf α) (N.leaf β) + p h * N.row L h α β -
    N.half L h * gap (N.zone (N.bridge h)) (N.leaf α) (N.leaf β)

lemma Cactus.valid.depreciate (n : N.valid) (u : N.DisplayPaths F) (L : E → ℝ) (p : H → ℝ)
    (α β : X) : N.dist L (N.leaf α) (N.leaf β) =
      mean p (displayMetric L F) (α,β) - ∑ h, N.net L p h α β := by
  rw [n.adjust,n.expected u]
  simp only [net,row,sum_sub_distrib]
  ring

omit [Fintype H] in
lemma Cactus.valid.net_value (n : N.valid) (u : N.DisplayPaths F) (L : E → ℝ) (p : H → ℝ)
    (a : N.attached h x α) (b : N.attached h y β) :
    N.net L p h α β = N.reduced L p h x y := by
  rw [net,row,n.exit_gap u a b,n.eval_local a b,n.eval_delta a b,reduced]

lemma Wiring.metric {T : Switch J → X × X → List E'} [Fintype J]
    (w : Wiring N M L R p q) (u : N.DisplayPaths F) (v : M.DisplayPaths T)
    (m : mean p (displayMetric L F) = mean q (displayMetric R T)) (α β : X) :
    N.dist L (N.leaf α) (N.leaf β) = M.dist R (M.leaf α) (M.leaf β) := by
  rw [w.n.depreciate u,w.m.depreciate v,m]
  refine congrArg (_ - ·) (Fintype.sum_equiv w.idx _ _ fun h => ?_)
  obtain ⟨x,a⟩ := w.n.pick_port h α
  obtain ⟨y,b⟩ := w.n.pick_port h β
  obtain ⟨x',c⟩ := w.m.pick_port (w.idx h) α
  obtain ⟨y',d⟩ := w.m.pick_port (w.idx h) β
  rw [w.n.net_value u L p a b,w.m.net_value v R q c d]
  exact w.reduced ⟨α,a,c⟩ ⟨β,b,d⟩

end
end DistanceMoments
