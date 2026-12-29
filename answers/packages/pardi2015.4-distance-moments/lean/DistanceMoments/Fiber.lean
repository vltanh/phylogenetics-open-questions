module

public import DistanceMoments.RecoverBridges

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
variable [Fintype H]

variable {p q : H → ℝ} {Z T₀ : Switch H → Metric X}

omit [Fintype E] [DecidableEq E] in
lemma expect_equiv (w : Switch H ≃ Switch H) (v : ∀ s, weight p s = weight q (w s))
    (f g : Switch H → ℝ) (l : ∀ s, f s = g (w s)) :
    expect p f = expect q g := by
  classical
  exact Fintype.sum_equiv w _ _ (fun s => by rw [v,l])

omit [Fintype E] [DecidableEq E] in
lemma moments_equiv (w : Switch H ≃ Switch H) (v : ∀ s, weight p s = weight q (w s))
    (d : ∀ s, Z s = T₀ (w s)) :
    mean p Z = mean q T₀ ∧ ∀ Q, moments p Z Q = moments q T₀ Q := by
  have l : mean p Z = mean q T₀ :=
    funext fun xy => expect_equiv w v _ _ (fun s => congrFun (d s) xy)
  refine ⟨l,fun Q => ?_⟩
  unfold moments
  dsimp only
  rw [l]
  congr 1
  · exact expect_equiv w v _ _ (fun s => by rw [d])
  · exact expect_equiv w v _ _ (fun s => by rw [d])
  · exact expect_equiv w v _ _ (fun s => by rw [d])
  exact funext fun xy => expect_equiv w v _ _ (fun s => by rw [d])

lemma Cactus.SameSkeleton.coupled (r : N.SameSkeleton M) (n : N.valid)
    (u : N.DisplayPaths F) (v : M.DisplayPaths G) (a : N.SameHybridParameters M p q)
    (t : ∃ s : H → ℝ, ∀ e, R e = L e + N.Transfer s e) :
    ∃ w : Switch H ≃ Switch H, (∀ s, weight p s = weight q (w s)) ∧
      ∀ s, displayMetric L F s = displayMetric R G (w s) := by
  obtain ⟨w,i,j⟩ := a.recode
  obtain ⟨s,d⟩ := t
  have k : R = L + N.Transfer s := funext d
  refine ⟨w,j,fun z => funext fun xy => ?_⟩
  rw [← r.equal_paths n u v (i z),k,metric_add,n.no_cost u,add_zero]

lemma Cactus.SameSkeleton.fiber (r : N.SameSkeleton M) (n : N.valid) (m : M.valid)
    (u : N.DisplayPaths F) (v : M.DisplayPaths G) (l : ∀ e, 0 < L e) (o : ∀ e, 0 < R e)
    (hp : Interior p) (hq : Interior q)
    (a : mean p (displayMetric L F) = mean q (displayMetric R G))
    (z : ∀ Q, moments p (displayMetric L F) Q = moments q (displayMetric R G) Q) :
    N.SameHybridParameters M p q ∧ ∃ s : H → ℝ, ∀ e, R e = L e + N.Transfer s e := by
  classical
  have c := r.identify n m l u v hp hq z
  have b (h) := (c h).hub r n m l
  have y : N.SameHybridParameters M p q :=
    ⟨funext b,funext (fun h => r.bridge n m (b h)),fun h => ((c h).orient r n m l o).1⟩
  obtain ⟨w,i,j⟩ := y.recode
  obtain ⟨t,D,d,k,g⟩ := n.subtract u c r m l o
  have h (α β : X) : N.bridgeLen D (N.leaf α) (N.leaf β) = 0 := by
    have e : mean p (displayMetric R F) (α,β) = mean q (displayMetric R G) (α,β) :=
      expect_equiv w j _ _ (fun s => r.equal_paths n u v (i s) R (α,β))
    rw [← a] at e
    simp only [mean,g,expect_add,expect_const] at e
    exact add_left_cancel (e.trans (add_zero _).symm)
  refine ⟨y,t,fun e => ?_⟩
  have x : D e = 0 := by
    by_cases f : N.treeEdge e
    · exact n.get_bridge h f
    unfold treeEdge at f
    push Not at f
    obtain ⟨j,u⟩ := f
    exact k j e u
  rw [d,Pi.add_apply,x,add_zero,Pi.add_apply]

/-- `thm:fiber` Positive lengths on a common skeleton are identified up to transfers. -/
theorem Proof.same_skeleton_length_fiber {X V E H : Type} [Fintype E] [DecidableEq E]
    [Fintype H] (N M : Cactus X V E H) (hN : N.valid) (hM : M.valid)
    (hs : N.SameSkeleton M) (lenN lenM : E → ℝ)
    (hposN : ∀ e, 0 < lenN e) (hposM : ∀ e, 0 < lenM e)
    (pathN pathM : Switch H → X × X → List E) (hn : N.DisplayPaths pathN)
    (hm : M.DisplayPaths pathM) (p q : H → ℝ) (hp : Interior p) (hq : Interior q) :
    (mean p (displayMetric lenN pathN) = mean q (displayMetric lenM pathM) ∧
      ∀ Q : Quartet X, moments p (displayMetric lenN pathN) Q =
        moments q (displayMetric lenM pathM) Q) ↔
      N.SameHybridParameters M p q ∧
        ∃ transfer : H → ℝ, ∀ e, lenM e = lenN e + N.Transfer transfer e := by
  constructor
  · exact fun a => hs.fiber hN hM hn hm hposN hposM hp hq a.1 a.2
  rintro ⟨a,b⟩
  obtain ⟨w,i,j⟩ := hs.coupled hN hn hm a b
  exact moments_equiv w i j

end
end DistanceMoments
