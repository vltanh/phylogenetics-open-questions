module

public import GTRQuarnets.Junction
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace GTRQuarnets

variable {X Y Ω : Type} [Fintype X] [Fintype Ω] {d : ℕ}
  {pi : X → ℝ} {phi : Mode d → X → ℝ}

namespace Population

variable (S : Population X Y Ω)

variable {S}

theorem marginal_unique {a : Y} {rho : X → ℝ}
    (h : S.marginal a pi) (g : S.marginal a rho) : pi = rho := by
  classical
  funext x
  let f := fun z => if x = z then (1 : ℝ) else 0
  simpa [f, mul_ite] using (h f).symm.trans (g f)

theorem pair_unique {a b : Y} {U V : X → X → ℝ} (pos : ∀ x, 0 < pi x)
    (h : S.fromPair pi a b U) (g : S.fromPair pi a b V) : U = V := by
  classical
  funext x y
  let f := fun z => if x = z then (1 : ℝ) else 0
  let e := fun z => if y = z then (1 : ℝ) else 0
  apply mul_left_cancel₀ (pos x).ne'
  simpa [f, e, act, mul_ite, ite_mul] using (h f e).symm.trans (g f e)

theorem pair_coefficient (h : stationaryBasis pi phi) {a b : Y} (q : Arm d)
    (g : S.fromPair pi a b (kernel pi phi q.val)) (i : Mode d) :
    S.pair phi i a b = q.val i := by
  have eq := g (phi i) (phi i)
  rw [pair, eq]
  simp only [act_mode h]
  have hh := h.2.2.2.1 i i
  simp only [ite_true] at hh
  calc
    _ = q.val i * ∑ x, pi x * phi i x * phi i x := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = q.val i := by rw [hh, mul_one]

theorem tri_moments {a b c : Y} {P : Law3 X} (phi : Mode d → X → ℝ)
    (g : S.fromTri a b c P) : S.tri phi a b c = moments3 phi P := by
  funext i j k
  exact g (phi i) (phi j) (phi k)

theorem four_moments {a b c e : Y} {P : Law4 X} (phi : Mode d → X → ℝ)
    (g : S.fromFour a b c e P) : S.four phi a b c e = moments4 phi P := by
  funext i j k l
  exact g (phi i) (phi j) (phi k) (phi l)

variable {K : Family X} {r : Channels d} (h : stationaryBasis pi phi)
  (ke : ∀ t, K t = kernel pi phi (r.edge t).val)

include h ke

theorem model_three {a b c : Y} {visible : Prop} (g : S.prunedThree pi K a b c visible) :
    TripleModel (productMoment pi phi) (S.tri phi a b c) visible := by
  obtain ⟨u,v,z,j,e,obs⟩ := g
  rw [tri_moments phi obs, e]
  exact Junction.local_model h ke u v z j

theorem model_four {a b c e : Y} (g : S.prunedFour pi K a b c e) :
    S.splitModel pi phi a b c e := by
  obtain ⟨u,v,w,z,path,j,k,L,R,root,el,er,obs⟩ := g
  apply S.from_port_laws a b c e (j.port r) (k.port r) _ (path.arm r)
    (j.tail r u) (j.other r v) (k.tail r w) (k.other r z) (path.strict r) L R
  · rw [el]
    exact j.as_port h ke u v
  · rw [er]
    exact k.as_port h ke w z
  · rw [four_moments phi obs, path.spectrum ke]
  · simpa [Port.compatible, Junction.incoming_port] using root

end Population

end GTRQuarnets
