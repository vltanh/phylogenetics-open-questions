module

public import TriangleCoordinates.Network

@[expose] public section
namespace TriangleCoordinates

noncomputable section

theorem join_onto {I E : Type} (w : Wiring I E) (z : E → ℝ) :
    ∃ m : I → Port → ℝ, join w m = z := by
  classical
  let v (t : I × Port) := if h : ∃ e, w.first e = t then z (Classical.choose h) else 1
  have h₁ (e : E) : v (w.first e) = z e := by
    have h : ∃ f, w.first f = w.first e := ⟨e,rfl⟩
    simpa only [v,dite_eq_left h] using congrArg z (w.unique (Classical.choose_spec h))
  have h₂ (e : E) (t : I × Port) (ht : w.second e = some t) : v t = 1 := by
    have h : ¬∃ f, w.first f = t := by
      rintro ⟨f,rfl⟩
      exact w.disjoint e f ht
    simp only [v,dite_eq_right h]
  refine ⟨fun i t => v (i,t), ?_⟩
  funext e
  unfold join
  simp only [h₁]
  cases ht : w.second e with
  | none => exact mul_one _
  | some t => simp only [h₂ e t ht,mul_one]

theorem join_div {I E : Type} (w : Wiring I E) (m v : I → Port → ℝ) (e : E) :
    join w (fun i t => m i t / v i t) e = join w m e / join w v e := by
  unfold join
  cases w.second e <;> simp only [mul_one,div_mul_div_comm]

theorem represent {I E : Type} (w : Wiring I E) (p : Config I E)
    (hp : stochasticNetwork p) (m : I → Port → ℝ)
    (hm : join w m = (project w p).weight) :
    ∃ u : I → Parameters, assemble w u = p ∧
      ∀ i, observe (u i) = scaleObs ((project w p).shape i) (m i) := by
  let u (i : I) := attach (p.cycle i) (fun t => m i t / gain (p.cycle i) t)
  refine ⟨u,?_,fun i => scale_identity _ (hp.1 i) (m i)⟩
  apply Config.ext
  · rfl
  · funext e
    have hl : (fun i => leg (u i)) = fun i t => m i t / gain (p.cycle i) t := by
      funext i t
      cases t <;> rfl
    change join w (fun i => leg (u i)) e = p.edge e
    rw [hl, join_div, hm]
    exact mul_div_cancel_right₀ _ (capacity_pos w p.cycle hp.1 e).ne'

theorem replace_finite {I E Z : Type} (w : Wiring I E) (cf : Config I E → Z)
    (hf : factors w cf) (a : Finset I) (p q : I → Parameters)
    (he : ∀ i, observe (p i) = observe (q i)) (hs : ∀ i, i ∉ a → p i = q i) :
    cf (assemble w p) = cf (assemble w q) := by
  classical
  induction a using Finset.induction_on generalizing p with
  | empty =>
    have h : p = q := funext (fun i => hs i (by simp))
    rw [h]
  | @insert i a _ ih =>
    let u (j : I) := if j = i then q j else p j
    refine (hf i p u (fun j hj => by simp [u,hj]) ?_).trans (ih u ?_ ?_)
    · simp [u,he]
    · intro j
      by_cases hj : j = i <;> simp [u,hj,he]
    · intro j hj
      by_cases hji : j = i
      · simp [u,hji]
      · simpa [u,hji] using hs j (by simp [hj,hji])

theorem network_descent {I E Z : Type} [Fintype I] (w : Wiring I E)
    (cf : Config I E → Z) (hf : factors w cf) (p q : Config I E)
    (hp : stochasticNetwork p) (hq : stochasticNetwork q)
    (hs : project w p = project w q) : cf p = cf q := by
  obtain ⟨m,hm⟩ := join_onto w (project w p).weight
  obtain ⟨u,hu,hu'⟩ := represent w p hp m hm
  obtain ⟨v,hv,hv'⟩ := represent w q hq m (hs ▸ hm)
  rw [← hu,← hv]
  apply replace_finite w cf hf Finset.univ
  · intro i
    rw [hu',hv',hs]
  · simp

theorem reduced_value {I E Z : Type} [Fintype I] (w : Wiring I E)
    (cf : Config I E → Z) (hf : factors w cf) (p : Config I E)
    (hp : stochasticNetwork p) (s : Search I E)
    (hs : ∃ r, accepts w s r) (he : project w p = s) : cf p = reduced w cf s hs := by
  exact network_descent w cf hf p _ hp (decode_valid _ _ _ (Classical.choose_spec hs))
    (he.trans (project_decode _ _ _ (Classical.choose_spec hs)).symm)

theorem network_values {I E Z Y : Type} [Fintype I] (w : Wiring I E)
    (cf : Config I E → Z) (hf : factors w cf) (F : Z → Y) (z : Y) :
    (∃ p, stochasticNetwork p ∧ F (cf p) = z) ↔
      ∃ s, ∃ hs : ∃ r, accepts w s r, F (reduced w cf s hs) = z := by
  constructor
  · rintro ⟨p,hp,rfl⟩
    have hs := (network_image w (project w p)).mp ⟨p,hp,rfl⟩
    exact ⟨project w p,hs,congrArg F (reduced_value w cf hf p hp _ hs rfl).symm⟩
  · rintro ⟨s,hs,hz⟩
    exact ⟨_,decode_valid w _ _ (Classical.choose_spec hs),hz⟩

end

end TriangleCoordinates
