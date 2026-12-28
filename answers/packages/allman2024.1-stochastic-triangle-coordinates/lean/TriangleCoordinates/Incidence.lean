module

public import TriangleCoordinates.IncidenceDefs
public import TriangleCoordinates.Descent

@[expose] public section
namespace TriangleCoordinates

noncomputable section

theorem ports_injective (o z : Coordinates) (h : ports o = ports z) : o = z := by
  simp only [ports,Coordinates.mk.injEq] at h
  rcases h with ⟨a,b,c,d,e,f⟩
  apply Coordinates.ext <;> linarith

theorem edge_scaling (p : Parameters) (v : Port → ℝ) :
    observe (multiply p v) = edgeScale (observe p) v := by
  apply Coordinates.ext <;> simp only [multiply,attach,core,leg,observe,edgeScale] <;> ring

theorem shared_factor {I E : Type} (w : Wiring I E) (owner : I → Port → E)
    (hw : incidence w owner) (i : I) (p q : I → Parameters)
    (h : ∀ j, j ≠ i → p j = q j) (t : Port) :
    ∃ z, (assemble w p).edge (owner i t) = leg (p i) t * z ∧
      (assemble w q).edge (owner i t) = leg (q i) t * z := by
  simp only [assemble,join]
  rcases hw.1 i t with hl|hr
  · rw [hl]
    cases hs : w.second (owner i t) with
    | none => exact ⟨1,rfl,rfl⟩
    | some j =>
      have hn := (hw.2.2 _ _ hs).2
      rw [hl] at hn
      dsimp only
      rw [h j.1 hn]
      exact ⟨_,rfl,rfl⟩
  · rw [hr]
    have hn : i ≠ (w.first (owner i t)).1 := (hw.2.2 _ _ hr).2
    rw [h _ hn.symm]
    exact ⟨_,mul_comm _ _,mul_comm _ _⟩

theorem other_edges {I E : Type} (w : Wiring I E) (owner : I → Port → E)
    (hw : incidence w owner) (i : I) (p q : I → Parameters)
    (h : ∀ j, j ≠ i → p j = q j) (e : E) (he : ∀ t, owner i t ≠ e) :
    (assemble w p).edge e = (assemble w q).edge e := by
  have h₁ : (w.first e).1 ≠ i := by
    intro hu
    apply he (w.first e).2
    rw [← hu]
    exact hw.2.1 e
  simp only [assemble,join,h _ h₁]
  cases hs : w.second e with
  | none => rfl
  | some t =>
    have ht : t.1 ≠ i := by
      intro hv
      apply he t.2
      rw [← hv]
      exact (hw.2.2 e t hs).1
    dsimp only
    rw [h t.1 ht]

theorem factors_of_site {I E Z : Type} (w : Wiring I E) (owner : I → Port → E)
    (hw : incidence w owner) (cf : Config I E → Z) (hf : singleSite owner cf) :
    factors w cf := by
  intro i p q h he
  apply hf i _ _ (fun j hj => congrArg core (h j hj)) (other_edges w owner hw i p q h)
  choose v hv hv' using shared_factor w owner hw i p q h
  rw [funext hv,funext hv']
  change ports (observe (multiply (p i) v)) = ports (observe (multiply (q i) v))
  rw [edge_scaling,edge_scaling,ports_injective _ _ he]

theorem network_search {I E Z Y : Type} [Fintype I] (w : Wiring I E) (owner : I → Port → E)
    (hw : incidence w owner) (cf : Config I E → Z) (hf : singleSite owner cf)
    (F : Z → Y) (z : Y) :
    (∃ p, stochasticNetwork p ∧ F (cf p) = z) ↔
      ∃ s, ∃ hs : ∃ r, accepts w s r, F (reduced w cf s hs) = z := by
  exact network_values w cf (factors_of_site w owner hw cf hf) F z

theorem network_optimum {I E Z : Type} [Fintype I] (w : Wiring I E)
    (owner : I → Port → E) (hw : incidence w owner) (cf : Config I E → Z)
    (hf : singleSite owner cf) (F : Z → ℝ) (p : Config I E) (hp : stochasticNetwork p)
    (s : Search I E) (hs : ∃ r, accepts w s r) (he : project w p = s) :
    (∀ q, stochasticNetwork q → F (cf q) ≤ F (cf p)) ↔
      ∀ t, ∀ ht : ∃ r, accepts w t r, F (reduced w cf t ht) ≤ F (reduced w cf s hs) := by
  have h := factors_of_site w owner hw cf hf
  rw [reduced_value w cf h p hp s hs he]
  constructor
  · intro hmax t ht
    exact hmax _ (decode_valid w _ _ (Classical.choose_spec ht))
  · intro hmax q hq
    have ht := (network_image w (project w q)).mp ⟨q,hq,rfl⟩
    rw [reduced_value w cf h q hq _ ht rfl]
    exact hmax _ ht

end

end TriangleCoordinates
