module

public import GallConsensus.Optimal
public import GallConsensus.Sound

@[expose] public noncomputable section

namespace GallConsensus
open Finset

private lemma table_score (X : GroupSet) (C : Penalty) (x : ℕ) (t : Plan)
    (v : GroupSet → View)
    (h : ∀ Q ∈ X.powersetCard 4, views Q (firstPlace X x) t = [v Q]) :
    planScore X C (firstPlace X x) t = ∑ Q ∈ X.powersetCard 4, C Q (v Q) := by
  unfold planScore
  refine sum_congr rfl fun Q hQ => ?_
  simp [viewScore,h Q hQ]

theorem joint_consensus (X : GroupSet) (C : Penalty) (hx : X.Nonempty) :
    ∃ (x : ℕ) (t : Plan) (v : GroupSet → View), winner X C x t ∧
      (∀ Q ∈ X.powersetCard 4, views Q (firstPlace X x) t = [v Q] ∧ wellFormed Q (v Q)) ∧
      (∑ Q ∈ X.powersetCard 4, C Q (v Q)) = consensusValue X C hx ∧
      ∀ y ∈ X, ∀ u, Permitted (firstPlace X y) u → ∀ w : GroupSet → View,
        (∀ Q ∈ X.powersetCard 4, views Q (firstPlace X y) u = [w Q]) →
          (∑ Q ∈ X.powersetCard 4, C Q (v Q)) ≤ ∑ Q ∈ X.powersetCard 4, C Q (w Q) := by
  obtain ⟨x,hx',t,ht,he,hb⟩ := exact_consensus X C hx
  let v := fun Q => (views Q (firstPlace X x) t).headD (View.split ∅)
  have hv : ∀ Q ∈ X.powersetCard 4,
      views Q (firstPlace X x) t = [v Q] ∧ wellFormed Q (v Q) := by
    intro Q h
    obtain ⟨a,ha,hg⟩ := decoded_quartet X x t ht Q h
    simpa [v,ha] using hg
  have hc := table_score X C x t v fun Q h => (hv Q h).1
  refine ⟨x,t,v,⟨hx',ht,hb⟩,hv,hc.symm.trans he,?_⟩
  intro y hy u hu w hw
  rw [← hc, ← table_score X C y u w hw]
  exact hb y hy u hu

end GallConsensus
