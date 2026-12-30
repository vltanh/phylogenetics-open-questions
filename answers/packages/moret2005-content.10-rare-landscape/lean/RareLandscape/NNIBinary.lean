module

public import RareLandscape.NNIUpper

@[expose] public noncomputable section

open RareLandscape Finset Filter
open scoped Topology

namespace RareLandscapeProof

variable {S X V : Type*} [DecidableEq V]

variable {T U : Tree X V} {a b x y : V}

lemma switch_exists {W : Tree X V} (h : NNIChoices T U W a b) :
    (∃ x y, Switch T U a b x y) ∧ ∃ x y, Switch T W a b x y := by
  obtain ⟨p,q,r,s,hd,ha,_,hq,hr,hs,h₁,h₂⟩ := h
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or] at hd
  refine ⟨⟨q,r,?_,ha,hq,hr,h₁⟩,⟨q,s,?_,ha,hq,hs,h₂⟩⟩ <;> simp <;> tauto

lemma cut_attained (T : Tree X V) (side : X → Bool) (h : ∃ η, LeafMatch T side η) :
    ∃ η, LeafMatch T side η ∧ numFlips T η = CutCost T side := by
  obtain ⟨η,hη⟩ := h
  let s := {v | ∃ σ : V → Bool, LeafMatch T side σ ∧ v = numFlips T σ}
  have hs : s.Nonempty := ⟨_,η,hη,rfl⟩
  obtain ⟨σ,hσ,heq⟩ := Nat.sInf_mem hs
  exact ⟨σ,hσ,heq.symm⟩

lemma cost_bound (T : Tree X V) (side : X → Bool) (η : V → Bool)
    (hη : LeafMatch T side η) : CutCost T side ≤ numFlips T η :=
  Nat.sInf_le ⟨η,hη,rfl⟩

lemma switch_cut [Fintype V] (h : Switch T U a b x y) (side : X → Bool) (C : V → Bool)
    (hc : LeafMatch T side C) (hs : numFlips T C = 1) :
    CutCost U side = (if C a = C b then 1 else 2) ∧
    (∃ f ∈ U.arcs, Undirected a b f.1 f.2) ∧
    ∀ η : V → Bool, LeafMatch U side η → numFlips U η = CutCost U side → η a = η b := by
  have he : LeafMatch U side C := fun i => by rw [← h.swap.1];exact hc i
  have hl (η : V → Bool) (hη : LeafMatch U side η) : ∀ i, η (U.leaf i) = C (U.leaf i) :=
    fun i => (hη i).trans (he i).symm
  have hab : ∃ f ∈ U.arcs, Undirected a b f.1 f.2 := by
    rcases arc_adj U (switch_ab h) with g | g
    · exact ⟨(a,b),g,Or.inl ⟨rfl,rfl⟩⟩
    · exact ⟨(b,a),g,Or.inr ⟨rfl,rfl⟩⟩
  obtain ⟨σ,hσ,hσ'⟩ := cut_attained U side ⟨_,he⟩
  by_cases eq : C a = C b
  · have hC : numFlips U C = 1 := (same_flips h C eq).trans hs
    have small := (cost_bound U side C he).trans hC.le
    have same (η : V → Bool) (hη : LeafMatch U side η) (minη : numFlips U η = CutCost U side) :
        η = C := low_equal U η C (hl η hη) (minη.le.trans small) hC.le
    rw [ite_eq_left eq]
    refine ⟨hσ'.symm.trans ((congrArg (numFlips U) (same σ hσ hσ')).trans hC),hab,?_⟩
    intro η hη hmin
    rwa [same η hη hmin]
  have hF : flipEdges T C = {s(a,b)} := by
    obtain ⟨f,hf⟩ := card_eq_one.mp ((flip_card _ _).trans hs)
    have hm := (mem_flip T C a b).mpr ⟨h.ab,eq⟩
    rw [hf,mem_singleton] at hm
    rw [hf,hm]
  obtain ⟨ξ,hξ,hξ'⟩ := central_candidate h C hF
  have ht : CutCost U side ≤ 2 :=
    (cost_bound U side ξ (fun i => (hξ i).trans (he i))).trans hξ'
  have same (η : V → Bool) (hη : LeafMatch U side η) (minη : numFlips U η = CutCost U side) :
      η a = η b := central_equal h C η hF (hl η hη) (minη.le.trans ht)
  refine ⟨?_,hab,same⟩
  rw [ite_eq_right eq]
  by_contra hn
  have hσab := same σ hσ hσ'
  have hT : numFlips T σ ≤ 1 := by rw [← same_flips h σ hσab,hσ'];omega
  have hσC : σ = C := low_equal T σ C (fun i => by rw [h.swap.1];exact hl σ hσ i) hT hs.le
  exact eq (hσC ▸ hσab)

open Classical in
lemma nni_binary [Fintype V] (src T1 T2 : Tree X V) (a b : V) (hab : NNIChoices src T1 T2 a b)
    (e : V × V) (he : e ∈ src.arcs) :
    let side := fun x => decide (IsBelow src e.2 x)
    CutCost T1 side = CutCost T2 side ∧
    ∀ T, T = T1 ∨ T = T2 →
      (∃ f ∈ T.arcs, Undirected a b f.1 f.2) ∧
      ∀ η : V → Bool, LeafMatch T side η →
        (∑ f ∈ T.arcs, if η f.1 = η f.2 then 0 else 1) = CutCost T side → η a = η b := by
  intro side
  obtain ⟨⟨x,y,h⟩,⟨z,w,g⟩⟩ := switch_exists hab
  obtain ⟨C,_,ha,hb,hc,hx⟩ := edge_coloring src e he
  have hm : LeafMatch src side C := by
    intro v
    simp [side,← hx v]
  have hs : numFlips src C = 1 := by
    rw [← flip_card,true_flip src e he C ha hb hc,card_singleton]
  have h₁ := switch_cut h side C hm hs
  have h₂ := switch_cut g side C hm hs
  refine ⟨h₁.1.trans h₂.1.symm,?_⟩
  rintro T (rfl|rfl)
  · exact h₁.2
  · exact h₂.2

end RareLandscapeProof
