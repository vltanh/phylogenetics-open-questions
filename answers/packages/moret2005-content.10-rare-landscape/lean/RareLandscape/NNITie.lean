module

public import RareLandscape.NNI
public import RareLandscape.Maximum
public import RareLandscape.Min

@[expose] public noncomputable section

open RareLandscape Finset Filter
open scoped Topology

namespace RareLandscapeProof

variable {S X V : Type*} [DecidableEq V]

variable {T U : Tree X V} {a b x y : V}

variable [Fintype V] [Fintype X] [Fintype S] [DecidableEq S] [DecidableEq X]

lemma nni_critical (P : Truth S X V) (F : Fit S P.pi) (T1 T2 : Tree X V)
    (a b : V) (hab : NNIChoices P.topology T1 T2 a b) :
    ∀ y ∈ SinglePatterns P, MinCount T1 F.Q y = MinCount T2 F.Q y ∧
      ∀ T, T = T1 ∨ T = T2 → ∀ η : V → S, LeafMatch T y η →
        HistCount T F.Q η = MinCount T F.Q y → η a = η b := by
  classical
  intro y hy
  obtain ⟨e,he,g,h,_,rfl⟩ := weight_edge P y hy
  let side := fun x => decide (IsBelow P.topology e.2 x)
  have heq : EdgePattern P.topology e g h = (fun x => if side x then h else g) := by
    funext x
    simp [side,EdgePattern]
  rw [heq]
  obtain ⟨heq,hforced⟩ := nni_binary _ _ _ _ _ hab e he
  change CutCost T1 side = CutCost T2 side at heq
  refine ⟨by rw [min_two P F T1,min_two P F T2,heq],?_⟩
  intro T hT η hη hm
  obtain ⟨⟨f,hf,hund⟩,hmin⟩ := hforced T hT
  have hσ (σ) (hσ : LeafMatch T side σ) (hs : numFlips T σ = CutCost T side) : σ f.1 = σ f.2 := by
    have eq := hmin σ hσ hs
    rcases hund with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rw [h₁,h₂]
    · exact eq
    · exact eq.symm
  have hu := forced_flat P F T side g h f hf hσ η hη hm
  rcases hund with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rw [h₁,h₂] at hu
  · exact hu
  · exact hu.symm

omit [Fintype V] [Fintype X] [DecidableEq X] in
lemma nniSymm {T T1 T2 : Tree X V} (hab : NNIChoices T T1 T2 a b) :
    NNIChoices T T2 T1 a b := by
  obtain ⟨p,q,r,s,hd,ha,hp,hq,hr,hs,h₁,h₂⟩ := hab
  refine ⟨p,q,s,r,?_,ha,hp,hq,hs,hr,h₂,h₁⟩
  simp at hd ⊢
  grind

lemma nni_scores_subset (P : Truth S X V) (F : Fit S P.pi) (T1 T2 : Tree X V)
    (a b : V) (hab : NNIChoices P.topology T1 T2 a b) :
    {r | ∃ z, NonnegTimes T1 z ∧
      (∀ y ∈ SinglePatterns P, 0 < LeadingPoly T1 P.pi F.Q z y) ∧ r = CoeffScore P F T1 z} ⊆
    {r | ∃ z, NonnegTimes T2 z ∧
      (∀ y ∈ SinglePatterns P, 0 < LeadingPoly T2 P.pi F.Q z y) ∧ r = CoeffScore P F T2 z} := by
  rintro r ⟨z,hz,hp,rfl⟩
  obtain ⟨w,hw,hl,hpoly⟩ := nni_poly P F T1 T2 a b hab (nni_critical P F T1 T2 a b hab) z hz
  refine ⟨w,hw,fun y hy => by rw [← hpoly y hy]; exact hp y hy, ?_⟩
  rw [CoeffScore,CoeffScore,hl]
  congr 1
  apply sum_congr rfl
  intro y hy
  rw [hpoly y hy]

lemma nni_measures (P : Truth S X V) (F : Fit S P.pi) (T1 T2 : Tree X V)
    (a b : V) (hab : NNIChoices P.topology T1 T2 a b) :
    K P F T1 = K P F T2 ∧ CoeffMax P F T1 = CoeffMax P F T2 := by
  constructor
  · apply sum_congr rfl
    intro y hy
    rw [(nni_critical P F T1 T2 a b hab y hy).1]
  · unfold CoeffMax
    exact congrArg sSup (Set.Subset.antisymm (nni_scores_subset P F _ _ _ _ hab)
      (nni_scores_subset P F _ _ _ _ (nniSymm hab)))

lemma nni_center_zero (P : Truth S X V) (F : Fit S P.pi) (T1 T2 : Tree X V)
    (a b : V) (hab : NNIChoices P.topology T1 T2 a b)
    (T : Tree X V) (hT : T = T1 ∨ T = T2) (e : V × V) (he : e ∈ T.arcs)
    (ha : Undirected a b e.1 e.2) (hp : 0 < ExitRate P.pi F.Q) (z : Times V)
    (hz : Maximizer P F T z) : z e = 0 := by
  classical
  let w : Times V := fun f => if f = e then 0 else z f
  have hw : NonnegTimes T w := by
    intro f hf
    unfold w
    split
    · exact le_rfl
    · exact hz.1.1 f hf
  have heq (y) (hy : y ∈ SinglePatterns P) :
      LeadingPoly T P.pi F.Q w y = LeadingPoly T P.pi F.Q z y := by
    unfold LeadingPoly
    apply sum_congr rfl
    intro η hη
    obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hη
    have hab' := (nni_critical P F T1 T2 a b hab y hy).2 T hT η h₁ h₂
    have hηe : η e.1 = η e.2 := by
      rcases ha with ⟨h₃,h₄⟩|⟨h₃,h₄⟩ <;> rw [h₃,h₄]
      · exact hab'
      · exact hab'.symm
    congr 1
    apply prod_congr rfl
    intro f _
    by_cases h : f = e
    · simp [h,hηe,jump_zero]
    · simp [w,h]
  have score := hz.2 w ⟨hw,fun y hy => by rw [heq y hy]; exact hz.1.2 y hy⟩
  have hs : (∑ y ∈ SinglePatterns P, Weight P y * Real.log (LeadingPoly T P.pi F.Q w y)) =
      ∑ y ∈ SinglePatterns P, Weight P y * Real.log (LeadingPoly T P.pi F.Q z y) := by
    apply sum_congr rfl
    intro y hy
    rw [heq y hy]
  have hl : Length T z = Length T w + z e := by
    rw [Length,Length,← sum_erase_add _ z he,← sum_erase_add _ w he]
    have he' : w e = 0 := by simp [w]
    rw [he',add_zero]
    congr 1
    apply sum_congr rfl
    intro f hf
    simp [w,(mem_erase.mp hf).1]
  rw [CoeffScore,CoeffScore,hs,hl] at score
  apply le_antisymm _ (hz.1.1 e he)
  by_contra! h
  nlinarith [mul_pos hp h]

end RareLandscapeProof
