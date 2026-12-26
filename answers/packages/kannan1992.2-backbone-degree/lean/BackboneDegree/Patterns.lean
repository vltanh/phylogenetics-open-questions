module
public import BackboneDegree.Potential
@[expose] public noncomputable section
namespace BackboneDegree
open Finset Shape
open scoped Classical
variable {n k r : ℕ} {C : Fin k → Fin n → Fin r} {s : Finset (Fin n)}
variable {L : Finset (Finset (Fin n))} {D : Finset (Fin n)}

def broken (q : ↥D × ↥D × ↥D × ↥D) (s : Finset (Fin n)) : Prop :=
  q.1.val ∈ s ∧ q.2.1.val ∉ s ∧ q.2.2.1.val ∈ s ∧ q.2.2.2.val ∉ s

theorem detect (hd : spans L D) (hs : s ∈ L) (hc : ¬Allowed C s) :
    ∃ q : ↥D × ↥D × ↥D × ↥D, broken q s ∧
      ∃ j, ∀ t ∈ L, broken q t → 1 < (crosses (C j) t).card := by
  have bad : ∃ j, 1 < (crosses (C j) s).card := by
    by_contra! h
    exact hc h
  obtain ⟨j,hj⟩ := bad
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp hj
  obtain ⟨x,hx,y,hy,ex,ey⟩ := mem_cross.mp ha
  obtain ⟨w,hw,z,hz,ew,ez⟩ := mem_cross.mp hb
  obtain ⟨i,hi,ei⟩ := hd x
  obtain ⟨u,hu,eu⟩ := hd y
  obtain ⟨v,hv,ev⟩ := hd w
  obtain ⟨l,hl,el⟩ := hd z
  refine ⟨(⟨i,hi⟩,⟨u,hu⟩,⟨v,hv⟩,⟨l,hl⟩),⟨(ei s hs).mp hx,mt (eu s hs).mpr hy,
    (ev s hs).mp hw,mt (el s hs).mpr hz⟩,j,?_⟩
  intro t ht h
  exact one_lt_card.mpr ⟨a,mem_cross.mpr ⟨x,(ei t ht).mpr h.1,y,mt (eu t ht).mp h.2.1,ex,ey⟩,
    b,mem_cross.mpr ⟨w,(ev t ht).mpr h.2.2.1,z,mt (el t ht).mp h.2.2.2,ew,ez⟩,ne⟩

theorem by_patterns (C : Fin k → Fin n → Fin r) (hd : spans L D) :
    ∃ J : Finset (Fin k), J.card ≤ D.card^4 ∧ ∀ s ∈ L, permits C J s → Allowed C s := by
  let B := (univ : Finset (↥D × ↥D × ↥D × ↥D)).filter
    (fun q => ∃ j, ∀ t ∈ L, broken q t → 1 < (crosses (C j) t).card)
  have h (q : ↥B) := (mem_filter.mp q.property).2
  choose f hf using h
  refine ⟨B.attach.image f,card_image_le.trans ?_,?_⟩
  · rw [card_attach]
    apply (card_le_univ B).trans
    simp only [Fintype.card_prod,Fintype.card_coe]
    exact le_of_eq (by ring)
  intro s hs hp
  by_contra hc
  obtain ⟨q,hq,x⟩ := detect hd hs hc
  let z : ↥B := ⟨q,mem_filter.mpr ⟨mem_univ _,x⟩⟩
  exact Nat.not_le.mpr (hf z s hs hq) (hp _ (mem_image_of_mem _ (mem_attach _ _)))

end BackboneDegree
