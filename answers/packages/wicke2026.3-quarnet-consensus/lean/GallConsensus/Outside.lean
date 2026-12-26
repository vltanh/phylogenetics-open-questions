module

public import GallConsensus.Support

@[expose] public noncomputable section

namespace GallConsensus
open Finset

variable {X Q : GroupSet} {C : Penalty} {s : Place} {o k : ℕ} {v : View} {t : Plan}

private lemma best_piece (X : GroupSet) (C : Penalty) (s : Place) :
    ∃ t, Permitted s t ∧ planScore X C s t = inside X C s ∧
      ∀ u, Permitted s u → inside X C s ≤ planScore X C s u := by
  obtain ⟨f,hf,he,hb⟩ := attain_piece X C (capacity s) s le_rfl
  exact ⟨f,hf,he,fun u hu => he.ge.trans (hb u hu)⟩

private lemma embed (h : Outside X C s o) (ht : Permitted s t)
    (hm : v ∈ views Q s t) :
    ∃ x ∈ X, ∃ u, Permitted (firstPlace X x) u ∧ v ∈ views Q (firstPlace X x) u ∧
      planScore X C (firstPlace X x) u = o + planScore X C s t := by
  induction h generalizing t with
  | @start x hx => exact ⟨x,hx,t,ht,hm,(zero_add _).symm⟩
  | @left s o B _ hb ih =>
    obtain ⟨r,hr,he,_⟩ := best_piece X C (follow s B)
    obtain ⟨x,hx,u,hu,hv,e⟩ := ih (.take hb ht hr) (by simp [views,hm])
    refine ⟨x,hx,u,hu,hv,?_⟩
    rw [e,score_take,he]
    omega
  | @right s o B _ hb ih =>
    obtain ⟨f,hf,he,_⟩ := best_piece X C (.cluster B)
    obtain ⟨x,hx,u,hu,hv,e⟩ := ih (.take hb hf ht) (by simp [views,hm])
    refine ⟨x,hx,u,hu,hv,?_⟩
    rw [e,score_take,he]
    omega

private lemma descend (ht : Permitted s t) (hm : v ∈ views Q s t)
    (h : Outside X C s o) (hb : o + planScore X C s t ≤ k) :
    viaCharge X C Q v k := by
  induction ht generalizing o with
  | stop => simp [views] at hm
  | @take s B f r he hf hr ihf ihr =>
    obtain ⟨_,_,_,lf⟩ := best_piece X C (.cluster B)
    obtain ⟨_,_,_,lr⟩ := best_piece X C (follow s B)
    have h₁ := lf f hf
    have h₂ := lr r hr
    rw [score_take] at hb
    simp only [views,List.mem_append] at hm
    rcases hm with (a|a)|a
    · exact ⟨s,o,B,h,he,a,by omega⟩
    · exact ihf a (.left h he) (by omega)
    · exact ihr a (.right h he) (by omega)

theorem outside_iff (X : GroupSet) (C : Penalty) (Q : GroupSet) (v : View)
    (k : ℕ) (hq : Q ∈ X.powersetCard 4) :
    viaCharge X C Q v k ↔
      ∃ x ∈ X, ∃ t, Permitted (firstPlace X x) t ∧ views Q (firstPlace X x) t = [v] ∧
        planScore X C (firstPlace X x) t ≤ k := by
  constructor
  · rintro ⟨s,o,B,h,hb,hm,le⟩
    obtain ⟨f,hf,ef,_⟩ := best_piece X C (.cluster B)
    obtain ⟨r,hr,er,_⟩ := best_piece X C (follow s B)
    obtain ⟨x,hx,t,ht,hv,e⟩ := embed (v := v) (Q := Q) h (.take hb hf hr) (by simp [views,hm])
    obtain ⟨w,hw⟩ := unique_view X x t ht Q hq
    rw [hw,List.mem_singleton] at hv
    refine ⟨x,hx,t,ht,hv.symm ▸ hw,?_⟩
    rw [e,score_take,ef,er]
    omega
  rintro ⟨x,hx,u,hu,hv,hl⟩
  exact descend hu (by simp [hv]) (.start hx) (by simpa using hl)

end GallConsensus
