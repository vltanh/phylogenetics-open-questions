module

public import SpectralRecovery.Minimal

set_option autoImplicit false

@[expose] public section
namespace SpectralRecovery.Dated
noncomputable section
open scoped Classical

variable {E F : Type*} [Fintype E] [Fintype F] (G : Dated E) (H : Dated F)

theorem lower_endpoint (hg : Trackable G.records) (he : spectrum G.records = spectrum H.records)
    (hc : Fintype.card E = Fintype.card F) (i : E) (j : F)
    (hr : H.rate j = G.rate i) (hb : H.birth j = G.birth i) :
    (H.records j).amplitude = (G.records i).amplitude ∧
      ∀ t, H.death j = some t → ∃ d, G.death i = some d ∧ d ≤ t := by
  have ha := G.unmatched_jump H hg he hc j (H.birth j) (Or.inl rfl)
  replace ha := ha.trans (birth_jump _ (H.record_valid j))
  rw [hb,hr,G.positive_tag H hg he] at ha
  refine ⟨ha.symm,?_⟩
  intro t ht
  obtain ⟨_,g,_,hg'⟩ := G.equal_maps H hg he hc
  obtain ⟨v,rfl⟩ := g.surjective j
  have hv := (hg' v).1.symm.trans ht
  have hr' := (hg' v).2 t hv
  have h := G.unmatched_jump H hg he hc (g v) t (Or.inr ht)
  rw [hr',G.negative_tag H hg he v t hv,death_jump _ (H.record_valid _) ht] at h
  have hna := hg.2 v i t (hr'.symm.trans hr) ((neg_inj.mp h).trans ha.symm) hv
  have hlt : G.birth i < t := by rw [← hb]; exact H.duration _ t ht
  change ¬(G.birth i < t ∧ match G.death i with | none => True | some d => t < d) at hna
  cases hi : G.death i with
  | none => simp [hi,hlt] at hna
  | some d => exact ⟨d,rfl,le_of_not_gt (fun h' => hna ⟨hlt,by simpa [hi]⟩)⟩

theorem end_monotone (a b : Option ℝ) (h : ∀ t, b = some t → ∃ d, a = some d ∧ d ≤ t) :
    b.elim 0 (fun t => Real.exp (-t)) ≤ a.elim 0 (fun t => Real.exp (-t)) := by
  cases b with
  | none => cases a <;> simp [Option.elim,(Real.exp_pos _).le]
  | some t =>
      obtain ⟨d,rfl,hd⟩ := h t rfl
      exact Real.exp_le_exp.mpr (neg_le_neg hd)

theorem end_injective (a b : Option ℝ)
    (h : a.elim 0 (fun t => Real.exp (-t)) = b.elim 0 (fun t => Real.exp (-t))) :
    a = b := by
  cases a <;> cases b <;> simp [Option.elim] at *
  · exact (Real.exp_ne_zero _ h.symm).elim
  exact h

/-- `thm:minimal` Every equal-sized realization of a trackable law recovers the full records and graph, with arbitrary rates on the competitor. -/
theorem minimal_identification (hg : Trackable G.records) (he : spectrum G.records = spectrum H.records)
    (hc : Fintype.card F ≤ Fintype.card E) : G.Identical H := by
  obtain ⟨z,_⟩ := G.birth_embedding H hg he
  have eq := le_antisymm (Fintype.card_le_of_injective z z.injective) hc
  obtain ⟨f,g,hf,hg'⟩ := G.equal_maps H hg he eq
  let φ := fun b : Option ℝ => b.elim 0 (fun t => Real.exp (-t))
  have h (i : E) := G.lower_endpoint H hg he eq i (f i) (hf i).1 (hf i).2
  have le (i : E) (_ : i ∈ Finset.univ) : φ (H.death (f i)) ≤ φ (G.death i) :=
    end_monotone _ _ (h i).2
  have e : (∑ i, φ (H.death (f i))) = ∑ i, φ (G.death i) := by
    rw [Equiv.sum_comp f (fun j => φ (H.death j)),← Equiv.sum_comp g (fun j => φ (H.death j))]
    simp_rw [fun i => (hg' i).1]
  have hd (i : E) : G.death i = H.death (f i) :=
    end_injective _ _ (((Finset.sum_eq_sum_iff_of_le le).mp e) i (Finset.mem_univ _)).symm
  have hb (i : E) : G.birth i = H.birth (f i) := (hf i).2.symm
  have hr (i : E) : G.records i = H.records (f i) :=
    ExpEdge.ext (hf i).1.symm (hb i) (hd i) (h i).1.symm
  refine ⟨f,(H.source _).mp ((hb _).symm.trans ((G.source _).mpr rfl)),
    (H.terminal _).mp ((hd _).symm.trans ((G.terminal _).mpr rfl)),hr,?_,?_⟩
  · intro i j
    rw [hd,hb]
  intro t c l r γ ρ
  rw [G.decode_iff,H.decode_iff,Geometry,Geometry,hr,hr,hr,hd,hb,hb]
  simp

theorem trackable_reduced (hg : Trackable G.records) : G.Reduced := by
  intro t ha ht c p h eq
  have hi := G.inputs t ha ht
  have ho := G.outputs t ha ht
  rw [h] at hi ho
  have hc : c ∈ oldEdges G.death t := by rw [← hi]; simp [Event.inputs]
  have hp : p ∈ newEdges G.birth t := by rw [← ho]; simp [Event.outputs]
  have hd := (Finset.mem_filter.mp hc).2
  have hb := (Finset.mem_filter.mp hp).2
  have e : c = p := hg.1 c p t eq (.inr hd) (.inl hb)
  exact (G.duration c t hd).ne (e ▸ hb)

/-- `cor:onesided` Reduced mixing competitors require neither a population bound nor trackability. -/
theorem mixing_identification (hg : Trackable G.records) (hm : G.Mixing) (hn : H.Mixing)
    (hs : H.Reduced) (he : spectrum G.records = spectrum H.records) : G.Identical H := by
  exact G.minimal_identification H hg he
    (G.same_size H hm hn (G.trackable_reduced hg) hs he).2.ge

/-- `cor:onesided` One finite match-mask law suffices if both edge counts are bounded. -/
theorem mixing_block (hg : Trackable G.records) (hm : G.Mixing) (hn : H.Mixing)
    (hs : H.Reduced) (ν : ℝ) (hν : 0 < ν) (B : ℕ)
    (hp : Fintype.card E ≤ B) (hq : Fintype.card F ≤ B)
    (hz : ∀ w : List Bool, w.length = (2*B-1)*(2*B)-1 →
      maskLaw G.hazard ν w = maskLaw H.hazard ν w) : G.Identical H := by
  apply G.mixing_identification H hg hm hn hs
  apply (masks_iff_spectrum _ _ G.record_valid H.record_valid G.start H.start
    G.linked H.linked ν hν B hp hq).mp
  intro w hw
  rw [← G.mask_hazard, ← H.mask_hazard,hz w hw]

end
end SpectralRecovery.Dated
