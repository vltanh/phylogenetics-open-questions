module

public import HybridCutoff.OrderDefs
public import HybridCutoff.Scan

@[expose] public noncomputable section

open HybridCutoff Finset

namespace HybridCutoffProof

variable {d : ℕ}

private lemma informative {J : Type*} (names : J → Fin 3 → Fin d) (C : Cycle d)
    (R : J → Routes) (X : J → Triple) (η : ℝ)
    (hg : ∀ j, (R j).onCycle C (names j))
    (he : ∀ j w i, |X j w i - (R j).moments w i| ≤ η)
    (j : J) (s : Fin 3) (hs : scan names X η j s ≠ none) :
    (R j).i ≠ s ∧ (R j).j ≠ s := by
  let W := swapRoutes (R j) s
  let Y := fun w => X j w ∘ Equiv.swap s 0
  change report _ Y η ≠ none at hs
  by_cases ht : Y false 0 + 2*η < Y false 1 ∧ Y false 0 + 2*η < Y false 2
  · have h (k) : |Y false k - W.moments false k| ≤ η := by
      unfold W
      rw [swapMoments]
      exact he _ _ _
    have h01 : W.moments false 0 < W.moments false 1 := by
      linarith [(abs_le.mp (h 0)).1,(abs_le.mp (h 1)).2]
    have h02 : W.moments false 0 < W.moments false 2 := by
      linarith [(abs_le.mp (h 0)).1,(abs_le.mp (h 2)).2]
    have ho := orientation W (hg j).1 (hg j).2.1 h01 h02
    constructor
    · intro h
      have hw : W.i = 0 := by simp [W,swapRoutes,h]
      omega
    intro h
    have hw : W.j = 0 := by simp [W,swapRoutes,h]
    omega
  simp [report,ht] at hs

private lemma same_swap {C : Cycle d} {x y : Fin d} (h : sameSide C x y) :
    sameSide C y x := h.imp And.symm And.symm

private lemma before_labels (C : Cycle d) (hC : attachments C) (x y : Fin d)
    (h : precedes C x y) :
    x ∈ inner C ∧ y ∈ inner C ∧ x ≠ C.hybrid ∧ y ≠ C.hybrid ∧ x ≠ y := by
  have hx := attachment_partition hC.2.1 hC.2.2 x
  have hy := attachment_partition hC.2.1 hC.2.2 y
  have hxy : x ≠ y := fun e => (congrArg C.age e).symm.not_lt h.2
  have hside := h.1
  unfold sameSide at hside
  grind

/-- `thm:order` Recovery of ancestry along the two source paths. -/
lemma order_recovery {d : ℕ} {J : Type*} (names : J → Fin 3 → Fin d) (C : Cycle d)
    (hC : attachments C) (hc : coversDown C names)
    (R : J → Routes) (X : J → Triple) (η : ℝ) (hn : 0 ≤ η)
    (hg : ∀ j, (R j).onCycle C (names j)) (hm : ∀ j, (R j).separation η)
    (ht : ∀ j, (R j).pathTimes C (names j))
    (hx : ∀ j w i, X j w i ∈ Set.Icc 0 1)
    (hp : ∀ j w i, (R j).moments w i ∈ Set.Icc 0 1)
    (he : ∀ j w i, |X j w i - (R j).moments w i| ≤ η) :
    ∀ x y, orderScan names X η x y ↔ precedes C x y := by
  have hs := scanRow names C R X η hn hg hm hx hp he
  intro x y
  constructor
  · rintro ⟨j,s,h,hh,rfl,⟨k,rfl⟩,hks,hkh,hsh⟩
    have hsome : scan names X η j s ≠ none := by simp [hh]
    obtain ⟨heq,hij⟩ := (hs j s).1 hsome
    have hh' := Option.some.inj (hh.symm.trans heq)
    obtain ⟨hi,hj⟩ := informative names C R X η hg he j s hsome
    rcases (hg j).2.2.2 hij with ⟨_,hi',hj'⟩|⟨hlt,hj'⟩
    · obtain ⟨z,hz⟩ := ((hg j).2.2.1.mp hij).1
      have hzi : z ≠ (R j).i := fun e => hi' (e ▸ hz)
      have hzj : z ≠ (R j).j := fun e => hj' (e ▸ hz)
      rw [show z = s by omega] at hz
      exact (hsh (hz.trans hh'.symm)).elim
    have hkj : k ≠ (R j).j := fun e => hkh (by rw [e,hj',hh'])
    have hks' : k ≠ s := fun e => hks (congrArg _ e)
    rw [show k = (R j).i by omega]
    exact (ht j hij).2 hlt s hi hj
  intro h
  obtain ⟨hx',hy',hxh,hyh,hxy⟩ := before_labels C hC x y h
  obtain ⟨j,hj⟩ := hc.2 x y C.hybrid hxy hyh hxh
    (mem_inner.mp hx') (mem_inner.mp hy') (mem_inner.mp (scan_hybrid_mem hC))
  have hr (k) : names j k = x ∨ names j k = y ∨ names j k = C.hybrid := by
    have h : names j k ∈ Set.range (names j) := ⟨k,rfl⟩
    simpa only [hj,Set.mem_insert_iff,Set.mem_singleton_iff] using h
  have hij : (R j).i ≠ (R j).j := by
    refine (hg j).2.2.1.mpr ⟨by simp [hj],fun k => mem_inner.mp ?_⟩
    rcases hr k with e|e|e
    · rwa [e]
    · rwa [e]
    rw [e]
    exact scan_hybrid_mem hC
  have hne := (hc.1 j).ne hij
  have htimes := ht j hij
  rcases (hg j).2.2.2 hij with ⟨heq,hi',hj'⟩|⟨hlt,_⟩
  · have := htimes.1 heq
    have hh := h.1
    have hr' := same_swap hh
    have hi := hr (R j).i
    have hj'' := hr (R j).j
    grind
  obtain ⟨s,hi,hj'⟩ : ∃ s : Fin 3, (R j).i ≠ s ∧ (R j).j ≠ s := by
    by_cases h : (R j).i ≠ 0 ∧ (R j).j ≠ 0
    · exact ⟨0,h⟩
    by_cases h' : (R j).i ≠ 1 ∧ (R j).j ≠ 1
    · exact ⟨1,h'⟩
    exact ⟨2,by omega⟩
  have hpre := htimes.2 hlt s hi hj'
  obtain ⟨_,_,hih,hsh,his⟩ := before_labels C hC _ _ hpre
  have hneq : ¬ (names j (R j).i = y ∧ names j s = x) := by
    rintro ⟨hi,hs'⟩
    have hlt' := hpre.2
    rw [hi,hs'] at hlt'
    exact h.2.not_ge hlt'.le
  have hsy : names j s = y := by
    have := hr (R j).i
    have := hr s
    grind
  exact ⟨j,s,C.hybrid,(hs j s).2 hij hi hj',hsy,by simp [hj],hxy,hxh,hyh⟩

end HybridCutoffProof
