module

public import HybridCutoff.ScanDefs
public import HybridCutoff.Triplet
public import HybridCutoff.Decoder

@[expose] public noncomputable section

open HybridCutoff Finset

namespace HybridCutoffProof

variable {d : ℕ}

def swapRoutes (R : Routes) (s : Fin 3) : Routes :=
  { R with i := Equiv.swap s 0 R.i, j := Equiv.swap s 0 R.j }

lemma swapMoments (R : Routes) (s k : Fin 3) (w : Bool) :
    (swapRoutes R s).moments w k = R.moments w (Equiv.swap s 0 k) := by
  simp only [Routes.moments,swapRoutes]
  have he (i : Fin 3) : k = Equiv.swap s 0 i ↔ Equiv.swap s 0 k = i := by
    constructor
    · rintro rfl; simp
    intro e; rw [← e]; simp
  simp_rw [he]

private lemma swapGeometry (R : Routes) (C : Cycle d) (n : Fin 3 → Fin d)
    (s : Fin 3) (hg : R.onCycle C n) :
    (swapRoutes R s).geometry (n ∘ Equiv.swap s 0) C.hybrid := by
  refine ⟨hg.1,hg.2.1,?_⟩
  simp only [swapRoutes,Equiv.apply_eq_iff_eq,Function.comp_apply,Equiv.swap_apply_self]
  by_cases h : R.i = R.j
  · exact .inl h
  refine .inr ?_
  rcases hg.2.2.2 h with ⟨he,hi,hj⟩|hv
  · refine .inl ⟨he,fun k hk hl => ?_⟩
    obtain ⟨z,hz⟩ := ((hg.2.2.1.mp h).1)
    have hzi : z ≠ R.i := by rintro rfl; exact hi hz
    have hzj : z ≠ R.j := by rintro rfl; exact hj hz
    have hki : Equiv.swap s 0 k ≠ R.i := fun e => hk (by rw [← e]; simp)
    have hkj : Equiv.swap s 0 k ≠ R.j := fun e => hl (by rw [← e]; simp)
    rw [show Equiv.swap s 0 k = z by omega,hz]
  exact .inr hv

lemma scanRow {J : Type*} (names : J → Fin 3 → Fin d) (C : Cycle d)
    (R : J → Routes) (X : J → Triple) (η : ℝ) (hn : 0 ≤ η)
    (hg : ∀ j, (R j).onCycle C (names j)) (hm : ∀ j, (R j).separation η)
    (hx : ∀ j w i, X j w i ∈ Set.Icc 0 1)
    (hp : ∀ j w i, (R j).moments w i ∈ Set.Icc 0 1)
    (he : ∀ j w i, |X j w i - (R j).moments w i| ≤ η)
    (j : J) (s : Fin 3) :
    let A := scan names X η j s
    let r := R j
    (A ≠ none → A = some C.hybrid ∧ r.i ≠ r.j) ∧
      (r.i ≠ r.j → r.i ≠ s → r.j ≠ s → A = some C.hybrid) := by
  let W := swapRoutes (R j) s
  let Y := fun w => X j w ∘ Equiv.swap s 0
  let n := names j ∘ Equiv.swap s 0
  change (report n Y η ≠ none → report n Y η = some C.hybrid ∧ (R j).i ≠ (R j).j) ∧ _
  have geom : W.geometry n C.hybrid := swapGeometry _ _ _ _ (hg j)
  have mar : W.margin η := by
    simp only [W,swapRoutes,Routes.margin,ne_eq,Equiv.apply_eq_iff_eq]
    exact (hm j).1
  have err (w i) : |Y w i - W.moments w i| ≤ η := by
    unfold W
    rw [swapMoments]
    exact he j w _
  have cc := report_correct n _ W Y η hn geom mar (fun _ _ => hx j _ _)
    (by intro w i; unfold W; rw [swapMoments]; exact hp _ _ _) err
  constructor
  · intro hab
    by_cases h : Y false 0 + 2*η < Y false 1 ∧ Y false 0 + 2*η < Y false 2
    · refine ⟨cc h.1 h.2,?_⟩
      intro heq
      have h01 : W.moments false 0 < W.moments false 1 := by
        linarith [(abs_le.mp (err false 0)).1,(abs_le.mp (err false 1)).2]
      have h02 : W.moments false 0 < W.moments false 2 := by
        linarith [(abs_le.mp (err false 0)).1,(abs_le.mp (err false 2)).2]
      have hij : W.i = W.j := by simp [W,swapRoutes,heq]
      rcases orientation W geom.1 geom.2.1 h01 h02 with h'|h' <;> omega
    simp [report,h] at hab
  intro h hi hj
  have hw : W.witness η := by
    have hei : Equiv.swap s 0 (R j).i ≠ 0 := fun e =>
      hi ((Equiv.swap s 0).injective (e.trans (Equiv.swap_apply_left s 0).symm))
    have hej : Equiv.swap s 0 (R j).j ≠ 0 := fun e =>
      hj ((Equiv.swap s 0).injective (e.trans (Equiv.swap_apply_left s 0).symm))
    exact ⟨fun e => h ((Equiv.swap s 0).injective e),hei,hej,(hm j).2 h⟩
  have hpass := witness_pass W Y η hw err
  exact cc hpass.1 hpass.2

lemma scan_hybrid_mem {C : Cycle d} (hC : attachments C) : C.hybrid ∈ inner C :=
  (attachment_partition hC.2.1 hC.2.2 C.hybrid).1.mpr (.inl rfl)

private lemma covered {J : Type*} (names : J → Fin 3 → Fin d) (C : Cycle d)
    (hC : attachments C) (hc : coversDown C names) (x : Fin d) (hx : x ∈ inner C) :
    ∃ j, C.hybrid ∈ Set.range (names j) ∧ (∀ k, C.rootSide ≠ some (names j k)) ∧
      x ∈ Set.range (names j) := by
  have hsize : 3 ≤ (inner C).card := by
    cases ha : C.rootSide with
    | none => simpa [inner,ha] using (show 3 ≤ d by linarith [hC.1])
    | some a =>
      have he : inner C = univ.erase a := by ext; simp [ha,ne_comm]
      have := hC.1
      rw [he,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
      omega
  obtain ⟨y,hy,hne,hxy⟩ : ∃ y ∈ inner C, C.hybrid ≠ y ∧ (x = C.hybrid ∨ x = y) := by
    by_cases h : x = C.hybrid
    · obtain ⟨y,hy,hy'⟩ := exists_mem_ne (show 1 < (inner C).card by omega) C.hybrid
      exact ⟨y,hy,hy'.symm,.inl h⟩
    exact ⟨x,hx,Ne.symm h,.inr rfl⟩
  obtain ⟨z,hz,hzy⟩ := exists_mem_ne
    (show 1 < ((inner C).erase C.hybrid).card from
      lt_of_lt_of_le (by omega : 1 < (inner C).card - 1) pred_card_le_card_erase) y
  obtain ⟨hz',hz⟩ := mem_erase.mp hz
  obtain ⟨j,hj⟩ := hc.2 _ _ _ hne hzy.symm hz'.symm
    (mem_inner.mp (scan_hybrid_mem hC)) (mem_inner.mp hy) (mem_inner.mp hz)
  refine ⟨j,by simp [hj],?_,by simp [hj]; tauto⟩
  intro k
  apply mem_inner.mp
  have h : names j k ∈ Set.range (names j) := ⟨k,rfl⟩
  rw [hj] at h
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  rcases h with h|h|h
  · rw [h]; exact scan_hybrid_mem hC
  · rw [h]; exact hy
  rw [h]; exact hz

/-- `thm:scan` Order-free hybrid and root-side recovery. -/
lemma scan_recovery {d : ℕ} {J : Type*} (names : J → Fin 3 → Fin d) (C : Cycle d)
    (hC : attachments C) (hc : coversDown C names)
    (R : J → Routes) (X : J → Triple) (η : ℝ) (hn : 0 ≤ η)
    (hg : ∀ j, (R j).onCycle C (names j)) (hm : ∀ j, (R j).separation η)
    (hx : ∀ j w i, X j w i ∈ Set.Icc 0 1)
    (hp : ∀ j w i, (R j).moments w i ∈ Set.Icc 0 1)
    (he : ∀ j w i, |X j w i - (R j).moments w i| ≤ η) :
    orient names X η = ({C.hybrid}, {x | C.rootSide = some x}) := by
  have hs := scanRow names C R X η hn hg hm hx hp he
  have ho (x : Fin d) (hx' : x ∈ inner C) :
      ∃ j s, scan names X η j s = some C.hybrid ∧ x ∈ Set.range (names j) := by
    obtain ⟨j,hh,hr,hxj⟩ := covered names C hC hc x hx'
    have hij := (hg j).2.2.1.mpr ⟨hh,hr⟩
    obtain ⟨s,hi,hj⟩ : ∃ s : Fin 3, (R j).i ≠ s ∧ (R j).j ≠ s := by
      by_cases h : (R j).i ≠ 0 ∧ (R j).j ≠ 0
      · exact ⟨0,h⟩
      by_cases h' : (R j).i ≠ 1 ∧ (R j).j ≠ 1
      · exact ⟨1,h'⟩
      exact ⟨2,by omega⟩
    exact ⟨j,s,(hs j s).2 hij hi hj,hxj⟩
  apply Prod.ext <;> ext x
  · constructor
    · rintro ⟨j,s,h⟩
      exact Option.some.inj (h.symm.trans ((hs j s).1 (by simp [h])).1)
    intro hh
    obtain ⟨j,s,h,_⟩ := ho _ (scan_hybrid_mem hC)
    change x = C.hybrid at hh
    exact ⟨j,s,hh.symm ▸ h⟩
  constructor
  · intro h
    by_contra hn
    obtain ⟨j,s,he',hmem⟩ := ho x (mem_inner.mpr hn)
    exact h ⟨j,s,by simp [he'],hmem⟩
  rintro hh ⟨j,s,h,k,rfl⟩
  exact ((hg j).2.2.1.mp ((hs j s).1 h).2).2 k hh

end HybridCutoffProof
