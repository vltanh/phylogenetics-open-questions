module
public import GuideDegradation.FourDefs
import Mathlib.Tactic

@[expose] public section
namespace GuideDegradation
open Finset

private lemma slot_order (k : ℕ) (p : BlockOrder) :
    ∃ f : BlockLeaf k ≃ Fin (4*k), ∀ x, (f x).val = slot k p x :=
  ⟨(Equiv.prodCongr p (Equiv.refl _)).trans finProdFinEquiv, fun _ => rfl⟩

theorem segment_size (k : ℕ) (p : BlockOrder) (a b : ℕ) (hb : b ≤ 4*k) :
    (segment k p a b).card = b - a := by
  obtain ⟨f,hf⟩ := slot_order k p
  rw [← Nat.card_Ico a b]
  apply card_bij (fun x _ => slot k p x)
  · exact fun x hx => mem_Ico.mpr (mem_filter.mp hx).2
  · intro x _ y _ e
    exact f.injective (Fin.ext (by simpa only [hf] using e))
  · intro t ht
    obtain ⟨ha,hu⟩ := mem_Ico.mp ht
    obtain ⟨x,hx⟩ := f.surjective ⟨t,lt_of_lt_of_le hu hb⟩
    have e : slot k p x = t := by rw [← hf, hx]
    exact ⟨x, mem_filter.mpr ⟨mem_univ _, by rw [e]; exact ⟨ha,hu⟩⟩, e⟩

theorem spine_size (k : ℕ) (hk : 3 ≤ k) (p : BlockOrder) :
    (spine k p).card = 4*k-3 := by
  obtain ⟨f,hf⟩ := slot_order k p
  obtain ⟨z,hz⟩ := f.surjective ⟨0,by omega⟩
  have z0 : slot k p z = 0 := by rw [← hf,hz]
  have inject : Set.InjOn (spineCut k p) ↑(Icc 2 (4*k-2)) := by
    intro s hs t ht eq
    obtain ⟨hs,us⟩ := mem_Icc.mp hs
    obtain ⟨ht,ut⟩ := mem_Icc.mp ht
    have zs : z ∈ segment k p 0 s := by simp [segment,z0,show 0 < s by omega]
    have zt : z ∈ segment k p 0 t := by simp [segment,z0,show 0 < t by omega]
    have h : segment k p 0 s = segment k p 0 t := by
      unfold spineCut at eq
      split at eq <;> split at eq
      · exact compl_injective eq
      · exact (mem_compl.mp (eq.symm ▸ zt : z ∈ (segment k p 0 s)ᶜ) zs).elim
      · exact (mem_compl.mp (eq ▸ zs : z ∈ (segment k p 0 t)ᶜ) zt).elim
      · exact eq
    have := congrArg Finset.card h
    rwa [segment_size _ _ _ _ (by omega),segment_size _ _ _ _ (by omega),
      Nat.sub_zero, Nat.sub_zero] at this
  rw [spine, card_image_iff.mpr inject, Nat.card_Icc]
  omega

private lemma upper_slot {k : ℕ} (p : BlockOrder) (b : Fin 4) (i : Fin k) :
    slot k p (b,i) < k * ((p b).val+1) := by
  simp only [slot,Nat.mul_add,Nat.mul_one]
  omega

theorem segment_is_block (k : ℕ) (p : BlockOrder) (b : Fin 4) :
    segment k p (k*(p b).val) (k*((p b).val+1)) = univ.filter fun x => x.1 = b := by
  ext ⟨c,i⟩
  simp only [segment,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨a,d⟩
    apply p.injective
    apply Fin.ext
    rcases lt_trichotomy (p c).val (p b).val with h|h|h
    · have := (upper_slot p c i).trans_le (Nat.mul_le_mul_left k h)
      omega
    · exact h
    · have e := Nat.mul_le_mul_left k (Nat.succ_le_of_lt h)
      exact (d.not_ge (e.trans (Nat.le_add_left _ _))).elim
  · intro h
    subst c
    exact ⟨Nat.le_add_left _ _, upper_slot p b i⟩

theorem forced_centroids (k : ℕ) (hk : 3 ≤ k) (p : BlockOrder) :
    fourDecomposition k (spine k p) := by
  refine ⟨p,rfl,?_,?_,?_,segment_is_block k p⟩
  · intro t
    constructor
    · rintro ⟨_,_,h⟩
      specialize h (2*k) (by omega) (by omega)
      omega
    · rintro rfl
      refine ⟨by omega, by omega, ?_⟩
      intro u h1 h2
      omega
  · intro t
    constructor
    · rintro ⟨_,_,h⟩
      specialize h k (by omega) (by omega)
      omega
    · intro ht
      refine ⟨by omega, by omega, ?_⟩
      intro u h1 h2
      omega
  · intro t
    constructor
    · rintro ⟨_,_,h⟩
      specialize h (3*k) (by omega) (by omega)
      omega
    · rintro rfl
      refine ⟨by omega, by omega, ?_⟩
      intro u h1 h2
      omega

theorem block_traces (k : ℕ) (p : BlockOrder) (b : Fin 4) :
    traces k p b = (Icc 0 k).image fun t => (univ : Finset (Fin k)).filter fun i => i.val < t := by
  ext s
  simp only [traces, mem_image, mem_Icc, Nat.zero_le, true_and]
  constructor
  · rintro ⟨t,_,rfl⟩
    refine ⟨min (t - k * (p b).val) k, min_le_right _ _, ?_⟩
    ext i
    rw [mem_filter, mem_filter, lt_min_iff, and_iff_left i.isLt, Nat.lt_sub_iff_add_lt]
    rfl
  · rintro ⟨t,h,rfl⟩
    refine ⟨t+k*(p b).val,?_,?_⟩
    · have a := Nat.mul_le_mul_left k (show (p b).val ≤ 3 by omega)
      omega
    · ext i
      simp [slot]

private lemma crossing_interval (k : ℕ) (p : BlockOrder) (t : ℕ) (b : Fin 4)
    (h : splitsBlock k (spineCut k p t) b) :
    k * (p b).val < t ∧ t < k * ((p b).val+1) := by
  obtain ⟨i,j,hi,hj⟩ := h
  have hi' := upper_slot p b i
  have hj' := upper_slot p b j
  unfold spineCut at hi hj
  split at hi <;> rename_i e <;> simp [e,segment] at hi hj
  · exact ⟨lt_of_le_of_lt (Nat.le_add_left _ _) hj,hi.trans_lt hi'⟩
  · exact ⟨lt_of_le_of_lt (Nat.le_add_left _ _) hi,hj.trans_lt hj'⟩

theorem no_blending (k : ℕ) (p : BlockOrder) (s : Finset (BlockLeaf k)) (hs : s ∈ spine k p)
    (b c : Fin 4) (hb : splitsBlock k s b) (hc : splitsBlock k s c) : b = c := by
  obtain ⟨t,_,rfl⟩ := mem_image.mp hs
  obtain ⟨a,d⟩ := crossing_interval k p t b hb
  obtain ⟨e,f⟩ := crossing_interval k p t c hc
  apply p.injective
  apply Fin.ext
  rcases lt_trichotomy (p b).val (p c).val with h|h|h
  · exact (e.not_ge (d.trans_le (Nat.mul_le_mul_left k h)).le).elim
  · exact h
  · exact (a.not_ge (f.trans_le (Nat.mul_le_mul_left k h)).le).elim

theorem no_shared_split (k : ℕ) (hk : 3 ≤ k) :
    Disjoint (spine k 1) (spine k crossed) := by
  refine disjoint_left.mpr ?_
  intro u hu hv
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hu
  obtain ⟨t,ht,eq⟩ := mem_image.mp hv
  obtain ⟨ls,us⟩ := mem_Icc.mp hs
  obtain ⟨lt,ut⟩ := mem_Icc.mp ht
  have ca : (crossed 0).val = 2 := rfl
  have cb : (crossed 1).val = 0 := rfl
  have cc : (crossed 2).val = 3 := rfl
  have cd : (crossed 3).val = 1 := rfl
  have d := Finset.ext_iff.mp eq (3,⟨k-1,by omega⟩)
  have b := Finset.ext_iff.mp eq (1,⟨0,by omega⟩)
  have c := Finset.ext_iff.mp eq (2,⟨0,by omega⟩)
  by_cases h : k*2 < t <;>
    simp [spineCut,segment,slot,ca,cb,cc,cd,h,show 0 < s by omega] at d b c <;> omega

theorem full_loss (k : ℕ) (hk : 3 ≤ k) :
    loss (spine k crossed) (spine k 1) = 4*k-3 ∧
    loss (spine k 1) (spine k crossed) = 4*k-3 := by
  have h := no_shared_split k hk
  simp only [loss,card_sdiff,disjoint_iff_inter_eq_empty.mp h,
    disjoint_iff_inter_eq_empty.mp h.symm, card_empty, Nat.sub_zero, spine_size k hk, and_self]

theorem guide_selected (k : ℕ) (hk : 3 ≤ k) (C : Finset (BlockTree k))
    (hC : mergerFamily k C) (R : BlockTree k) :
    Optimal C (spine k crossed) R ↔ R = spine k crossed := by
  have hG : spine k crossed ∈ C :=
    hC.2 crossed (fun b => (block_traces k crossed b).trans (block_traces k 1 b).symm)
      (no_blending k crossed)
  constructor
  · rintro ⟨hc,h⟩
    have inc : spine k crossed ⊆ R := by
      apply sdiff_eq_empty_iff_subset.mp
      apply card_eq_zero.mp
      simpa [loss] using h _ hG
    exact (eq_of_subset_of_card_le inc ((hC.1 R hc).trans_eq (spine_size k hk crossed).symm)).symm
  · rintro rfl
    exact ⟨hG,fun S _ => by simp [loss]⟩

theorem block_run_valid (k : ℕ) (hk : 3 ≤ k) (i : ℕ) :
    blockStep k (blockRun k i) (blockRun k (i+1)) := by
  let C := univ.image (spine k)
  have hC : mergerFamily k C := by
    constructor
    · intro R h
      obtain ⟨p,_,rfl⟩ := mem_image.mp h
      exact (spine_size k hk p).le
    · exact fun p _ _ => mem_image_of_mem _ (mem_univ p)
  refine ⟨?_, C,hC,(guide_selected k hk C hC _).mpr rfl⟩
  cases i <;> exact forced_centroids k hk _

theorem complete_degradation (k : ℕ) (hk : 3 ≤ k) (T : ℕ → BlockTree k)
    (h0 : T 0 = spine k 1) (hstep : ∀ i, blockStep k (T i) (T (i+1))) (i : ℕ) :
    T (i+1) = spine k crossed ∧ loss (T (i+1)) (T 0) = 4*k-3 ∧
      loss (T 0) (T (i+1)) = 4*k-3 := by
  obtain ⟨_,C,hC,h⟩ := hstep i
  have e := (guide_selected k hk C hC _).mp h
  rw [e,h0]
  exact ⟨rfl,full_loss k hk⟩

end GuideDegradation
