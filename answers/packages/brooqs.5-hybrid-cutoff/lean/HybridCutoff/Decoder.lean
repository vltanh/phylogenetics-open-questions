module

public import HybridCutoff.Shortcut

@[expose] public noncomputable section

open HybridCutoff Finset
open scoped Classical

namespace HybridCutoffProof

variable {d : ℕ}

/-- `thm:decode` Exact orientation of a cycle of known order. -/
lemma exact_decode {d : ℕ} (C : Cycle d) (hC : Valid C) :
    decode (cycleOrder C) (cutoff C) 0 = some (C.hybrid, C.rootSide) := by
  have hc : 3 ≤ (univ : Finset (Fin d)).card := by
    simpa using (le_trans (by decide : 3 ≤ 4) hC.1)
  obtain h | ⟨a,ha⟩ := C.rootSide.eq_none_or_eq_some
  · obtain ⟨hl,hr⟩ := hC.2.2.2.2.2.2.2.2.1 h
    obtain ⟨hi,hb⟩ := bip_top hC hl hr
    have he : inner C = univ := by simp [inner,h]
    simp only [he,edges_all] at hi hb
    simp [decode,hi,sdiff_erase_self (mem_univ _),hb,h]
  have hTop := root_star hC ha
  have hstar := star_incident hc (mem_univ a)
  have hs := star_center hc (mem_univ a)
  have he : inner C = univ.erase a := by ext; simp [ha,ne_comm]
  have hh : C.hybrid ∈ univ.erase a := he ▸ hybrid_mem hC
  by_cases hp : C.left = [] ∨ C.right = []
  · obtain ⟨f,e,hf,ht,hb,hg⟩ := shortcut_graphs hC ha hp
    have hv := card_inner hC ha
    simp only [he,edges_erase] at ht hb hv hf
    simp [-ends_mem,decode,hTop,hstar,hs,ht,star_incident hv hf,star_center hv hf,hb,hg,ha]
  obtain ⟨hi,hb⟩ := bip_top hC (not_or.mp hp).1 (not_or.mp hp).2
  simp only [he,edges_erase] at hi hb
  simp [-ends_mem,decode,hTop,hstar,hs,hi,sdiff_erase_self hh,hb,ha]

lemma extreme_agree {f g : Pair d → ℝ} {t : ℝ}
    (h : ∀ i j, g i ≤ g j + t ↔ f i ≤ f j) (E : Finset (Pair d)) (top : Bool) :
    nearExtreme E g t top = nearExtreme E f 0 top := by
  cases top <;> simp [nearExtreme,h]

lemma decode_agree {f g : Pair d → ℝ} {t : ℝ}
    (h : ∀ i j, g i ≤ g j + t ↔ f i ≤ f j) (l : List (Fin d)) :
    decode l g t = decode l f 0 := by
  simp only [decode,extreme_agree h]

/-- `thm:decode` Stability of the extremal graphs. -/
lemma tolerant_decode {d : ℕ} (C : Cycle d) (hC : Valid C)
    (est : Pair d → ℝ) (r ε ζ Δ : ℝ) (hr : 0 < r) (_hε : 0 ≤ ε) (_hζ : 0 ≤ ζ)
    (hg : SeparatedValues (fun e => r * cutoff C e) Δ) (hgap : 2*(ε+2*ζ) < Δ)
    (hest : ∀ e, r*cutoff C e - ζ ≤ est e ∧ est e ≤ r*cutoff C e + ε + ζ) :
    decode (cycleOrder C) est (ε+2*ζ) = some (C.hybrid, C.rootSide) := by
  refine (decode_agree (f := cutoff C) ?_ _).trans (exact_decode C hC)
  intro i j
  obtain ⟨hi,hi'⟩ := hest i
  obtain ⟨hj,hj'⟩ := hest j
  constructor
  · intro he
    by_contra! hn
    have hlt := mul_lt_mul_of_pos_left hn hr
    have h := hg i j hlt.ne'
    rw [abs_of_pos (sub_pos.mpr hlt)] at h
    linarith
  intro h
  linarith [mul_le_mul_of_nonneg_left h hr.le]

end HybridCutoffProof
