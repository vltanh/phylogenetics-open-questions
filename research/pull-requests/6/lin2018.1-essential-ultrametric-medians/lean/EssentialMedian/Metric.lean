module

public import EssentialMedian.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.ByContra

@[expose] public section

namespace EssentialMedian
variable {E I : Type*} [Fintype E] [Nonempty E] [Fintype I] [DecidableEq I]

lemma pair_le_dist (x y : E → ℝ) (e f : E) :
    (x e - y e) - (x f - y f) ≤ tropicalDist x y := by
  unfold tropicalDist
  exact sub_le_sub (Finset.le_sup' (fun e => x e - y e) (Finset.mem_univ e))
    (Finset.inf'_le (fun e => x e - y e) (Finset.mem_univ f))

lemma dist_nonneg (x y : E → ℝ) : 0 ≤ tropicalDist x y := by
  obtain ⟨e⟩ := ‹Nonempty E›
  have h := pair_le_dist x y e e
  simpa using h

lemma dist_le (x y : E → ℝ) (a b : ℝ)
    (ha : ∀ e, a ≤ x e - y e) (hb : ∀ e, x e - y e ≤ b) :
    tropicalDist x y ≤ b - a := by
  unfold tropicalDist
  exact sub_le_sub (Finset.sup'_le _ _ (by simpa using hb))
    (Finset.le_inf' _ _ (by simpa using ha))

lemma dist_self (x : E → ℝ) : tropicalDist x x = 0 := by
  apply le_antisymm
  · simpa using dist_le x x 0 0 (by simp) (by simp)
  · exact dist_nonneg x x

lemma dist_reverse_le (x y : E → ℝ) : tropicalDist y x ≤ tropicalDist x y := by
  let lo := Finset.univ.inf' Finset.univ_nonempty (fun e => x e - y e)
  let hi := Finset.univ.sup' Finset.univ_nonempty (fun e => x e - y e)
  have h := dist_le y x (-hi) (-lo)
    (by intro e; have hh := Finset.le_sup' (fun e => x e - y e) (Finset.mem_univ e)
        change x e - y e ≤ hi at hh; linarith)
    (by intro e; have hh := Finset.inf'_le (fun e => x e - y e) (Finset.mem_univ e)
        change lo ≤ x e - y e at hh; linarith)
  change tropicalDist y x ≤ hi - lo
  linarith

lemma dist_symm (x y : E → ℝ) : tropicalDist x y = tropicalDist y x :=
  le_antisymm (dist_reverse_le y x) (dist_reverse_le x y)

lemma dist_triangle (x y z : E → ℝ) :
    tropicalDist x z ≤ tropicalDist x y + tropicalDist y z := by
  let lo₁ := Finset.univ.inf' Finset.univ_nonempty (fun e => x e - y e)
  let hi₁ := Finset.univ.sup' Finset.univ_nonempty (fun e => x e - y e)
  let lo₂ := Finset.univ.inf' Finset.univ_nonempty (fun e => y e - z e)
  let hi₂ := Finset.univ.sup' Finset.univ_nonempty (fun e => y e - z e)
  have h := dist_le x z (lo₁ + lo₂) (hi₁ + hi₂)
    (by intro e
        have h₁ := Finset.inf'_le (fun e => x e - y e) (Finset.mem_univ e)
        have h₂ := Finset.inf'_le (fun e => y e - z e) (Finset.mem_univ e)
        change lo₁ ≤ x e - y e at h₁
        change lo₂ ≤ y e - z e at h₂
        linarith)
    (by intro e
        have h₁ := Finset.le_sup' (fun e => x e - y e) (Finset.mem_univ e)
        have h₂ := Finset.le_sup' (fun e => y e - z e) (Finset.mem_univ e)
        change x e - y e ≤ hi₁ at h₁
        change y e - z e ≤ hi₂ at h₂
        linarith)
  change tropicalDist x z ≤ (hi₁ - lo₁) + (hi₂ - lo₂)
  linarith

lemma dist_zero_iff (x y : E → ℝ) : tropicalDist x y = 0 ↔ ProjectivelyEqual x y := by
  constructor
  · intro h
    obtain ⟨e⟩ := ‹Nonempty E›
    refine ⟨x e - y e, ?_⟩
    intro f
    have h₁ := pair_le_dist x y f e
    have h₂ := pair_le_dist x y e f
    rw [h] at h₁ h₂
    linarith
  · rintro ⟨c, h⟩
    apply le_antisymm
    · have hb := dist_le x y c c (by intro e; rw [h e]; linarith)
        (by intro e; rw [h e]; linarith)
      simpa using hb
    · exact dist_nonneg x y

lemma block_pair_lower (u x : E → ℝ) (label : E → I) (ε : ℝ)
    {i j : I} {e f : E} (he : label e = i) (hf : label f = j) (hij : i ≠ j) :
    ε + (x e - u e) - (x f - u f) ≤ tropicalDist x (blockSample u label ε i) := by
  have h := pair_le_dist x (blockSample u label ε i) e f
  simp [blockSample, he, hf, Ne.symm hij] at h
  linarith

lemma exists_third (hcard : 3 ≤ Fintype.card I) (i j : I) :
    ∃ t : I, t ≠ i ∧ t ≠ j := by
  by_contra! h
  have hsub : (Finset.univ : Finset I) ⊆ {i,j} := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases hi : t = i
    · exact Or.inl hi
    · exact Or.inr (h t hi)
  have hc := Finset.card_le_card hsub
  have hc₂ : ({i,j} : Finset I).card ≤ 2 := by
    have h := Finset.card_insert_le i ({j} : Finset I)
    simpa using h
  simp only [Finset.card_univ] at hc
  omega

lemma center_distance (u : E → ℝ) (label : E → I) (hs : Function.Surjective label)
    (hcard : 3 ≤ Fintype.card I) {ε : ℝ} (hε : 0 ≤ ε) (i : I) :
    tropicalDist u (blockSample u label ε i) = ε := by
  obtain ⟨j, hji, _⟩ := exists_third hcard i i
  obtain ⟨e, he⟩ := hs i
  obtain ⟨f, hf⟩ := hs j
  apply le_antisymm
  · have h := dist_le u (blockSample u label ε i) 0 ε
        (by intro e; by_cases h : label e = i <;> simp [blockSample, h, hε])
        (by intro e; by_cases h : label e = i <;> simp [blockSample, h, hε])
    simpa using h
  · have h := block_pair_lower u u label ε he hf (Ne.symm hji)
    simpa using h

end EssentialMedian
