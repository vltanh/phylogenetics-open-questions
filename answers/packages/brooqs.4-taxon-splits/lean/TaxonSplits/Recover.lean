module

public import TaxonSplits.Pendant
public import TaxonSplits.Spectral

@[expose] public noncomputable section

open Finset TaxonSplits
open scoped Classical

namespace TaxonSplitsProof

variable {n : ℕ} {i j k l : Fin n} {s t : Split n}

lemma has_index (F : Distance n) (s : Split n) : ∃ t, IsIndex F s t := by
  obtain ⟨hs,ho,_⟩ := counts s
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < s.val.card by omega)
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (opposite s).card by omega)
  let A := s.val ×ˢ s.val ×ˢ (opposite s) ×ˢ (opposite s)
  have hn : A.Nonempty := ⟨(a,a,b,b),by simp [A,ha,hb]⟩
  obtain ⟨⟨a,b,c,d⟩,hm,hl⟩ := exists_min_image A
    (fun x => fourPoint F x.1 x.2.1 x.2.2.1 x.2.2.2) hn
  simp only [A,mem_product] at hm
  refine ⟨_,?_,a,hm.1,b,hm.2.1,c,hm.2.2.1,d,hm.2.2.2,rfl⟩
  exact fun x hx y hy u hu v hv => hl (x,y,u,v) (by simp [A,hx,hy,hu,hv])

/-- `thm:recover` The split union follows from circularity and the product error margin. -/
theorem recover_displayed {n z : ℕ} (tree : Fin z → Display n)
    (w : Fin z → ℝ) (hw : ∀ k, 0 < w k) (h : ∑ k, w k = 1)
    (ht : ∀ k, ValidDisplay (tree k)) (hcirc : Circular (weight tree w))
    (obs : Distance n) (r c : ℝ) (hr : 0 ≤ r)
    (hobs : ∀ i j, |obs i j - MixtureF tree w i j| ≤ r)
    (hc : 2*(productError tree w+r) ≤ c)
    (hwmin : ∀ s, 0 < weight tree w s → c < weight tree w s - 2*(productError tree w+r)) :
    Recovers tree obs c := by
  have hn := fun k => (hw k).le
  have hp := pendant_safe tree w hw h ht (fun s hs => by linarith [hwmin s hs])
  have hind := circular_index _ _ _ (represents_linear tree w h)
    (weight_nonneg tree w hn ht) hp hcirc
  have hx := product_support tree w hn ht obs r c hr hobs hind hc hwmin
  intro s
  rw [← weight_iff tree w hw ht]
  constructor
  · rintro ⟨t,hi,he⟩
    exact (hx s t hi).mp he
  intro he
  obtain ⟨t,hi⟩ := has_index (D obs) s
  exact ⟨t,hi,(hx s t hi).mpr he⟩

/-- `thm:compress` The proxy recovers the full displayed split system. -/
theorem recover_proxy {n z d : ℕ} (tree : Fin z → Display n)
    (w : Fin z → ℝ) (hw : ∀ k, 0 < w k) (h : ∑ k, w k = 1)
    (ht : ∀ k, ValidDisplay (tree k)) (hcirc : Circular (weight tree w))
    (obs : Distance n) (hs : ∀ i j, obs i j = obs j i) (hd : ∀ i, obs i i = 0)
    (a : ℝ) (ρ : Fin d → ℝ) (u : Fin d → Fin n → ℝ)
    (L : ℝ) (hL : 0 ≤ L) (hap : CenteredApprox obs a ρ u L)
    (r c : ℝ) (hr : 0 ≤ r) (hobs : ∀ i j, |obs i j - MixtureF tree w i j| ≤ r)
    (hc : 2*(productError tree w+(r+L)) ≤ c)
    (hwmin : ∀ s, 0 < weight tree w s → c < weight tree w s - 2*(productError tree w+(r+L))) :
    Recovers tree (proxy a ρ u) c := by
  refine recover_displayed tree w hw h ht hcirc _ (r+L) c (by positivity) ?_ hc hwmin
  intro i j
  refine (abs_sub_le _ (obs i j) _).trans ?_
  rw [add_comm r L]
  exact add_le_add (proxy_error obs hs hd a ρ u L hL hap i j) (hobs i j)

end TaxonSplitsProof
