module
public import WindowEntropy.Periods

/-! Squared label multiplicities count the agreeing pairs of replicated rows. -/
@[expose] public noncomputable section
namespace WindowEntropy
open Finset

variable {n m k d r : ℕ}

theorem vote_nonneg (G : Game n m k d) (i : Fin n) (a : Fin k) (v : Fin m) (c : Fin k) :
    0 ≤ vote G i a v c := by unfold vote; split <;> norm_num

theorem freq_total (G : Game n m k d) (f : Row n r → Fin k) (v : Fin m) :
    ∑ c, freq G f v c = (r:ℝ)*d := by
  unfold freq
  rw [sum_comm]
  have aux : ∀ i : Row n r, ∑ c, vote G i.2 (f i) v c = if G.edge i.2 v then 1 else 0 := by
    intro i
    by_cases h : G.edge i.2 v <;> simp [vote,h]
  simp_rw [aux]
  rw [Fintype.sum_prod_type]
  simp [G.regular]

theorem coll_identity (G : Game n m k d) (f : Row n r → Fin k) :
    coll G f = ∑ v, ∑ c, (freq G f v c)^2 := by
  unfold coll common freq
  simp_rw [sq,sum_mul,mul_sum]
  have swap {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
      (g : α → β → γ → δ → ℝ) :
      (∑ i, ∑ j, ∑ v, ∑ c, g i j v c) = ∑ v, ∑ c, ∑ i, ∑ j, g i j v c := by
    have h1 := sum_comm (s:=univ) (t:=univ)
      (f:=fun ij : α × β => fun vc : γ × δ => g ij.1 ij.2 vc.1 vc.2)
    simpa only [Fintype.sum_prod_type] using h1
  exact swap (fun i j v c => vote G i.2 (f i) v c * vote G j.2 (f j) v c)

theorem coll_yes (G : Game n m k d) (h : Perfect G) (r : ℕ) :
    ∃ f : Row n r → Fin k, scale m d r ≤ coll G f := by
  obtain ⟨a,b,h⟩ := h
  let f (i : Row n r) := a i.2
  refine ⟨f,?_⟩
  rw [coll_identity]
  have e : scale m d r = ∑ _ : Fin m, ((r:ℝ)*d)^2 := by simp [scale]
  rw [e]
  refine sum_le_sum ?_
  intro v _
  have t : freq G f v (b v) = (r:ℝ)*d := by
    have q : ∀ i : Fin n, vote G i (a i) v (b v) = if G.edge i v then 1 else 0 := by
      intro i
      by_cases p : G.edge i v
      · simp [vote,p,h i v p]
      simp [vote,p]
    rw [freq,Fintype.sum_prod_type]
    simp [f,q,G.regular]
  rw [←t]
  exact single_le_sum (f:=fun c => (freq G f v c)^2) (fun _ _ => sq_nonneg _) (mem_univ _)

theorem coll_no (G : Game n m k d) (ε : ℝ) (h : Sparse G ε) (f : Row n r → Fin k) :
    coll G f ≤ ε * scale m d r := by
  have nk : Nonempty (Fin k) := ⟨⟨0,G.positive.2.2.1⟩⟩
  have goal : ∀ v, ∃ c, ∀ w, freq G f v w ≤ freq G f v c := by
    intro v
    obtain ⟨c,_,hc⟩ := univ.exists_max_image (freq G f v) univ_nonempty
    exact ⟨c,fun w => hc w (mem_univ _)⟩
  choose g hg using goal
  have bound : ∑ v, freq G f v (g v) ≤ (r:ℝ) * (ε*m*d) := by
    unfold freq
    simp_rw [Fintype.sum_prod_type]
    rw [sum_comm]
    simpa [satisfied] using (sum_le_sum (s:=univ) (fun (j : Fin r) _ =>
      h (fun i => f (j,i)) g))
  rw [coll_identity]
  calc
    _ ≤ ∑ v, ∑ c, freq G f v c * freq G f v (g v) := by
      refine sum_le_sum fun v _ => sum_le_sum fun c _ => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_left (hg v c) (sum_nonneg (fun _ _ => vote_nonneg ..))
    _ = (r:ℝ)*d * ∑ v, freq G f v (g v) := by simp_rw [←sum_mul,freq_total]; rw [mul_sum]
    _ ≤ (r:ℝ)*d * ((r:ℝ)*(ε*m*d)) := mul_le_mul_of_nonneg_left bound (by positivity)
    _ = _ := by unfold scale; ring
end WindowEntropy
