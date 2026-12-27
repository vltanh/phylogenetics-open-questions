module
public import WindowEntropy.Gap

/-! An integer statistic for deterministic and randomized approximation. -/
@[expose] public noncomputable section
namespace WindowEntropy
open Finset
open scoped Classical
variable {n m k d T r : ℕ} {P : Key n m k r → ℕ} {δ ε : ℝ}

theorem threshold_no (G : Game n m k d) (good : GoodCode P T δ) (b : Budget n m k d r δ ε)
    (h : Sparse G ε) (s : Row n r → ℕ) :
    totalPower G P T s ≤ 3*ε*T*scale m d r := by
  linarith [power_cap G good b ε h s]

theorem threshold_yes {Ω : Type} [Fintype Ω] (G : Game n m k d)
    (hr : 0<r) (good : GoodCode P T δ) (b : Budget n m k d r δ ε)
    (ρ : ℝ) (pos : 0 < ρ) (small : ρ ≤ 1) (eps : ε ≤ ρ/48)
    (out : Ω → Row n r → ℕ) (legalOut : ∀ w, Admissible m k T (out w))
    (perfect : Perfect G)
    (quality : let I := encode G P T hr good.1
               ∀ u, legal I u → ρ * Fintype.card Ω * information I u ≤
                 ∑ w, information I (positions (out w))) :
    (ρ/16)*Fintype.card Ω ≤
      ((univ.filter (fun w => 3*ε*T*scale m d r < totalPower G P T (out w))).card:ℝ) := by
  let I := encode G P T hr good.1
  let Z := (T:ℝ)*scale m d r
  have hz : 0 < Z := by
    have ht := good.1
    obtain ⟨_,hm,_,hd⟩ := G.positive
    unfold Z scale
    positivity
  have hw : 0 ≤ weight I := by unfold weight; positivity
  let N : ℝ := Fintype.card Ω
  have hn : 0 ≤ N := Nat.cast_nonneg _
  obtain ⟨u,ok,high⟩ := (entropy_gap G hr good b).1 perfect
  have half : Z/2 ≤ weight I * information I u := by
    refine le_trans ?_ high
    rw [mul_assoc]
    change Z/2 ≤ (1-ε)*Z
    linarith [mul_le_mul_of_nonneg_right (show 1/2 ≤ 1-ε by linarith) hz.le]
  let F (w) := totalPower G P T (out w)
  have low : ρ*N*(Z/2) ≤ ∑ w, 2*F w := by
    calc
      _ ≤ ρ*N*(weight I * information I u) := mul_le_mul_of_nonneg_left half (by positivity)
      _ = weight I * (ρ*N*information I u) := by ring
      _ ≤ weight I * ∑ w, information I (positions (out w)) :=
        mul_le_mul_of_nonneg_left (quality u ok) hw
      _ ≤ _ := by
        rw [mul_sum]
        apply sum_le_sum
        intro w _
        have a := (power_information G P hr good.1 (out w) (legalOut w)).2
        have l : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
        exact a.trans (mul_le_mul_of_nonneg_right (by linarith : 2*Real.log 2 ≤ 2)
          (sum_nonneg fun _ _ => sq_nonneg _))
  let pass (w) := 3*ε*T*scale m d r < F w
  have bound (w) : 2*F w ≤ 6*ε*Z + (if pass w then (1:ℝ) else 0)*(4*Z) := by
    split
    · have t := power_cap G good b 1 (sparse_one G) (out w)
      rw [mul_assoc (1+2*ε)] at t
      have nn : 0 ≤ ε := by
        by_contra! h
        have p := mul_neg_of_neg_of_pos h hz
        unfold Z at p
        have u := b.2.2
        have u' : 0 ≤ (r:ℝ)*n*m := by positivity
        have tt := mul_le_mul_of_nonneg_left (u'.trans u) (Nat.cast_nonneg (α:=ℝ) T)
        linarith
      change F w ≤ (1+2*ε)*Z at t
      linarith [mul_nonneg nn hz.le]
    · rename_i h
      have e := le_of_not_gt h
      change F w ≤ 3*ε*T*scale m d r at e
      unfold Z
      linarith
  have v := low.trans (sum_le_sum (s:=univ) (fun i _ => bound i))
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,←sum_mul,sum_boole] at v
  refine le_of_mul_le_mul_right ?_ hz
  change ρ/16*N*Z ≤ ((univ.filter pass).card:ℝ)*Z
  change ρ*N*(Z/2) ≤ N*(6*ε*Z) + ((univ.filter pass).card:ℝ)*(4*Z) at v
  linarith [mul_le_mul_of_nonneg_right eps (by positivity : 0 ≤ N*Z),show 0 ≤ ρ*N*Z by positivity]
end WindowEntropy
