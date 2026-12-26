module

public import CycleSpectral.Certificate

open scoped Classical Topology

@[expose] public noncomputable section

namespace CycleSpectral

open Finset Filter Matrix

namespace Audit

open Z Brooqs

variable {d : ℕ} {F : Matrix (Fin d) (Fin d) ℝ} {v : Table}

private lemma product_error {x y a b : ℝ}
    (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (ha : |(M:ℝ)*x-a| ≤ err) (hb : |(M:ℝ)*y-b| ≤ err) :
    |(M:ℝ)^2 * (x*y) - a*b| ≤ 3*M*err := by
  have hx' : |(M:ℝ)*x| ≤ M := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    simpa using mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) M)
  have hy' : |(M:ℝ)*y| ≤ M := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    simpa using mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg (α := ℝ) M)
  have ha' : |a| ≤ 2*M := by
    have hh := abs_le.mp hx'
    have ht := abs_le.mp ha
    rw [abs_le]
    unfold err M at *
    push_cast at *
    constructor <;> linarith
  have h1 := mul_le_mul ha hy' (abs_nonneg _) (Nat.cast_nonneg _)
  have h2 := mul_le_mul ha' hb (abs_nonneg _) (by positivity)
  rw [← abs_mul] at h1 h2
  rw [show (M:ℝ)^2 * (x*y) - a*b =
      ((M:ℝ)*x-a)*((M:ℝ)*y) + a*((M:ℝ)*y-b) by ring]
  exact (abs_add_le _ _).trans (by linarith)

lemma area_error (p : TwoPlane F) (hu : Close v 1 p.u) (hv : Close v 2 p.v) (i j : Fin d) :
    |(M:ℝ)^2 * wedge (points p i) (points p j) - (crossN v i.val j.val).val| ≤ 6*M*err := by
  have hx (k) : |p.u k| ≤ 1 := abs_le_of_sq_le_sq
    ((entry_sq_le _ k).trans (by simp [p.uu])) zero_le_one
  have hy (k) : |p.v k| ≤ 1 := abs_le_of_sq_le_sq
    ((entry_sq_le _ k).trans (by simp [p.vv])) zero_le_one
  have h1 := product_error (hx i) (hy j) (hu i) (hv j)
  have h2 := product_error (hy i) (hx j) (hv i) (hu j)
  simp only [crossN,minus_val,prod_val,wedge,points,abs_le] at *
  constructor <;> linarith

private lemma lower_cross (p : TwoPlane F) (hu : Close v 1 p.u) (hv : Close v 2 p.v)
    (i j : Fin d) (h : lt (Z.mk (Nat.mul (Nat.mul M M) 2) 0)
      (times 100000000 (crossN v i.val j.val)) = true) :
    1/100000000 ≤ wedge (points p i) (points p j) := by
  rw [lt_val,times_val] at h
  have h1 := abs_le.mp (area_error p hu hv i j)
  norm_num [Z.val,M,err,Nat.mul_eq] at h h1
  linarith

private lemma edge_bounds (p : TwoPlane F) (hu : Close v 1 p.u) (hv : Close v 2 p.v)
    (i j : Fin d) (lo hi : Z) (h : crossBound v i.val j.val lo hi = true) :
    (lo.val-1)/1000000000000 < wedge (points p i) (points p j) ∧
      wedge (points p i) (points p j) < (hi.val+1)/1000000000000 := by
  simp only [crossBound,Bool.and_eq_true,lt_val,times_val,Nat.mul_eq,Nat.cast_mul] at h
  have h1 := abs_le.mp (area_error p hu hv i j)
  norm_num [M,err] at h h1
  constructor <;> linarith

private lemma increasing [NeZero d] {p : Fin d → ℝ × ℝ}
    (hw : ∀ i, 0 < wedge (p i) (p (i+1)))
    (hlo : ∀ i, i.val < d-2 → (p i).2 < 0)
    (hhi : ∀ i, d-2 ≤ i.val → 0 < (p i).2) :
    StrictMono fun i => Complex.arg (complexPoint (p i)) := by
  cases d with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ d =>
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    have h := hw i.castSucc
    rw [Fin.coeSucc_eq_succ] at h
    rcases lt_or_ge i.castSucc.val (d+1-2) with h₀|h₀
    · rcases lt_or_ge i.succ.val (d+1-2) with h₁|h₁
      · exact arg_lt_arg_of_im_neg (hlo _ h₀) (hlo _ h₁) h
      exact arg_lt_arg_of_im_neg_of_im_pos (hlo _ h₀) (hhi _ h₁)
    exact arg_lt_arg_of_im_pos (hhi _ h₀) (hhi _ (by simp at *; omega)) h

theorem ordered_rows [NeZero d] (hd : 4 ≤ d) {σ : ℕ → ℕ} (p : TwoPlane F)
    (hu : Close v 1 p.u) (hv : Close v 2 p.v)
    (ord : Equiv.Perm (Fin d)) (r : Fin d) (hσ : ∀ i : Fin d, σ i.val = (ord (i+r)).val)
    (h : checkSigns d v σ = true) :
    HasMargin (points p) ord (1/100000000) := by
  let τ := (Equiv.addRight r).trans ord
  have hh i :
      ((if i.val < d-2 then (v 2 (τ i).val).p + err < (v 2 (τ i).val).n
       else (v 2 (τ i).val).n + err < (v 2 (τ i).val).p)) ∧
      1/100000000 ≤ wedge (points p (τ i)) (points p (τ (i+1))) := by
    have ht := allN_spec h i
    rw [Bool.and_eq_true] at ht
    have he : Nat.mod (Nat.add i.val 1) d = (i+1).val := congrArg Fin.val (rotate_one hd i)
    rw [he,hσ,hσ] at ht
    refine ⟨?_,lower_cross p hu hv _ _ ht.2⟩
    split_ifs with hi <;>
      simpa only [Bool.cond_eq_ite,Nat.blt_eq,Nat.sub_eq,Nat.add_eq,hi,↓reduceIte,τ,
        Equiv.trans_apply,Equiv.coe_addRight] using ht.1
  have hl (i : Fin d) (h : i.val < d-2) : p.v (τ i) < 0 := by
    have ht := (hh i).1
    rw [ite_eq_left h,← Nat.cast_lt (α := ℝ),Nat.cast_add] at ht
    have h1 := abs_le.mp (hv (τ i))
    unfold Z.val M at *
    push_cast at *
    linarith
  have hr (i : Fin d) (h : d-2 ≤ i.val) : 0 < p.v (τ i) := by
    have ht := (hh i).1
    rw [ite_eq_right h.not_gt,← Nat.cast_lt (α := ℝ),Nat.cast_add] at ht
    have h1 := abs_le.mp (hv (τ i))
    unfold Z.val M at *
    push_cast at *
    linarith
  have hw (i) := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/100000000) (hh i).2
  refine ⟨angular_iff.mpr ⟨?_,τ,⟨r,Or.inl (fun _ => rfl)⟩,increasing
    (p := fun i => points p (τ i)) hw hl hr⟩,?_⟩
  · intro i
    obtain ⟨j,rfl⟩ := τ.surjective i
    intro h0
    have h := hw j
    simp [h0,wedge] at h
  intro i
  obtain ⟨k,rfl⟩ := (Equiv.addRight r).surjective i
  rw [rotate_one hd]
  apply le_trans _ (le_abs_self _)
  simpa only [τ,Equiv.trans_apply,Equiv.coe_addRight,add_right_comm k 1 r] using (hh k).2

theorem certified (hd : 4 ≤ d) {σ : ℕ → ℕ}
    (ord : Equiv.Perm (Fin d)) (r i j : Fin d)
    (hσ : ∀ i : Fin d, σ i.val = (ord (i+r)).val)
    (hi : i.val = d-2) (hj : j.val = d-1) {x y t u : ℕ} {lo up : Z}
    (ht : 1 < (t:ℝ)/M ∧ (t:ℝ)/M < 699)
    (hu : 701 < (u:ℝ)/M ∧ (u:ℝ)/M + 1 < y) (hxy : (x:ℝ)+3 ≤ y)
    (h : confirms d v t u x y σ lo up = true) :
    ∃ p : TwoPlane (pop d), Separated p 3 ∧ HasMargin (points p) ord (1/100000000) ∧
      (lo.val-1)/1000000000000 < wedge (points p i) (points p j) ∧
      wedge (points p i) (points p j) < (up.val+1)/1000000000000 := by
  have : NeZero d := ⟨by omega⟩
  simp only [confirms,Bool.and_eq_true,Nat.sub_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩ := h
  have hs : (pop d).IsSymm := symmetric _
  obtain ⟨a,_⟩ := Spectrum.exists_basis hs
    (laplacian_sortedEigenvalues_gap hs (positive h0) (by omega))
  obtain ⟨p,hsep,hU,hV⟩ := basis_control hd a h1 h2 h3 h4 h5 h6 h7 ht hu hxy
  rw [← hi,← hj] at h9
  exact ⟨p,hsep,ordered_rows hd p hU hV ord r hσ h8,edge_bounds p hU hV i j lo up h9⟩

end Audit
end CycleSpectral
