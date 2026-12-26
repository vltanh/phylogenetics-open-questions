module
public import WindowEntropy.Scalar

/-! Divergence comparison and rowwise extremal projections. -/
public section
noncomputable section
namespace WindowEntropy
open Finset

theorem divergence_phi {A : Type*} [Fintype A] (p q : A → ℝ)
    (qp : ∀ a,0<q a) (ps : ∑ a,p a=1) (qs : ∑ a,q a=1) :
    kl p q = ∑ a,q a*phi (p a/q a) := by
  unfold kl phi
  have term (a) : q a * (p a/q a*Real.log (p a/q a)-p a/q a+1) =
      p a*Real.log (p a/q a)-p a+q a := by field_simp [ne_of_gt (qp a)]
  simp_rw [term]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,ps,qs]
  ring

theorem kl_bounds {A : Type*} [Fintype A] (p q : A → ℝ) (B : ℝ)
    (hB : 1<B) (pp : ∀ a,0≤p a) (qp : ∀ a,0<q a)
    (ps : ∑ a,p a=1) (qs : ∑ a,q a=1) (hb : ∀ a,p a/q a≤B) :
    gamma B*energy p q≤kl p q ∧ kl p q≤energy p q := by
  rw [divergence_phi p q qp ps qs]
  unfold energy
  rw [Finset.mul_sum]
  have square (a) : (p a-q a)^2/q a=q a*(p a/q a-1)^2 := by field_simp [ne_of_gt (qp a)]
  simp_rw [square]
  constructor <;> apply Finset.sum_le_sum <;> intro a _
  · have h := (scalar_bounds B _ hB (div_nonneg (pp a) (qp a).le) (hb a)).1
    simpa [mul_left_comm,mul_assoc] using mul_le_mul_of_nonneg_left h (qp a).le
  · exact mul_le_mul_of_nonneg_left (scalar_bounds B _ hB (div_nonneg (pp a) (qp a).le) (hb a)).2 (qp a).le

theorem support_bound {d : Nat}
    (u U V : Space d) (D H : ℝ) (hd : 0≤D) (_hH : 0≤H)
    (decomp : u=(1+D)•U-D•V) (boundU : |inner ℝ u U|≤H)
    (boundV : |inner ℝ u V|≤H) : ‖u‖^2≤(1+2*D)*H := by
  calc
    ‖u‖^2=inner ℝ u u := (real_inner_self_eq_norm_sq u).symm
    _= (1+D)*inner ℝ u U-D*inner ℝ u V := by
      conv_lhs => rhs; rw [decomp]
      simp [inner_sub_right,real_inner_smul_right]
    _≤_ := by
      have x := (abs_le.mp boundU).2
      have y := (abs_le.mp boundV).1
      nlinarith [mul_le_mul_of_nonneg_left x (show 0≤1+D by linarith),
        mul_le_mul_of_nonneg_left y hd]

theorem projected_energy {d : Nat} (u S : Space d) (K : ℝ) (nonneg : 0≤K)
    (witness : ‖u‖^2≤K*|inner ℝ u S|) : ‖u‖^2≤K^2*‖S‖^2 := by
  have h : |inner ℝ u S|≤‖u‖*‖S‖ := abs_real_inner_le_norm u S
  have hp := witness.trans (mul_le_mul_of_nonneg_left h nonneg)
  by_cases zero : ‖u‖=0
  · rw [zero, zero_pow (by decide : 2 ≠ 0)]; positivity
  have hu : 0<‖u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm zero)
  have bound : ‖u‖≤K*‖S‖ := by
    apply le_of_mul_le_mul_left (a := ‖u‖) _ hu
    nlinarith
  nlinarith [mul_self_le_mul_self (norm_nonneg _) bound]

theorem orthogonal_row_mass (P : ℕ) (v : Fin P → ℝ) (unit : ∑ i,(v i)^2=1) :
    (∑ i,|v i|)^2≤P := by
  have hs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin P))
    (fun i => |v i|) (fun _ => (1:ℝ))
  simpa [sq_abs,unit] using hs

theorem row_high {α : Type} (A : Finset α) (f g : α → ℝ) (L H K : ℝ)
    (lo : ∀ x ∈ A, L ≤ f x) (hi : ∀ x ∈ A, f x ≤ H) (le : L ≤ H)
    (aff : ∑ x∈A, g x = 1) (mass : ∑ x∈A, |g x| ≤ K) :
    ∑ x∈A, g x * f x ≤ (1+K)/2*H - (K-1)/2*L := by
  have u : ∑ x∈A, g x * f x ≤ ∑ x∈A, (g x * ((H+L)/2) + |g x| * ((H-L)/2)) := by
    refine sum_le_sum fun x hx => ?_
    rcases le_total 0 (g x) with h|h
    · rw [abs_of_nonneg h]
      linarith [mul_le_mul_of_nonneg_left (hi x hx) h]
    rw [abs_of_nonpos h]
    linarith [mul_le_mul_of_nonpos_left (lo x hx) h]
  rw [sum_add_distrib,←sum_mul,←sum_mul,aff] at u
  linarith [mul_le_mul_of_nonneg_right mass (by linarith : 0 ≤ (H-L)/2)]

theorem directional_decoder {n d : Nat} (rows : Fin n → Finset (Space d))
    (live : ∀ i,(rows i).Nonempty) (lambda : (i : Fin n) → Space d → ℝ) (K : ℝ)
    (hK : 1≤K) (affine : ∀ i,∑ v∈rows i,lambda i v=1)
    (mass : ∀ i,∑ v∈rows i,|lambda i v|≤K)
    (u : Space d) (hu : u=∑ i,∑ v∈rows i,lambda i v • v) :
    ∃ S, feasible rows S ∧ ‖u‖^2≤K^2*‖S‖^2 := by
  choose hi hhi bound using fun i => (rows i).exists_max_image (inner ℝ u) (live i)
  choose lo hlo lower using fun i => (rows i).exists_min_image (inner ℝ u) (live i)
  let A := ∑ i, hi i
  let B := ∑ i, lo i
  have h : ‖u‖^2 ≤ (1+K)/2*inner ℝ u A - (K-1)/2*inner ℝ u B := by
    rw [←real_inner_self_eq_norm_sq]
    conv_lhs => rhs; rw [hu]
    unfold A B
    simp only [inner_sum,real_inner_smul_right,mul_sum,←sum_sub_distrib]
    exact sum_le_sum fun i _ => row_high (rows i) (inner ℝ u) (lambda i) _ _ _
      (lower i) (bound i) (lower i _ (hhi i)) (affine i) (mass i)
  have pick : ∃ S, feasible rows S ∧ inner ℝ u A ≤ |inner ℝ u S| ∧ -inner ℝ u B ≤ |inner ℝ u S| := by
    rcases le_total |inner ℝ u A| |inner ℝ u B| with le|le
    · exact ⟨B,⟨lo,hlo,rfl⟩,(le_abs_self _).trans le,neg_le_abs _⟩
    exact ⟨A,⟨hi,hhi,rfl⟩,le_abs_self _,(neg_le_abs _).trans le⟩
  obtain ⟨S,f,h₁,h₂⟩ := pick
  refine ⟨S,f,projected_energy u S K (by linarith) ?_⟩
  linarith [mul_le_mul_of_nonneg_left h₁ (by linarith : 0 ≤ (1+K)/2),
    mul_le_mul_of_nonneg_left h₂ (by linarith : 0 ≤ (K-1)/2)]
end WindowEntropy
