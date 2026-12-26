module
public import WindowEntropy.Column
public import WindowEntropy.Direction
public import WindowEntropy.Binary

/-! Expected information from a quadratic guarantee on legal windows. -/
@[expose] public noncomputable section
namespace WindowEntropy
open Finset Real

theorem profile_bounds (I : Input) (s : Fin I.n → ℕ) (hs : legal I s) (j : Fin I.L) :
    (∀ a,0 ≤ profile I s j a) ∧ ∑ a,profile I s j a=1 := by
  rw [hist_profile I s j hs]
  exact ⟨hist_nonneg _,hist_total _ I.positiveRows⟩

theorem information_energy (I : Input) (s : Fin I.n → ℕ) (hs : legal I s)
    (B : ℝ) (hb : 1<B) (big : ∀ a, 1/(I.q a:ℝ) ≤ B) :
    gamma B * deviation I s ≤ I.L*log 2*information I s ∧
      I.L*log 2*information I s ≤ deviation I s := by
  have hl := I.positiveWidth
  have q (a) : 0 < (I.q a:ℝ) := by exact_mod_cast I.qpos a
  rw [information,mul_div_cancel₀ _ (by positivity : (I.L:ℝ)*log 2 ≠ 0),deviation,mul_sum]
  have aux (j) := profile_bounds I s hs j
  have cap (j) (a) : profile I s j a/(I.q a:ℝ) ≤ B := by
    have p := single_le_sum (f:=profile I s j) (fun c _ => (aux j).1 c) (mem_univ a)
    rw [(aux j).2] at p
    exact (div_le_div_of_nonneg_right p (q a).le).trans (big a)
  have bnd j := kl_bounds (profile I s j) _ B hb (aux j).1 q (aux j).2
    (by exact_mod_cast I.qsum) (cap j)
  exact ⟨sum_le_sum fun j _ => (bnd j).1,sum_le_sum fun j _ => (bnd j).2⟩

theorem binary_profile {A : ℕ} (two : A=2) (p q : Fin A → ℝ)
    (pp : ∀ a,0 ≤ p a) (ps : ∑ a,p a=1) (qp : ∀ a,q a=1/2) :
    1/2*energy p q ≤ kl p q ∧ kl p q ≤ log 2 * energy p q := by
  subst A
  rw [Fin.sum_univ_two] at ps
  let u := p 0-p 1
  have h : |u| ≤ 1 := by
    rw [abs_le]
    unfold u
    constructor <;> linarith [pp 0,pp 1]
  have e : energy p q = u^2 := by
    rw [energy,Fin.sum_univ_two,qp,qp]
    unfold u
    rw [show p 1 = 1-p 0 by linarith]
    ring
  have g : kl p q = H u := by
    rw [kl,Fin.sum_univ_two,qp,qp,H]
    rw [show 1+u = 2*p 0 by unfold u; linarith,show 1-u = 2*p 1 by unfold u; linarith]
    rw [show p 0/(1/2)=2*p 0 by ring,show p 1/(1/2)=2*p 1 by ring]
    ring
  rw [e,g,one_div,inv_mul_eq_div]
  exact binary_bounds u h

theorem binary_energy (I : Input) (s : Fin I.n → ℕ) (hs : legal I s)
    (two : I.alphabet=2) (uniform : ∀ a,I.q a=1/2) :
    1/2 * deviation I s ≤ I.L*log 2*information I s ∧
      I.L*log 2*information I s ≤ log 2 * deviation I s := by
  have hl := I.positiveWidth
  rw [information,mul_div_cancel₀ _ (by positivity : (I.L:ℝ)*log 2 ≠ 0),deviation,mul_sum,mul_sum]
  have h j := profile_bounds I s hs j
  have bnd j := binary_profile two _ (fun a => (I.q a:ℝ)) (h j).1 (h j).2
    (fun a => by rw [uniform]; norm_num)
  exact ⟨sum_le_sum fun j _ => (bnd j).1,sum_le_sum fun j _ => (bnd j).2⟩

theorem expected_transfer {Ω : Type} [Fintype Ω] (I : Input) (s : Fin I.n → ℕ) (hs : legal I s)
    (out : Ω → Fin I.n → ℕ) (ok : ∀ w, legal I (out w))
    (a b c : ℝ) (pa : 0≤a) (pb : 0<b) (pc : 0≤c)
    (comparison : ∀ u, legal I u →
      a * deviation I u ≤ I.L*log 2*information I u ∧
      I.L*log 2*information I u ≤ b * deviation I u)
    (quality : c * Fintype.card Ω * deviation I s ≤ ∑ w, deviation I (out w)) :
    c*a/b * Fintype.card Ω * information I s ≤ ∑ w, information I (out w) := by
  have hl := I.positiveWidth
  have v := (comparison s hs).2
  have l := sum_le_sum (s:=univ) (fun w _ => (comparison _ (ok w)).1)
  rw [←mul_sum,←mul_sum] at l
  apply le_of_mul_le_mul_left _ (show 0 < (I.L:ℝ)*log 2*b by positivity)
  rw [show (I.L:ℝ)*log 2*b*(c*a/b * Fintype.card Ω * information I s) =
      c*a*Fintype.card Ω*(I.L*log 2*information I s) by field_simp]
  linarith [mul_le_mul_of_nonneg_left v (by positivity : 0 ≤ c*a*Fintype.card Ω),
    mul_le_mul_of_nonneg_left quality (by positivity : 0 ≤ b*a),mul_le_mul_of_nonneg_left l pb.le]
end WindowEntropy
