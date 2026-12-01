module
public import WindowEntropy.Results
public section
noncomputable section

namespace WindowEntropyChallenge
open WindowEntropy

theorem divergence_phi {A : Type*} [Fintype A] (p q : A → ℝ)
    (qp : ∀ a,0<q a) (ps : ∑ a,p a=1) (qs : ∑ a,q a=1) :
    kl p q = ∑ a,q a*phi (p a/q a) := by
  exact WindowEntropy.divergence_phi p q qp ps qs

theorem scalar_bounds (B z : ℝ) (hB : 1<B) (hz : 0≤z) (upper : z≤B) :
    gamma B*(z-1)^2≤phi z ∧ phi z≤(z-1)^2 := by
  exact WindowEntropy.scalar_bounds B z hB hz upper

theorem kl_bounds {A : Type*} [Fintype A] (p q : A → ℝ) (B : ℝ)
    (hB : 1<B) (pp : ∀ a,0≤p a) (qp : ∀ a,0<q a)
    (ps : ∑ a,p a=1) (qs : ∑ a,q a=1) (hb : ∀ a,p a/q a≤B) :
    gamma B*energy p q≤kl p q ∧ kl p q≤energy p q := by
  exact WindowEntropy.kl_bounds p q B hB pp qp ps qs hb

theorem binary_bounds (u : ℝ) (hu : |u|≤1) :
    u^2/2 ≤ ((1+u)*Real.log (1+u)+(1-u)*Real.log (1-u))/2 ∧
    ((1+u)*Real.log (1+u)+(1-u)*Real.log (1-u))/2 ≤ Real.log 2*u^2 := by
  exact WindowEntropy.binary_bounds u hu

theorem walsh_point (b : Nat) (a x : Finset (Fin b)) :
    coeff (fun j => walsh x j) a = if a=x then 1 else 0 := by
  exact WindowEntropy.walsh_point b a x

theorem affine_coefficients (b : Nat) (s : Finset (Fin b) → ℝ)
    (one : s ∅=1) (signs : ∀ j, |s j|=1) :
    (∑ a,coeff s a)=1 ∧ (∑ a,(coeff s a)^2)=1 ∧
    (∑ a,|coeff s a|)^2 ≤ (2:ℝ)^b := by
  exact WindowEntropy.affine_coefficients b s one signs

theorem support_bound {d : Nat}
    (u U V : Space d) (D H : ℝ) (hd : 0≤D) (hH : 0≤H)
    (decomp : u=(1+D)•U-D•V) (boundU : |inner ℝ u U|≤H)
    (boundV : |inner ℝ u V|≤H) : ‖u‖^2≤(1+2*D)*H := by
  exact WindowEntropy.support_bound u U V D H hd hH decomp boundU boundV

theorem projected_energy {d : Nat} (u S : Space d) (K : ℝ) (nonneg : 0≤K)
    (witness : ‖u‖^2≤K*|inner ℝ u S|) : ‖u‖^2≤K^2*‖S‖^2 := by
  exact WindowEntropy.projected_energy u S K nonneg witness

theorem orthogonal_row_mass (P : ℕ) (v : Fin P → ℝ) (unit : ∑ i,(v i)^2=1) :
    (∑ i,|v i|)^2≤P := by
  exact WindowEntropy.orthogonal_row_mass P v unit

theorem directional_decoder {n d : Nat} (rows : Fin n → Finset (Space d))
    (live : ∀ i,(rows i).Nonempty) (lambda : (i : Fin n) → Space d → ℝ) (K : ℝ)
    (hK : 1≤K) (affine : ∀ i,∑ v∈rows i,lambda i v=1)
    (mass : ∀ i,∑ v∈rows i,|lambda i v|≤K)
    (u : Space d) (hu : u=∑ i,∑ v∈rows i,lambda i v • v) :
    ∃ S, feasible rows S ∧ ‖u‖^2≤K^2*‖S‖^2 := by
  exact WindowEntropy.directional_decoder rows live lambda K hK affine mass u hu

theorem entropy_approx (η : ℚ) (pos : 0 < η) (small : (η:ℝ)<2/Real.pi) :
    approximation (fun I => 2≤I.alphabet)
      (fun I => (2/Real.pi-η)*gamma (R I)/loss I) true := by
  exact WindowEntropy.entropy_approx η pos small

theorem two_binary (η : ℚ) (pos : 0 < η) (small : (η:ℝ)<2/Real.pi) :
    approximation (fun I => I.alphabet=2 ∧ (∀ a,I.q a=1/2) ∧ largest I≤2)
      (fun _ => (2/Real.pi-η)/(2*Real.log 2)) true := by
  exact WindowEntropy.two_binary η pos small

theorem column_guarantee (A : Nat) :
    approximation (fun I => I.alphabet=A) (fun I => 1/(I.L:ℝ)) false := by
  exact WindowEntropy.column_guarantee A

end WindowEntropyChallenge
