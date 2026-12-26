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

open Finset Real
open scoped Classical
variable {n m k d T r : ℕ} {P : Key n m k r → ℕ} {δ ε : ℝ}

theorem correlation (p q a b n : ℕ) (hp : 0<p) (hq : 0<q) (co : p.Coprime q) :
    |∑ i ∈ range n, signal p (a+i)*signal q (b+i)| ≤ (n:ℝ)/(p*q)+p*q :=
  WindowEntropy.correlation p q a b n hp hq co

theorem primes_code (ι : Type) [Fintype ι] (δ : ℝ) (h : 0 < δ) :
    ∃ (P : ι → ℕ) (T : ℕ), GoodCode P T δ :=
  WindowEntropy.primes_code ι δ h

theorem parameters (G : Game n m k d) (ε : ℝ) (pos : 0<ε) :
    ∃ (r : ℕ) (δ : ℝ), 0<r ∧ 0<δ ∧ Budget n m k d r δ ε :=
  WindowEntropy.parameters G ε pos

theorem power_information (G : Game n m k d) (P : Key n m k r → ℕ) (hr : 0<r) (ht : 0<T)
    (s : Row n r → ℕ) (ok : Admissible m k T s) :
    totalPower G P T s ≤ weight (encode G P T hr ht) * information (encode G P T hr ht) (positions s) ∧
    weight (encode G P T hr ht) * information (encode G P T hr ht) (positions s) ≤
      2*Real.log 2 * totalPower G P T s :=
  WindowEntropy.power_information G P hr ht s ok

theorem entropy_gap (G : Game n m k d) (hr : 0<r) (good : GoodCode P T δ)
    (b : Budget n m k d r δ ε) :
    let I := encode G P T hr good.1
    (Perfect G → ∃ u, legal I u ∧ (1-ε)*T*scale m d r ≤ weight I * information I u) ∧
    (Sparse G ε → ∀ u, legal I u → weight I * information I u ≤ 6*ε*T*scale m d r) :=
  WindowEntropy.entropy_gap G hr good b

theorem binary_reduction (G : Game n m k d) (ε : ℝ) (pos : 0<ε) :
    ∃ (I : Input) (Z : ℝ), I.alphabet=2 ∧ (∀ a,I.q a=1/2) ∧ 0<Z ∧
      (Perfect G → ∃ u, legal I u ∧ (1-ε)*Z ≤ weight I * information I u) ∧
      (Sparse G ε → ∀ u, legal I u → weight I * information I u ≤ 6*ε*Z) :=
  WindowEntropy.binary_reduction G ε pos

theorem threshold_no (G : Game n m k d) (good : GoodCode P T δ) (b : Budget n m k d r δ ε)
    (h : Sparse G ε) (s : Row n r → ℕ) :
    totalPower G P T s ≤ 3*ε*T*scale m d r :=
  WindowEntropy.threshold_no G good b h s

theorem threshold_yes {Ω : Type} [Fintype Ω] (G : Game n m k d)
    (hr : 0<r) (good : GoodCode P T δ) (b : Budget n m k d r δ ε)
    (ρ : ℝ) (pos : 0 < ρ) (small : ρ ≤ 1) (eps : ε ≤ ρ/48)
    (out : Ω → Row n r → ℕ) (legalOut : ∀ w, Admissible m k T (out w))
    (perfect : Perfect G)
    (quality : let I := encode G P T hr good.1
               ∀ u, legal I u → ρ * Fintype.card Ω * information I u ≤
                 ∑ w, information I (positions (out w))) :
    (ρ/16)*Fintype.card Ω ≤
      ((univ.filter (fun w => 3*ε*T*scale m d r < totalPower G P T (out w))).card:ℝ) :=
  WindowEntropy.threshold_yes G hr good b ρ pos small eps out legalOut perfect quality

theorem information_energy (I : Input) (s : Fin I.n → ℕ) (hs : legal I s)
    (B : ℝ) (hb : 1<B) (big : ∀ a, 1/(I.q a:ℝ) ≤ B) :
    gamma B * deviation I s ≤ I.L*log 2*information I s ∧
      I.L*log 2*information I s ≤ deviation I s :=
  WindowEntropy.information_energy I s hs B hb big

theorem binary_energy (I : Input) (s : Fin I.n → ℕ) (hs : legal I s)
    (two : I.alphabet=2) (uniform : ∀ a,I.q a=1/2) :
    1/2 * deviation I s ≤ I.L*log 2*information I s ∧
      I.L*log 2*information I s ≤ log 2 * deviation I s :=
  WindowEntropy.binary_energy I s hs two uniform

theorem expected_transfer {Ω : Type} [Fintype Ω] (I : Input) (s : Fin I.n → ℕ) (hs : legal I s)
    (out : Ω → Fin I.n → ℕ) (ok : ∀ w, legal I (out w))
    (a b c : ℝ) (pa : 0≤a) (pb : 0<b) (pc : 0≤c)
    (comparison : ∀ u, legal I u →
      a * deviation I u ≤ I.L*log 2*information I u ∧
      I.L*log 2*information I u ≤ b * deviation I u)
    (quality : c * Fintype.card Ω * deviation I s ≤ ∑ w, deviation I (out w)) :
    c*a/b * Fintype.card Ω * information I s ≤ ∑ w, information I (out w) :=
  WindowEntropy.expected_transfer I s hs out ok a b c pa pb pc comparison quality

theorem machine_transfer (restrict : Input → Prop) (a b c : Input → ℝ) (random : Bool)
    (bounds : ∀ I, restrict I → 0 ≤ a I ∧ 0 < b I ∧ 0 ≤ c I)
    (comparison : ∀ I, restrict I → ∀ u, legal I u →
      a I * deviation I u ≤ I.L*Real.log 2*information I u ∧
      I.L*Real.log 2*information I u ≤ b I * deviation I u)
    (algorithm : quadraticMachine restrict c random) :
    approximation restrict (fun I => c I*a I/b I) random :=
  WindowEntropy.machine_transfer restrict a b c random bounds comparison algorithm

theorem column_order (x y : Fin n → Fin A) (hn : 0<n) (q : Fin A → ℝ) (qp : ∀ a,0<q a)
    (pick : ∀ i, hist x (x i)/q (x i) ≤ hist x (y i)/q (y i)) :
    kl (hist x) q ≤ kl (hist y) q :=
  WindowEntropy.column_order x y hn q qp pick

theorem column_ratio (I : Input) (s : Fin I.n → ℕ) (hs : legal I s)
    (u : Fin I.L → Fin I.n → ℕ) (hu : ∀ j, legal I (u j))
    (pick : ∀ j i, let f := fun a => profile I s j a / (I.q a:ℝ);
                    f (observed I s j hs i) ≤ f (observed I (u j) j (hu j) i)) :
    ∃ j, 1/(I.L:ℝ)*information I s ≤ information I (u j) :=
  WindowEntropy.column_ratio I s hs u hu pick

end WindowEntropyChallenge
