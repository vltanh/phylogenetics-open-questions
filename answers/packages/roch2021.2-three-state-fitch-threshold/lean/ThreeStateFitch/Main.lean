import ThreeStateFitch.Lipschitz
import ThreeStateFitch.Persistence

namespace ThreeStateFitch
noncomputable section

set_option maxHeartbeats 740000 in
lemma local_signal_growth {r w θ ε : ℝ} {m : Message}
    (hs : equilibriumData r w) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hε : 0 ≤ ε) (hm : good m) (hbase : baseDistance r m ≤ ε)
    (hsmall : signal w m ≤ ε) :
    (θ*multiplier r w-20*ε)*signal w m ≤ signal w (next θ m) := by
  rcases hs with ⟨hr,hr',hroot,hw,hw',hwroot⟩
  have hper := perron_identities ⟨hr,hr',hroot,hw,hw',hwroot⟩
  dsimp at hper
  have hw0 : 0 ≤ w := by linarith
  have he := hm.2.1
  have hed := hm.2.2.1
  have hd : 0 ≤ d m := le_trans he hed
  have hL := signal_nonneg hw0 hm
  have hdL : d m ≤ signal w m := by
    unfold signal
    linarith [mul_nonneg hw0 he]
  have heL : e m ≤ signal w m := le_trans hed hdL
  have habx : |x m-x (equilibrium r)| ≤ ε := (le_max_left _ _).trans hbase
  have haby : |y m-y (equilibrium r)| ≤ ε :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hbase
  have habz : |z m-z (equilibrium r)| ≤ ε :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hbase
  have hbx := (abs_le.mp habx).1
  have hby := (abs_le.mp haby).1
  have hbz := (abs_le.mp habz).1
  have hwx : -ε ≤ w*(x m-x (equilibrium r)) := by
    have h1 := mul_le_mul_of_nonneg_left hbx hw0
    have h2 : w*ε ≤ ε := mul_le_of_le_one_left hε hw'
    nlinarith
  have hwyz : -2*ε ≤ w*((y m-y (equilibrium r))+(z m-z (equilibrium r))) := by
    have h1 := mul_le_mul_of_nonneg_left (show -2*ε ≤
      (y m-y (equilibrium r))+(z m-z (equilibrium r)) by linarith) hw0
    have h2 : w*ε ≤ ε := mul_le_of_le_one_left hε hw'
    nlinarith
  let A := (x m-x (equilibrium r))+2*(y m-y (equilibrium r))+
    (z m-z (equilibrium r))+w*(x m-x (equilibrium r))
  let B := (x m-x (equilibrium r))+(y m-y (equilibrium r))+
    w*((y m-y (equilibrium r))+(z m-z (equilibrium r)))
  have hA : -5*ε ≤ A := by dsimp [A]; linarith
  have hB : -4*ε ≤ B := by dsimp [B]; linarith
  have hlin : -9*ε*signal w m ≤ A*d m+B*e m := by
    have h1 := mul_le_mul_of_nonneg_right hA hd
    have h2 := mul_le_mul_of_nonneg_right hB he
    have h3 := mul_le_mul_of_nonneg_left hdL (by positivity : 0 ≤ 5*ε)
    have h4 := mul_le_mul_of_nonneg_left heL (by positivity : 0 ≤ 4*ε)
    linarith only [h1,h2,h3,h4]
  have hlinθ : -18*ε*signal w m ≤ 2*θ*(A*d m+B*e m) := by
    have h1 := mul_le_mul_of_nonneg_left hlin (by positivity : 0 ≤ 2*θ)
    have h2 := mul_nonneg (sub_nonneg.mpr hθ') (mul_nonneg hε hL)
    linarith only [h1,h2]
  let Q := (1-2*w)*(d m)^2+2*d m*e m+(2-w)*(e m)^2
  have hQ : -(d m)^2 ≤ Q := by
    have hcoef1 : 0 ≤ 2-2*w := by linarith
    have hcoef2 : 0 ≤ 2-w := by linarith
    have h1 : 0 ≤ (2-2*w)*(d m)^2 := by positivity
    have h2 : 0 ≤ 2*d m*e m := by positivity
    have h3 : 0 ≤ (2-w)*(e m)^2 := by positivity
    dsimp [Q]
    linarith only [h1,h2,h3]
  have hθsq : θ^2 ≤ 1 := by nlinarith [mul_nonneg hθ (sub_nonneg.mpr hθ')]
  have hdLsq : (d m)^2 ≤ (signal w m)^2 := by nlinarith [sq_nonneg (signal w m-d m)]
  have hQθ : -(signal w m)^2 ≤ θ^2*Q := by
    have h1 := mul_le_mul_of_nonneg_left hQ (sq_nonneg θ)
    have h2 := mul_le_mul_of_nonneg_right hθsq (sq_nonneg (d m))
    linarith only [h1,h2,hdLsq]
  have hLs : (signal w m)^2 ≤ ε*signal w m := by
    linarith only [mul_nonneg hL (sub_nonneg.mpr hsmall)]
  have hid : signal w (next θ m) =
      θ*multiplier r w*signal w m+2*θ*(A*d m+B*e m)+θ^2*Q/3 := by
    dsimp only [signal,A,B,Q]
    rw [d_next,e_next]
    linear_combination (θ*d m)*hper.1 + (θ*e m)*hper.2.1
  linarith only [hid,hlinθ,hLs,hQθ,mul_nonneg hε hL]

lemma local_signal_nondecrease {r w θ ε : ℝ} {m : Message}
    (hs : equilibriumData r w) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hε : 0 ≤ ε) (hm : good m) (hbase : baseDistance r m ≤ ε)
    (hsmall : signal w m ≤ ε) (hgap : 100*ε ≤ θ*multiplier r w-1) :
    signal w m ≤ signal w (next θ m) := by
  have h := local_signal_growth hs hθ hθ' hε hm hbase hsmall
  have hL := signal_nonneg (w := w) (by linarith [hs.2.2.2.1]) hm
  have hmargin : 0 ≤ (θ*multiplier r w-20*ε-1)*signal w m := by
    exact mul_nonneg (by linarith) hL
  nlinarith

/-- The finite-block argument proving persistence. Its hypotheses concern the
actual polynomial map and an explicit blind contraction certificate. -/
theorem uniform_signal {r w θ : ℝ} (hs : equilibriumData r w)
    (hθ : 0 < θ) (hθ' : θ ≤ 1) (hcritical : 1 < θ*multiplier r w) :
    ∃ c > 0, ∀ n, c ≤ signal w (trajectory θ n) := by
  let ε := (θ*multiplier r w-1)/100
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one
    (show 0 < ε/400 by positivity) (show (99/100:ℝ) < 1 by norm_num)
  let K := N+1
  let M := θ/12
  let σ := ε/(2*(32:ℝ)^K)
  let δ := M^K*σ
  let L : ℕ → ℝ := fun n => signal w (trajectory θ n)
  have hM : 0 < M := by dsimp [M]; positivity
  have hM1 : M ≤ 1 := by dsimp [M]; linarith
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hσe : σ ≤ ε := by
    have hp : (1:ℝ) ≤ (32:ℝ)^K := one_le_pow₀ (by norm_num)
    dsimp [σ]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  have hδσ : δ ≤ σ := by
    have hp : M^K ≤ 1 := pow_le_one₀ hM.le hM1
    dsimp [δ]
    exact mul_le_of_le_one_left hσ.le hp
  have hg : ∀ n, good (trajectory θ n) := trajectory_good hθ.le hθ'
  have hstep : ∀ n, M*L n ≤ L (n+1) := by
    intro n
    exact signal_next_lower hθ.le hθ' (by linarith [hs.2.2.2.1])
      hs.2.2.2.2.1 (hg n)
  have hsmall : ∀ n, K ≤ n → L n ≤ δ → L n ≤ L (n+1) := by
    intro n hn hLn
    let j := n-K
    have hj : j+K=n := by dsimp [j]; omega
    have hshift : M^K*L j ≤ L n := by
      have h := scalar_power_lower (fun k => L (j+k)) M hM.le
        (fun k => by simpa [Nat.add_assoc] using hstep (j+k)) K
      simpa [hj] using h
    have hLj : L j ≤ σ := by
      apply (mul_le_mul_iff_right₀ (pow_pos hM K)).mp
      exact hshift.trans hLn
    have hclose := iterate_close hθ.le hθ'
      (signal_nonneg (w := w) (by linarith [hs.2.2.2.1]) (hg j))
      (hg j) (blind_good (hg j))
      (blind_close (w := w) (by linarith [hs.2.2.2.1]) (hg j)) K
    have hiter : iterate θ K (trajectory θ j)=trajectory θ n := by
      rw [trajectory_iterate,← iterate_add,trajectory_iterate]
      congr 1
      omega
    rw [hiter] at hclose
    have hbase := baseDistance_close (r := r) hclose
    have hblind := blind_uniform_bound hs.1 hs.2.1 hs.2.2.1 hθ.le hθ' (hg j) N
    have heps : (32:ℝ)^K*L j ≤ ε/2 := by
      have h := mul_le_mul_of_nonneg_left hLj (by positivity : 0 ≤ (32:ℝ)^K)
      have hid : (32:ℝ)^K*σ=ε/2 := by dsimp [σ]; field_simp
      linarith
    have hnear : baseDistance r (trajectory θ n) ≤ ε := by
      have hnum : 200*(99/100:ℝ)^N < ε/2 := by nlinarith
      change baseDistance r (iterate θ K (blind (trajectory θ j))) ≤ _ at hblind
      dsimp [L] at heps
      linarith
    have hLnε : signal w (trajectory θ n) ≤ ε := hLn.trans (hδσ.trans hσe)
    have hgap : 100*ε ≤ θ*multiplier r w-1 := by dsimp [ε]; linarith
    exact local_signal_nondecrease hs hθ.le hθ' hε.le (hg n) hnear hLnε hgap
  have hL0 : 0 < L 0 := by norm_num [L,trajectory,initial,signal,d,e]
  exact scalar_persistence L K M δ hM hM1 hδ hL0 hstep hsmall

/-- Genuine exact-leaf reconstruction for every depth, with ordinary uniform
Fitch tie-breaking. This is a one-sided threshold theorem for three states. -/
theorem three_state_reconstruction {r w θ : ℝ} (hs : equilibriumData r w)
    (hθ : 0 < θ) (hθ' : θ ≤ 1) (hcritical : 1 < θ*multiplier r w) :
    ∃ η > 0, ∀ n, 1/3+η ≤ accuracy (treeLaw θ n) := by
  obtain ⟨c,hc,hcAll⟩ := uniform_signal hs hθ hθ' hcritical
  refine ⟨c/3,by positivity,?_⟩
  intro n
  have hg := trajectory_good hθ.le hθ' n
  have h := hcAll n
  have he := hg.2.1
  have hd : 0 ≤ d (trajectory θ n) := le_trans he hg.2.2.1
  have hwe : w*e (trajectory θ n) ≤ e (trajectory θ n) :=
    mul_le_of_le_one_left he hs.2.2.2.2.1
  rw [treeLaw_eq,accuracy_formula hg.1.2.2.2.2.2]
  unfold signal at h
  linarith

end
end ThreeStateFitch
