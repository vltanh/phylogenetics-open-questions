import ThreeStateFitch.Main
import ThreeStateFitch.Tube
import ThreeStateFitch.ThresholdBounds

/-! Reconstruction below the linear-instability boundary and at equality.
These conclusions concern the actual seven-set stochastic law at every height. -/
namespace ThreeStateFitch
noncomputable section

/-- A rational sufficient condition: theta>=19/25, or conservation q>=21/25.
The explicit 9/20 bound is used only on the certified finite parameter interval. -/
theorem rational_reconstruction {θ : ℝ}
    (hlo : 19/25 ≤ θ) (hhi : θ ≤ 1) :
    ∃ η > 0, ∀ n, 1/3+η ≤ accuracy (treeLaw θ n) := by
  by_cases hinterval : θ ≤ 61/80
  · refine ⟨7/60,by norm_num,?_⟩
    intro n
    have h := parameter_interval_accuracy hlo hinterval n
    linarith
  · obtain ⟨r,w,hs⟩ := equilibriumData_exists
    have hθ : 0 < θ := by linarith
    have hk := (multiplier_rational_bounds hs).1
    have hk0 : 0 < multiplier r w := by linarith
    have ht : 61/80 < θ := lt_of_not_ge hinterval
    have hmul := mul_lt_mul_of_pos_right ht hk0
    have hcritical : 1 < θ*multiplier r w := by nlinarith
    exact three_state_reconstruction hs hθ hhi hcritical

/-- The linear criterion is not necessary: the rational left endpoint lies
strictly below it while retaining an explicit positive all-height advantage. -/
theorem linear_boundary_not_necessary {r w : ℝ} (hs : equilibriumData r w) :
    (19/25:ℝ)*multiplier r w < 1 ∧
      ∀ n, (9/20:ℝ) ≤ accuracy (treeLaw (19/25) n) := by
  constructor
  · have h := (multiplier_rational_bounds hs).2
    nlinarith
  · intro n
    exact parameter_interval_accuracy (by norm_num) (by norm_num) n

/-- All-height reconstruction holds at the linear critical value. -/
theorem critical_accuracy {r w : ℝ} (hs : equilibriumData r w) (n : ℕ) :
    (9/20:ℝ) ≤ accuracy (treeLaw (1/multiplier r w) n) := by
  have hk := multiplier_rational_bounds hs
  have hk0 : 0 < multiplier r w := by linarith [hk.1]
  have hlo : (19/25:ℝ) ≤ 1/multiplier r w := by
    apply (le_div_iff₀ hk0).mpr
    nlinarith [hk.2]
  have hhi : 1/multiplier r w ≤ (61/80:ℝ) := by
    apply (div_le_iff₀ hk0).mpr
    nlinarith [hk.1]
  exact parameter_interval_accuracy hlo hhi n

private def potential (H X Y D E : ℝ) : ℝ :=
  D*(H - (36867457*X + 23597293*Y)/100000000) +
  E*((89551256*H - 52351765*X - 30222695*Y)/100000000) +
  (581437*D^2 + 19391568*D*E + 38364544*E^2)/100000000

private def imagePotential (t H X Y Z D E : ℝ) : ℝ :=
  potential (H^2)
    (3*(X^2+4*X*Y+2*X*Z+2*Y^2+2*t^2*(D^2+2*D*E-E^2)/9))
    (3*(2*X^2+Y^2+2*Y*Z+2*t^2*(E^2-D^2)/9))
    (2*t*((X+2*Y+Z)*D+(X+Y)*E)+t^2*(D^2+2*D*E+2*E^2)/3)
    (2*t*(X*D+(Y+Z)*E)-t^2*(2*D^2+E^2)/3)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 12000 in
private lemma contraction_certificate (u v a b z : ℝ)
    (pu : 0 ≤ u) (pv : 0 ≤ v) (pa : 0 ≤ a) (pb : 0 ≤ b) (pz : 0 ≤ z)
    (ps : 0 ≤ 2*a/3 - b/3 + 2*u/3) (pt : 0 ≤ a + b + u + 3*v - 5*z) :
    imagePotential (1887/2500) (a+b+u+3*v+z) ((a+u+v)/3) ((b+2*v)/3) z (u+v) v ≤
      (9999/10000)*(a+b+u+3*v+z)^2 *
        potential (a+b+u+3*v+z) (a+u+v) (b+2*v) (u+v) v := by
  apply sub_nonneg.mp
  calc
    0 ≤ (((((((u^2)*(-801663*a/20000000 - 2332379*b/100000000 + 9400811*u/50000000 + 1406273*v/12500000 + 7843207*z/100000000)^2 +
      (u*v)*(-1163*a/100000000 - 129*b/781250 + 27197*u/100000000 + 21527*v/100000000 + 20633*z/100000000)^2) +
      ((u*v)*(-2360201*a/100000000 + 4752207*b/100000000 + 563351*u/3125000 - 14172459*v/100000000 - 2653121*z/50000000)^2 +
      ((a*u)*(-5824939*a/100000000 + 6205269*b/25000000 + 7056553*u/25000000 - 523349*v/2500000 - 1743367*z/5000000)^2 +
      (b*u)*(1059619*a/50000000 - 966599*b/10000000 + 9307591*u/100000000 - 5986069*v/100000000 + 2519597*z/20000000)^2))) +
      (((b*u)*(3462543*a/50000000 - 2503851*b/12500000 - 38105429*u/100000000 + 393527*v/1562500 + 2358629*z/10000000)^2 +
      ((u*z)*(3527*a/100000000 + 5703*b/100000000 + 13751*u/100000000 + 16111*v/100000000 - 14053*z/50000000)^2 +
      (u*z)*(-2314879*a/12500000 + 3663099*b/12500000 + 3317211*u/50000000 - 27479987*v/100000000 - 8882979*z/100000000)^2)) +
      ((u*z)*(-8897567*a/100000000 + 1477867*b/6250000 - 65382919*u/100000000 + 5183861*v/25000000 - 8210981*z/50000000)^2 +
      ((u*(2*a/3 - b/3 + 2*u/3))*(3331*a/100000000 - 1659*b/10000000 - 15211*u/100000000 + 9079*v/100000000 + 6207*z/25000000)^2 +
      (u*(2*a/3 - b/3 + 2*u/3))*(1331*a/20000000 - 17*b/3125000 - 27199*u/100000000 - 1369*v/3125000 - 1901*z/100000000)^2)))) +
      ((((u*(a + b + u + 3*v - 5*z))*(583857*a/50000000 - 1120317*b/20000000 - 2461329*u/50000000 + 66723*v/50000000 + 1315183*z/50000000)^2 +
      ((u*(a + b + u + 3*v - 5*z))*(-48791*a/20000000 + 6828061*b/50000000 - 1453867*u/100000000 - 2140531*v/50000000 + 6671619*z/25000000)^2 +
      (u*(a + b + u + 3*v - 5*z))*(6382457*a/100000000 + 11306879*b/100000000 - 23696697*u/100000000 - 2380309*v/3125000 - 19237869*z/100000000)^2)) +
      ((v^2)*(3235219*a/20000000 - 28578169*b/100000000 + 7243769*u/100000000 - 2198789*v/10000000 + 19030233*z/100000000)^2 +
      ((a*v)*(-217*a/100000000 - 1699*b/20000000 + 17637*u/100000000 + 40771*v/100000000 - 387*z/20000000)^2 +
      (a*v)*(-2039287*a/25000000 + 1358221*b/6250000 + 10754721*u/20000000 - 20559191*v/100000000 - 37555033*z/100000000)^2))) +
      (((b*v)*(2329*a/25000000 - 5793*b/20000000 + 7919*u/25000000 - 7799*v/50000000 + 12237*z/50000000)^2 +
      ((b*v)*(651859*a/50000000 - 1637397*b/25000000 - 807527*u/100000000 + 4613153*v/25000000 + 4558013*z/100000000)^2 +
      (b*v)*(1627119*a/12500000 - 24408773*b/100000000 - 80160369*u/100000000 - 13114829*v/50000000 + 2659451*z/5000000)^2)) +
      ((v*z)*(-7257*a/100000000 - 6151*b/100000000 - 6981*u/25000000 + 30363*v/100000000 + 5881*z/25000000)^2 +
      ((v*z)*(-21433209*a/50000000 + 48297851*b/100000000 - 4259109*u/100000000 - 4589907*v/100000000 + 136539*z/50000000)^2 +
      (v*z)*(5441463*a/10000000 + 22255721*b/100000000 - 45592431*u/25000000 - 10801853*v/10000000 - 54456061*z/100000000)^2))))) +
      (((((v*(2*a/3 - b/3 + 2*u/3))*(-289*a/25000000 - 4419*b/100000000 + 2551*u/12500000 + 12711*v/50000000 - 2729*z/100000000)^2 +
      (v*(2*a/3 - b/3 + 2*u/3))*(9803*a/100000000 - 14857*b/50000000 - 49*u/80000 + 49091*v/100000000 + 10807*z/25000000)^2) +
      ((v*(a + b + u + 3*v - 5*z))*(452751*a/12500000 - 11892669*b/100000000 - 5657277*u/25000000 + 2036533*v/10000000 - 9765001*z/100000000)^2 +
      ((v*(a + b + u + 3*v - 5*z))*(4847899*a/50000000 - 18709569*b/100000000 - 8265369*u/20000000 - 21250057*v/25000000 - 11023923*z/20000000)^2 +
      1/3125000*(u*v*z*(a + b + u + 3*v - 5*z))))) +
      ((12954501/100000000*(a*u*z*(a + b + u + 3*v - 5*z)) +
      (4679449/50000000*(b*u*z*(a + b + u + 3*v - 5*z)) +
      19/100000000*(u*z^2*(a + b + u + 3*v - 5*z)))) +
      (13/100000000*(u*z*(a + b + u + 3*v - 5*z)^2) +
      (13/100000000*(v^3*(a + b + u + 3*v - 5*z)) +
      13/100000000*(v^2*z*(a + b + u + 3*v - 5*z)))))) +
      (((13/100000000*(a*v*z*(a + b + u + 3*v - 5*z)) +
      (11/100000000*(v*z^2*(a + b + u + 3*v - 5*z)) +
      1/3125000*(v*z*(2*a/3 - b/3 + 2*u/3)*(a + b + u + 3*v - 5*z)))) +
      (1216151/100000000*(v*z*(a + b + u + 3*v - 5*z)^2) +
      (352272141214845127*u^4/11718750000000000000000 +
      25519926957390320179*u^3*v/732421875000000000000))) +
      ((281478006298127*a*u^3/9375000000000000000 +
      (4703459620437*b*u^3/156250000000000000 +
      56899872951241*u^3*z/1875000000000000000)) +
      (59891720381577189*u^2*v^2/1953125000000000000000 +
      (563769221011789*a*u^2*v/18750000000000000000 +
      565968108687979*b*u^2*v/18750000000000000000)))))) +
      (((((141169419132313*u^2*v*z/4687500000000000000 +
      179866725299*a^2*u^2/6000000000000000) +
      (30004758169*a*b*u^2/1000000000000000 +
      (150946376279*a*u^2*z/5000000000000000 +
      60125920147*b^2*u^2/2000000000000000))) +
      ((449392755019*b*u^2*z/15000000000000000 +
      (444924690131*u^2*z^2/15000000000000000 +
      67750503296155983067*u*v^3/366210937500000000000)) +
      (47043576340649*a*u*v^2/1562500000000000000 +
      (5919539682777*b*u*v^2/195312500000000000 +
      276859167541529*u*v^2*z/9375000000000000000)))) +
      (((56175695779*a^2*u*v/1875000000000000 +
      (450450681011*a*b*u*v/15000000000000000 +
      112847851021*a*u*v*z/3750000000000000)) +
      (301664986957*b^2*u*v/10000000000000000 +
      (446318957011*b*u*v*z/15000000000000000 +
      113750804567*u*v*z^2/3750000000000000))) +
      ((179965065131*a^3*u/6000000000000000 +
      (450098037031*a^2*b*u/15000000000000000 +
      450737592223*a^2*u*z/15000000000000000)) +
      (5631202661*a*b^2*u/187500000000000 +
      (29973618221*a*b*u*z/1000000000000000 +
      894089636161*a*u*z^2/30000000000000000))))) +
      ((((450452709947*b^3*u/15000000000000000 +
      (895814452081*b^2*u*z/30000000000000000 +
      903479921161*b*u*z^2/30000000000000000)) +
      (9381546167*u*z^3/312500000000000 +
      (5767418398026637873633*v^4/11718750000000000000000 +
      550117811261*a*v^3/18310546875000000))) +
      ((112861646270677*b*v^3/3750000000000000000 +
      (93517601819259*v^3*z/3125000000000000000 +
      299902081621*a^2*v^2/10000000000000000)) +
      (150030820543*a*b*v^2/5000000000000000 +
      (1122713603*a*v^2*z/37500000000000 +
      60140022393*b^2*v^2/2000000000000000)))) +
      (((450491685869*b*v^2*z/15000000000000000 +
      (302627540581*v^2*z^2/10000000000000000 +
      899772420127*a^3*v/30000000000000000)) +
      (899607173363*a^2*b*v/30000000000000000 +
      (899872386763*a^2*v*z/30000000000000000 +
      180064360601*a*b^2*v/6000000000000000))) +
      ((11269668049*a*b*v*z/375000000000000 +
      (451082067701*a*v*z^2/15000000000000000 +
      900301121897*b^3*v/30000000000000000)) +
      (900312018079*b^2*v*z/30000000000000000 +
      (446493299747*b*v*z^2/15000000000000000 +
      298788462749*v*z^3/10000000000000000))))))) := by positivity
    _ = _ := by unfold imagePotential potential; ring

private def energy (m : Message) : ℝ := potential 1 (3*x m) (3*y m) (d m) (e m)

private lemma energy_coefficients {m : Message} (hm : good m) :
    1/2 ≤ 1 - (36867457*(3*x m) + 23597293*(3*y m))/100000000 ∧
    0 ≤ (89551256 - 52351765*(3*x m) - 30222695*(3*y m))/100000000 := by
  obtain ⟨hx,hy,_,hxy,_⟩ := physical_bounds hm.1
  constructor <;> linarith

private lemma energy_lower {m : Message} (hm : good m) :
    d m / 2 ≤ energy m := by
  have he := hm.2.1
  have hd := he.trans hm.2.2.1
  obtain ⟨ha,hb⟩ := energy_coefficients hm
  have hq : 0 ≤ (581437*(d m)^2+19391568*d m*e m+38364544*(e m)^2)/100000000 :=
    by positivity
  unfold energy potential
  linarith [mul_le_mul_of_nonneg_left ha hd, mul_nonneg he hb]

private lemma scale_energy {m : Message} (hm : good m) {s : ℝ}
    (hs : 0 ≤ s) (hs' : s ≤ 1) :
    potential 1 (3*x m) (3*y m) (s*d m) (s*e m) ≤ energy m := by
  have he := hm.2.1
  have hd := he.trans hm.2.2.1
  have hD := mul_le_of_le_one_left hd hs'
  have hE := mul_le_of_le_one_left he hs'
  obtain ⟨ha,hb⟩ := energy_coefficients hm
  unfold energy potential
  gcongr; linarith

private lemma small_z {θ : ℝ} {m : Message} (hm : good m) : z (next θ m) ≤ 1/6 := by
  obtain ⟨_,_,hz,hz',he,_,hd,_⟩ := good_bounds hm
  have hn := hm.1.2.2.2.2.2
  have hp : 0 ≤ θ^2*d m*e m := by positivity
  have h1 : (3*x m+3*y m)^2=(1-z m)^2 := by
    rw [show 3*x m+3*y m=1-z m by linarith]
  rw [z_next]
  nlinarith [sq_nonneg (x m-y m),mul_nonneg hz (sub_nonneg.mpr hz')]

private lemma energy_step {θ : ℝ} {m : Message}
    (hθ : 0 ≤ θ) (ht : θ ≤ 1887/2500) (hm : good m) (hz : z m ≤ 1/6) :
    energy (next θ m) ≤ (9999/10000)*energy m := by
  let s := θ * (2500/1887)
  have hs : 0 ≤ s := by unfold s; linarith
  have hs' : s ≤ 1 := by unfold s; linarith
  have he := hm.2.1
  have hd := he.trans hm.2.2.1
  obtain ⟨_,_,hz0,_,hdx,hey⟩ := physical_bounds hm.1
  have hn := hm.1.2.2.2.2.2
  have hD := mul_le_of_le_one_left hd hs'
  have hE := mul_le_of_le_one_left he hs'
  let u := s*d m-s*e m
  let v := s*e m
  let a := 3*x m-s*d m
  let b := 3*y m-2*s*e m
  have h := contraction_certificate u v a b (z m)
    (sub_nonneg.mpr (mul_le_mul_of_nonneg_left hm.2.2.1 hs))
    (mul_nonneg hs he) (sub_nonneg.mpr (hD.trans hdx))
    (by unfold b; linarith) hz0
    (by unfold a b u; linarith [hm.2.2.2.1])
    (by unfold a b u v; linarith)
  rw [show a+b+u+3*v+z m=1 by unfold a b u v; linarith,
      show a+u+v=3*x m by unfold a u v; ring,
      show b+2*v=3*y m by unfold b v; ring,
      show u+v=s*d m by unfold u v; ring,
      show 3*x m/3=x m by ring, show 3*y m/3=y m by ring,
      one_pow, mul_one] at h
  have hid : energy (next θ m) =
      imagePotential (1887/2500) 1 (x m) (y m) (z m) (s*d m) v := by
    unfold energy imagePotential v s
    rw [x_next,y_next,d_next,e_next]
    congr 1 <;> ring
  rw [hid]
  exact h.trans (mul_le_mul_of_nonneg_left (scale_energy hm hs hs') (by norm_num))

/-- Uniform decay of the advantage of Fitch reconstruction over random guessing. -/
theorem decay_estimate {θ : ℝ} (hθ : 0 ≤ θ) (ht : θ ≤ 1887/2500) (n : ℕ) :
    0 ≤ accuracy (treeLaw θ n) - 1/3 ∧
    accuracy (treeLaw θ n) - 1/3 ≤ 2 * (9999/10000:ℝ)^n := by
  have hg := trajectory_good hθ (show θ ≤ 1 by linarith)
  have bound : ∀ i : ℕ, energy (trajectory θ i) ≤ (9999/10000:ℝ)^i := by
    intro i
    induction i with
    | zero => norm_num [energy,potential,trajectory,initial,x,y,d,e]
    | succ i ih =>
      have hz : z (trajectory θ i) ≤ 1/6 := by
        cases i with
        | zero => norm_num [trajectory,initial,z]
        | succ i => exact small_z (θ:=θ) (hg i)
      rw [trajectory, pow_succ']
      exact (energy_step hθ ht (hg i) hz).trans (mul_le_mul_of_nonneg_left ih (by norm_num))
  rw [treeLaw_eq,accuracy_formula (hg n).1.2.2.2.2.2]
  constructor <;> linarith [(hg n).2.1, (hg n).2.2.1, energy_lower (hg n), bound n]

/-- The accuracy limit for the exact leaf law and uniform root tie breaking. -/
theorem accuracy_limit {θ : ℝ} (hθ : 0 ≤ θ) (ht : θ ≤ 1887/2500) :
    Filter.Tendsto (fun n => accuracy (treeLaw θ n)) Filter.atTop (nhds (1/3 : ℝ)) := by
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 9999/10000 by norm_num)
    (show (9999/10000:ℝ) < 1 by norm_num)
  have hu := (tendsto_const_nhds (x:=(1/3:ℝ)) (f:=Filter.atTop)).add (hp.const_mul 2)
  simp only [mul_zero, add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
  · intro n
    change (1/3:ℝ) ≤ accuracy (treeLaw θ n)
    linarith [(decay_estimate hθ ht n).1]
  · intro n
    change accuracy (treeLaw θ n) ≤ 1/3 + 2*(9999/10000:ℝ)^n
    linarith [(decay_estimate hθ ht n).2]

end
end ThreeStateFitch
