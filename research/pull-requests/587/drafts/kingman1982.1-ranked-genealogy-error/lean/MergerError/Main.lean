module
public import MergerError.Defs
public noncomputable section
namespace MergerError
open Set Filter
open scoped BigOperators Topology Classical

theorem three_jump (c t : ℝ) (hc : 0<c) (ht : 0≤t) (prob : t≤c) :
    let z := t/(3*c-2*t)
    0≤z ∧ z≤1 ∧ 3*z/(1+2*z)=t/c := by
  have hd : 0<3*c-2*t := by linarith
  dsimp
  refine ⟨div_nonneg ht hd.le,(div_le_one hd).mpr (by linarith),?_⟩
  have denom : 0<1+2*(t/(3*c-2*t)) := by positivity
  field_simp [hc.ne',hd.ne',denom.ne']
  ring

theorem zero_wait {k : ℕ} (a q : Rates k) :
    weight a q (fun _ => 0)=∏ i,a i := by simp [weight]

theorem path_domination {k : ℕ} (a q p : Rates k) (hv : valid a q p) (h : floorConditions a q p)
    (w : Waits k) : weight a q w≤weight p p w := by
  unfold weight
  simp_rw [Finset.prod_mul_distrib]
  apply mul_le_mul h.2
  · apply Finset.prod_le_prod
    · intro i _; exact pow_nonneg (sub_nonneg.mpr (hv.1 i).2.2.2) _
    · intro i _; exact pow_le_pow_left₀ (sub_nonneg.mpr (hv.1 i).2.2.2)
        (sub_le_sub_left (h.1 i) 1) _
  · exact Finset.prod_nonneg fun i _ => pow_nonneg (sub_nonneg.mpr (hv.1 i).2.2.2) _
  · exact Finset.prod_nonneg fun i _ => (hv.2 i).1.le

theorem domination_iff {k : ℕ} (a q p : Rates k) (hv : valid a q p) (ha : ∀ i,0<a i) :
    (∀ w,weight a q w≤weight p p w) ↔ floorConditions a q p := by
  constructor
  · intro dom
    refine ⟨?_,by simpa [zero_wait] using dom (fun _ => 0)⟩
    intro i
    by_contra! h
    have oneq : 0<1-q i := by linarith [(hv.2 i).2]
    have onep : 0<1-p i := sub_pos.mpr (hv.2 i).2
    have rate : 1<(1-q i)/(1-p i) := (one_lt_div onep).mpr (by linarith)
    have a0 : 0<∏ j,a j := Finset.prod_pos fun j _ => ha j
    obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt ((∏ j,p j)/(∏ j,a j)) rate
    have test := dom (fun j => if j=i then m else 0)
    simp only [weight,Finset.prod_mul_distrib] at test
    simp [Finset.prod_ite_eq',Finset.mem_univ] at test
    rw [div_pow, div_lt_div_iff₀ a0 (pow_pos onep m)] at hm
    linarith
  · exact fun h => path_domination a q p hv h

theorem timed_overlap {k : ℕ} (a q p : Rates k) (hv : valid a q p) :
    timedTV a q p=1-overlap a q p := by
  -- Sum the uniform pair-choice factors. For each w, |U-V|=U+V-2 min U V.
  -- Geometric series give total masses R and 1; the remaining atom has mass 1-R.
  sorry

theorem ranked_distance {k : ℕ} (a q p : Rates k) (hv : valid a q p) :
    rankedTV a q=1-binaryMass a q := by
  have rle : binaryMass a q≤1 := by
    unfold binaryMass
    apply Finset.prod_le_one
    · intro i _; exact div_nonneg (hv.1 i).1 (hv.1 i).2.2.1.le
    · intro i _; exact (div_le_one (hv.1 i).2.2.1).mpr (hv.1 i).2.1
  have cp : 0<(Fintype.card (Choices k):ℝ) := by
    have inst : Nonempty (Choices k) := ⟨fun i => ⟨0,Nat.choose_pos (by omega)⟩⟩
    exact_mod_cast Fintype.card_pos_iff.mpr inst
  unfold rankedTV
  simp_rw [←sub_div,abs_div, abs_of_pos cp,abs_of_nonpos (sub_nonpos.mpr rle)]
  rw [abs_of_nonneg (sub_nonneg.mpr rle)]
  simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [cp.ne']; ring

theorem floor_iff {k : ℕ} (a q p : Rates k) (hv : valid a q p) (ha : ∀ i,0<a i) :
    timedTV a q p=1-binaryMass a q ↔ floorConditions a q p := by
  rw [timed_overlap a q p hv,←domination_iff a q p hv ha]
  -- min(U,V)≤U termwise; both are summable and sum U=R. Equality of the
  -- sums iff every nonnegative difference vanishes.
  sorry

theorem zero_binary {k : ℕ} (a q p : Rates k) (hv : valid a q p) (i : Fin k) (hi : a i=0) :
    timedTV a q p=1 ∧ rankedTV a q=1 := by
  have U (w : Waits k) : weight a q w=0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi]
  have R : binaryMass a q=0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi]
  have V (w : Waits k) : 0≤weight p p w :=
    Finset.prod_nonneg fun j _ => mul_nonneg (hv.2 j).1.le (pow_nonneg (sub_nonneg.mpr (hv.2 j).2.le) _)
  simp [timed_overlap a q p hv,ranked_distance a q p hv,R,overlap,U,V]

theorem affinity_product {k : ℕ} (a q p : Rates k) (hv : valid a q p) :
    affinity a q p=∏ i,Real.sqrt (a i*p i)/(1-Real.sqrt ((1-q i)*(1-p i))) := by
  -- Each square-root product is a geometric series with ratio strictly
  -- below one, also when a stage's exit probability is one.
  sorry

theorem box_bound {k : ℕ} (a q p : Rates k) (hv : valid a q p) (stop : Fin k → ℕ) :
    0≤overlap a q p-boxOverlap a q p stop ∧
    overlap a q p-boxOverlap a q p stop≤min (binaryMass a q*tail q stop) (tail p stop) := by
  -- Sum min(U,V) on the complement of the finite box and dominate separately
  -- by U and V. Finite geometric sums evaluate the two residual masses.
  sorry

theorem wfNo_succ (N b : ℕ) : wfNo N (b+1)=wfNo N b*(1-(b:ℝ)/N) := by
  simp [wfNo,Finset.prod_range_succ]

theorem wf_pair (N : ℕ) : wfA N 2=(1:ℝ)/N ∧ wfQ N 2=(1:ℝ)/N ∧ wfP N 2=(1:ℝ)/N := by
  norm_num [wfA,wfQ,wfP,wfNo,Finset.prod_range_succ]

private theorem no_upper (N b : ℕ) (h : b≤N) (hN : 2≤N) :
    wfNo N b≤(1-(1:ℝ)/N)^(b.choose 2) := by
  have pos : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  unfold wfNo
  calc
    _ ≤ ∏ j∈Finset.range b,(1-(1:ℝ)/N)^j := by
      apply Finset.prod_le_prod
      · intro j hj
        have h' : (j:ℝ)≤N := by exact_mod_cast (show j≤N by have := Finset.mem_range.mp hj; omega)
        exact sub_nonneg.mpr ((div_le_one pos).mpr h')
      · intro j _
        have n1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
        have lim : -2≤-((1:ℝ)/N) := by have := (div_le_one pos).mpr n1; linarith
        convert one_add_mul_le_pow lim j using 1 <;> ring
    _ = _ := by rw [Finset.prod_pow_eq_pow_sum,Finset.sum_range_id,Nat.choose_two_right]

private theorem paired_geometric_mean (t : ℝ) (h0 : 0≤t) (h1 : t≤1) (E D : ℕ)
    (power : E-1≤2*D) : E*t^D≤∑ j∈Finset.range E,t^j := by
  have each (j : ℕ) (hj : j∈Finset.range E) : 2*t^D≤t^j+t^(E-1-j) := by
    have jlt := Finset.mem_range.mp hj
    have eq : j+(E-1-j)=E-1 := by omega
    have opp : t^j*t^(E-1-j)=t^(E-1) := by rw [←pow_add,eq]
    have bound := pow_le_pow_of_le_one h0 h1 power
    rw [Nat.mul_comm 2 D,pow_mul] at bound
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    nlinarith [sq_nonneg (t^j-t^(E-1-j))]
  have summed := Finset.sum_le_sum each
  rw [Finset.sum_add_distrib,Finset.sum_range_reflect (fun i => t^i) E] at summed
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at summed
  linarith

theorem wf_sandwich (N b : ℕ) (hb : 2≤b) (hN : b≤N) :
    wfA N b≤wfP N b ∧ wfP N b≤wfQ N b := by
  have N2 : 2≤N := by omega
  have pos : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  let t := 1-(1:ℝ)/N
  have h0 : 0≤t := sub_nonneg.mpr ((div_le_one pos).mpr (by exact_mod_cast (show 1≤N by omega)))
  have h1 : t≤1 := by dsimp [t]; positivity
  have step (j : ℕ) : (j+1).choose 2=j.choose 2+j := by
    simpa [Nat.choose_one_right,Nat.add_comm] using Nat.choose_succ_succ j 1
  have all (j : ℕ) : (j+2).choose 2-1≤2*((j+1).choose 2) := by
    induction j with
    | zero => decide
    | succ j ih =>
      have e := step (j+2)
      have d := step (j+1)
      omega
  have tmp := all (b-2)
  have powers : b.choose 2-1≤2*((b-1).choose 2) := by
    simpa [show b-2+2=b by omega,show b-2+1=b-1 by omega] using tmp
  constructor
  · have lower := paired_geometric_mean t h0 h1 (b.choose 2) ((b-1).choose 2) powers
    have geom := geom_sum_mul_neg t (b.choose 2)
    have one : 1-t=(1:ℝ)/N := by dsimp [t]; ring
    rw [one] at geom
    unfold wfA wfP
    calc
      _ ≤ (b.choose 2:ℝ)/N * t^((b-1).choose 2) :=
        mul_le_mul_of_nonneg_left (no_upper N (b-1) (by omega) N2) (by positivity)
      _ ≤ (∑ j∈Finset.range (b.choose 2),t^j)*(1/N) := by
        convert mul_le_mul_of_nonneg_right lower (show 0≤(1:ℝ)/N by positivity) using 1 <;> ring
      _ = _ := geom
  · exact sub_le_sub_left (no_upper N b hN N2) 1

theorem wf_valid (N n : ℕ) (hn : 2≤n) (hN : n≤N) :
    valid (levels (k:=n-1) (wfA N)) (levels (wfQ N)) (levels (wfP N)) ∧
    ∀ i : Fin (n-1),0<wfA N (i.val+2) := by
  have NN : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
  have Npos : 0<(N:ℝ) := by linarith
  have noPos (b : ℕ) (h : b≤N) : 0<wfNo N b := by
    apply Finset.prod_pos
    intro j hj
    apply sub_pos.mpr
    apply (div_lt_one Npos).mpr
    exact_mod_cast (lt_of_lt_of_le (Finset.mem_range.mp hj) h)
  have aPos (i : Fin (n-1)) : 0<wfA N (i.val+2) := by
    unfold wfA
    exact mul_pos (div_pos (by exact_mod_cast Nat.choose_pos (show 2≤i.val+2 by omega)) Npos)
      (noPos _ (by omega))
  refine ⟨⟨?_,?_⟩,aPos⟩
  · intro i
    obtain ⟨lo,hi⟩ := wf_sandwich N (i.val+2) (by omega) (by omega)
    exact ⟨(aPos i).le,lo.trans hi,lt_of_lt_of_le (aPos i) (lo.trans hi),
      sub_le_self _ (noPos _ (by omega)).le⟩
  · intro i
    have t0 : 0<1-(1:ℝ)/N := sub_pos.mpr ((div_lt_one Npos).mpr NN)
    have t1 : 1-(1:ℝ)/N<1 := by have := div_pos (by norm_num : (0:ℝ)<1) Npos; linarith
    have e : (i.val+2).choose 2≠0 := (Nat.choose_pos (by omega)).ne'
    exact ⟨sub_pos.mpr (pow_lt_one₀ t0.le t1 e),sub_lt_self _ (pow_pos t0 _)⟩

theorem wf_exact (N n : ℕ) (hn : 2≤n) (hN : n≤N) : wfTV N n=1-wfProduct N n := by
  obtain ⟨hv,ha⟩ := wf_valid N n hn hN
  apply (floor_iff _ _ _ hv ha).mpr
  constructor
  · intro i; exact (wf_sandwich N (i.val+2) (by omega) (by omega)).2
  · apply Finset.prod_le_prod
    · intro i _; exact (ha i).le
    · intro i _; exact (wf_sandwich N (i.val+2) (by omega) (by omega)).1

theorem wf_optimal (N n : ℕ) (hn : 2≤n) (hN : n≤N) (p : Rates (n-1))
    (hp : ∀ i,0<p i ∧ p i<1) :
    wfTV N n≤timedTV (levels (wfA N)) (levels (wfQ N)) p := by
  rw [wf_exact N n hn hN,timed_overlap _ _ _ ⟨(wf_valid N n hn hN).1.1,hp⟩]
  -- Every binary overlap is bounded by total true binary mass R.
  sorry

theorem wf_critical (n : ℕ → ℕ) (c : ℝ) (hc : 0≤c)
    (h : ∀ᶠ N in atTop,2≤n N ∧ n N≤N)
    (scale : Tendsto (fun N : ℕ => (n N:ℝ)/((N:ℝ)^((1:ℝ)/3))) atTop (nhds c)) :
    Tendsto (fun N => wfTV N (n N)) atTop (nhds (1-Real.exp (-c^3/12))) := by
  -- Sum the log odds uniformly on bounded n/N^(1/3). The single two-rank
  -- drop contributes (b-2)(3b-5)/(12(N-b+2)); all other drops cost O(b^4/N^2).
  sorry

theorem wf_supercritical (n : ℕ → ℕ) (h : ∀ᶠ N in atTop,2≤n N ∧ n N≤N)
    (scale : Tendsto (fun N : ℕ => (n N:ℝ)/((N:ℝ)^((1:ℝ)/3))) atTop atTop) :
    Tendsto (fun N => wfTV N (n N)) atTop (nhds 1) := by
  -- At each C truncate the product to floor(C*N^(1/3)) stages and use
  -- wf_critical; afterwards let C tend to infinity.
  sorry
end MergerError
