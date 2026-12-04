import GeneWeights.Panels

open scoped BigOperators Topology
namespace GeneWeights
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Three equally spaced roots force a quadratic to vanish identically. -/
theorem quadratic_three_points (A B C L d : ℝ) (hd : 0 < d)
    (h1 : A+B*(L+d)+C*(L+d)^2=0)
    (h2 : A+B*(L+2*d)+C*(L+2*d)^2=0)
    (h3 : A+B*(L+3*d)+C*(L+3*d)^2=0) : A=0 ∧ B=0 ∧ C=0 := by
  have hCprod : (2*d^2)*C=0 := by nlinarith [h1,h2,h3]
  have hC : C=0 := (mul_eq_zero.mp hCprod).resolve_left
    (ne_of_gt (mul_pos (by norm_num) (sq_pos_of_pos hd)))
  rw [hC] at h1 h2 h3
  have hBprod : d*B=0 := by nlinarith [h1,h2]
  have hB : B=0 := (mul_eq_zero.mp hBprod).resolve_left (ne_of_gt hd)
  exact ⟨by rw [hB] at h1; simpa using h1,hB,hC⟩

/-- Model-weight proportionality is rigid even on an arbitrarily short open interval. -/
theorem proportional_rigidity_on (a b k lo hi : ℝ)
    (ha0 : 0 < a) (ha1 : a ≤ 1) (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hlo : 0 ≤ lo) (hhi : hi ≤ 1) (hspan : lo < hi)
    (h : ∀ u : ℝ, lo < u → u < hi → logWeight a u = k*logWeight b u) :
    a=b ∧ k=1 := by
  have poly (u : ℝ) (huL : lo < u) (huH : u < hi) :
      (a-k*b)+(a*b-k*a*b)*u+(2*k*a^2*b-2*a*b^2)*u^2=0 := by
    have hu0 : 0 < u := lt_of_le_of_lt hlo huL
    have hu1 : u < 1 := lt_of_lt_of_le huH hhi
    have he : logWeight a =ᶠ[𝓝 u] (fun x => k*logWeight b x) := by
      filter_upwards [Ioo_mem_nhds huL huH] with x hx
      exact h x hx.1 hx.2
    have da := logWeight_hasDerivAt a u ⟨ha0.le,ha1⟩ hu0 hu1
    have db := (logWeight_hasDerivAt b u ⟨hb0.le,hb1⟩ hu0 hu1).const_mul k
    have hd := da.unique (db.congr_of_eventuallyEq he)
    have hA := mul_ne_zero (ne_of_gt (high_pos a u ⟨ha0.le,ha1⟩ hu0))
      (ne_of_gt (base_pos a u ⟨ha0.le,ha1⟩ hu0 hu1))
    have hB := mul_ne_zero (ne_of_gt (high_pos b u ⟨hb0.le,hb1⟩ hu0))
      (ne_of_gt (base_pos b u ⟨hb0.le,hb1⟩ hu0 hu1))
    have heq := (div_eq_div_iff hA hB).mp (hd.trans (mul_div_assoc k _ _).symm)
    linear_combination (1/3 : ℝ) * heq
  let d := (hi-lo)/4
  have hd : 0 < d := by dsimp [d]; linarith
  have h1 := poly (lo+d) (by linarith) (by dsimp [d]; linarith)
  have h2 := poly (lo+2*d) (by linarith) (by dsimp [d]; linarith)
  have h3 := poly (lo+3*d) (by linarith) (by dsimp [d]; linarith)
  obtain ⟨hc,hl,_⟩ := quadratic_three_points (a-k*b) (a*b-k*a*b)
    (2*k*a^2*b-2*a*b^2) lo d hd h1 h2 h3
  have hk : k=1 := by
    apply mul_right_cancel₀ (mul_ne_zero (ne_of_gt ha0) (ne_of_gt hb0))
    nlinarith [hl]
  exact ⟨by rw [hk] at hc; linarith,hk⟩

/-- Localized form of the all-panel criterion. The open interval can be arbitrarily small. -/
theorem portability_interval_iff (w r : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hr : Qualities r) (lo hi : ℝ) (hlo : 0 ≤ lo) (hhi : hi ≤ 1)
    (hspan : lo < hi) : PortableOn w r lo hi ↔ UniformInformative w r := by
  constructor
  · intro hp
    have cmp (u : ℝ) (huL : lo < u) (huH : u < hi) (i j : ι) (m n : ℕ) :
        (m : ℝ)*w i ≤ n*w j ↔
          (m : ℝ)*logWeight (r i) u ≤ n*logWeight (r j) u := by
      have hu0 := lt_of_le_of_lt hlo huL
      have hu1 := lt_of_lt_of_le huH hhi
      rw [← pair_winner_one w hw i j m n,
        hp u huL huH (pairPanel i j m n) 1,
        likelihood_winner r hr u hu0 hu1 (pairPanel i j m n) 1,
        pair_winner_one _ (fun k => logWeight_nonneg (r k) u (hr k) hu0 hu1)]
    let mid := (lo+hi)/2
    have hmL : lo < mid := by dsimp [mid]; linarith
    have hmH : mid < hi := by dsimp [mid]; linarith
    have hz : ∀ i, r i=0 ↔ w i=0 := by
      intro i
      have he := cmp mid hmL hmH i i 1 0
      simp only [Nat.cast_one,Nat.cast_zero,one_mul,zero_mul] at he
      constructor
      · intro h
        exact le_antisymm (he.2 (by simp [h])) (hw i)
      · intro h
        have hle := he.1 (show w i ≤ 0 by simp [h])
        by_contra hn
        have hh := logWeight_pos (r i) mid
          (lt_of_le_of_ne (hr i).1 (Ne.symm hn)) (hr i).2
          (lt_of_le_of_lt hlo hmL) (lt_of_lt_of_le hmH hhi)
        linarith
    refine ⟨hz,?_⟩
    intro i j hri hrj
    have hwi : 0 < w i := lt_of_le_of_ne (hw i) (Ne.symm (by
      intro h; exact (ne_of_gt hri) ((hz i).2 h)))
    have hwj : 0 < w j := lt_of_le_of_ne (hw j) (Ne.symm (by
      intro h; exact (ne_of_gt hrj) ((hz j).2 h)))
    have hpw : ∀ u : ℝ, lo < u → u < hi →
        logWeight (r i) u = (w i/w j)*logWeight (r j) u := by
      intro u huL huH
      have hu0 := lt_of_le_of_lt hlo huL
      have hu1 := lt_of_lt_of_le huH hhi
      have hfi := logWeight_pos (r i) u hri (hr i).2 hu0 hu1
      have hfj := logWeight_pos (r j) u hrj (hr j).2 hu0 hu1
      have he := ratios_from_integer_panels (w i) (w j)
        (logWeight (r i) u) (logWeight (r j) u) hwi hwj hfi hfj
        (cmp u huL huH i j)
      field_simp [ne_of_gt hwj,ne_of_gt hfj] at he ⊢
      nlinarith [he]
    obtain ⟨hrij,hk⟩ := proportional_rigidity_on (r i) (r j) (w i/w j) lo hi
      hri (hr i).2 hrj (hr j).2 hlo hhi hspan hpw
    exact ⟨hrij,(div_eq_one_iff_eq (ne_of_gt hwj)).1 hk⟩
  · intro hu u huL huH n t
    exact (portability_iff w r hw hr).2 hu u
      (lt_of_le_of_lt hlo huL) (lt_of_lt_of_le huH hhi) n t

/-- Distinct informative fidelities force an actual maximizing-set change on
some finite panel within every nonempty open ILS interval. -/
theorem interval_decision_change (r : ι → ℝ) (hr : Qualities r)
    (lo hi : ℝ) (hlo : 0 ≤ lo) (hhi : hi ≤ 1) (hspan : lo < hi)
    (i j : ι) (hri : 0 < r i) (hrj : 0 < r j) (hne : r i ≠ r j) :
    ∃ u v : ℝ, ∃ n : Panel ι, ∃ t : Topology,
      lo < u ∧ u < hi ∧ lo < v ∧ v < hi ∧
      ¬(Winner (likelihood r u n) t ↔ Winner (likelihood r v n) t) := by
  classical
  let mid := (lo+hi)/2
  have hmL : lo < mid := by dsimp [mid]; linarith
  have hmH : mid < hi := by dsimp [mid]; linarith
  have hm0 := lt_of_le_of_lt hlo hmL
  have hm1 := lt_of_lt_of_le hmH hhi
  let w := fun k => logWeight (r k) mid
  have hw : ∀ k, 0 ≤ w k := fun k => logWeight_nonneg (r k) mid (hr k) hm0 hm1
  by_contra hn
  have hp : PortableOn w r lo hi := by
    intro v hvL hvH n t
    have hbase : Winner (score w n) t ↔ Winner (likelihood r mid n) t :=
      (likelihood_winner r hr mid hm0 hm1 n t).symm
    apply hbase.trans
    by_contra he
    exact hn ⟨mid,v,n,t,hmL,hmH,hvL,hvH,he⟩
  have hsame := ((portability_interval_iff w r hw hr lo hi hlo hhi hspan).1 hp).2
    i j hri hrj
  exact hne hsame.1

end GeneWeights
