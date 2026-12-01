import FourLeaf.Defs

namespace FourLeaf
open scoped BigOperators

private def simplex (n : ℕ) (s : ℝ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = s}

private def replace {n : ℕ} (x : Fin n → ℝ) (i j : Fin n) (a b : ℝ) : Fin n → ℝ :=
  fun k => if k = i then a else if k = j then b else x k

private lemma moment_replace {n : ℕ} (x : Fin n → ℝ) (i j : Fin n)
    (hij : i ≠ j) (a b : ℝ) (q : ℕ) :
    moment (replace x i j a b) q = moment x q - x i ^ q - x j ^ q + a^q+b^q := by
  classical
  have hp : ∀ k, (replace x i j a b k)^q = x k^q +
      (if k=i then a^q-x i^q else 0) + (if k=j then b^q-x j^q else 0) := by
    intro k
    by_cases hi : k=i
    · subst k; simp [replace, hij]
    · by_cases hj : k=j
      · subst k; simp [replace, hi]
      · simp [replace, hi, hj]
  simp only [moment, hp, Finset.sum_add_distrib]
  simp <;> ring

/-- Exact two-coordinate concavity identity; no optimization hypothesis. -/
theorem smoothing_identity {n : ℕ} (c : ℝ) (x : Fin n → ℝ)
    (i j : Fin n) (hij : i ≠ j) :
    let s := x i+x j
    let p := x i*x j
    let q := s^2/4
    q * form c x - (q-p)*form c (replace x i j s 0) -
      p*form c (replace x i j (s/2) (s/2)) = 2*c*p*q*(q-p) := by
  dsimp
  simp only [form, moment_replace x i j hij]
  ring

private lemma replace_mem {n : ℕ} {s : ℝ} {x : Fin n → ℝ}
    (hx : x ∈ simplex n s) (i j : Fin n) (hij : i ≠ j)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=x i+x j) :
    replace x i j a b ∈ simplex n s := by
  constructor
  · intro k; unfold replace; split_ifs <;> first | assumption | exact hx.1 k
  · have hm := moment_replace x i j hij a b 1
    simp only [moment, pow_one] at hm
    rw [hm, hx.2]
    linarith

private lemma simplex_compact {n : ℕ} {s : ℝ} (hs : 0 ≤ s) :
    IsCompact (simplex n s) := by
  have hc : IsClosed (simplex n s) := by
    have h₁ : IsClosed {x : Fin n → ℝ | ∀ i, 0 ≤ x i} := by
      simpa only [Set.setOf_forall] using
        (isClosed_iInter fun i : Fin n => isClosed_le continuous_const (continuous_apply i))
    have h₂ : IsClosed {x : Fin n → ℝ | ∑ i, x i = s} :=
      isClosed_eq (by fun_prop) continuous_const
    exact h₁.inter h₂
  apply (isCompact_Icc : IsCompact (Set.Icc (fun _ : Fin n => (0 : ℝ)) (fun _ => s))).of_isClosed_subset hc
  intro x hx
  constructor
  · exact hx.1
  · intro i
    calc x i ≤ ∑ j, x j := Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)
         _ = s := hx.2

private lemma minimizer_equal {n : ℕ} {s c : ℝ} (hc : 0< c)
    {x : Fin n → ℝ} (hx : x ∈ simplex n s) (hm : IsMinOn (form c) (simplex n s) x)
    {i j : Fin n} (hi : 0< x i) (hj : 0< x j) : x i=x j := by
  by_contra hne
  have hij : i≠j := by intro h; subst j; exact hne rfl
  let a := x i+x j
  let p := x i*x j
  let q := a^2/4
  have ha : 0< a := add_pos hi hj
  have hp : 0< p := mul_pos hi hj
  have hq : 0< q := div_pos (sq_pos_of_pos ha) (by norm_num)
  have hd : 0< q-p := by
    have hz : 0<(x i-x j)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    dsimp [q,p,a]; nlinarith
  have hm₀ := hm (replace_mem hx i j hij (a := a) (b := 0) ha.le (le_refl 0) (by dsimp [a]; ring))
  have hm₁ := hm (replace_mem hx i j hij (a := a / 2) (b := a / 2)
    (div_nonneg ha.le (by norm_num : (0 : ℝ) ≤ 2))
    (div_nonneg ha.le (by norm_num : (0 : ℝ) ≤ 2)) (by dsimp [a]; ring))
  have hidentity := smoothing_identity c x i j hij
  change q*form c x - (q-p)*form c (replace x i j a 0) -
    p*form c (replace x i j (a/2) (a/2)) = 2*c*p*q*(q-p) at hidentity
  have hpositive : 0<2*c*p*q*(q-p) := by positivity
  have h₀ := mul_le_mul_of_nonneg_left hm₀ hd.le
  have h₁ := mul_le_mul_of_nonneg_left hm₁ hp.le
  nlinarith

private lemma uniform_moments {n : ℕ} {s c : ℝ} (hc : 0< c) (hs : 0< s)
    {x : Fin n → ℝ} (hx : x ∈ simplex n s) (hm : IsMinOn (form c) (simplex n s) x) :
    ∃ r : ℕ, ∃ a : ℝ, r=(Finset.univ.filter (fun i => x i≠0)).card ∧ 1≤ r ∧ r≤ n ∧ 0< a ∧
      ∀ k : ℕ, 0< k → moment x k = (r:ℝ)*a^k := by
  classical
  let u : Finset (Fin n) := Finset.univ.filter (fun i => x i≠0)
  have hu : u.Nonempty := by
    by_contra h
    have hz : ∀ i, x i=0 := by
      intro i; by_contra hi
      exact h ⟨i, by simp [u,hi]⟩
    have : s=0 := by simpa [hz] using hx.2.symm
    linarith
  have hucard : 1 ≤ u.card := Finset.card_pos.mpr hu
  obtain ⟨i,hi⟩ := hu
  have hxi : 0< x i := lt_of_le_of_ne (hx.1 i) (Ne.symm (by simpa [u] using hi))
  refine ⟨u.card,x i,rfl,hucard,?_,hxi,?_⟩
  · simpa using (Finset.card_le_card (Finset.filter_subset (fun j => x j≠0) Finset.univ))
  · intro k hk
    have hsums : (∑ j ∈ u, x j^k) = moment x k := by
      unfold moment
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro j _ hj
      have hz : x j=0 := by simpa [u] using hj
      simp [hz,ne_of_gt hk]
    rw [← hsums]
    have hv : ∀ j∈u, x j=x i := by
      intro j hj
      have hjp : 0< x j := lt_of_le_of_ne (hx.1 j) (Ne.symm (by simpa [u] using hj))
      exact minimizer_equal hc hx hm hjp hxi
    calc (∑ j ∈ u, x j^k) = ∑ _j ∈ u, x i^k := Finset.sum_congr rfl (fun j hj => by rw [hv j hj])
         _ = (u.card:ℝ)*x i^k := by simp

/-- A positive quartic of this form is nonnegative everywhere if it is nonnegative
on every equal-coordinate support. The reduction is proved, not assumed. -/
theorem nonnegative_of_uniform {n : ℕ} (c : ℝ) (hc : 0< c)
    (hr : ∀ r : ℕ, 1≤ r → r≤ n →
      0≤ c*(r:ℝ)^4-6*(r:ℝ)^3+18*(r:ℝ)^2-(12+c)*(r:ℝ))
    (x : Fin n → ℝ) (hx : ∀ i, 0≤ x i) : 0≤ form c x := by
  classical
  let s : ℝ := ∑ i, x i
  have hs : 0≤ s := Finset.sum_nonneg (fun i _ => hx i)
  by_cases hz : s=0
  · have hall : ∀ i, x i=0 := by
      intro i
      have hi : x i≤ s := Finset.single_le_sum (fun j _ => hx j) (Finset.mem_univ i)
      linarith [hx i]
    simp [form,moment,hall]
  · have hsp : 0< s := lt_of_le_of_ne hs (Ne.symm hz)
    have hxc : x∈simplex n s := ⟨hx,rfl⟩
    obtain ⟨y,hy,hmin⟩ := (simplex_compact hs).exists_isMinOn ⟨x,hxc⟩
      (show ContinuousOn (form c) (simplex n s) from by unfold form moment; fun_prop)
    obtain ⟨r,a,_,hr₁,hrn,ha,hm⟩ := uniform_moments hc hsp hy hmin
    have heq : form c y = a^4*(c*(r:ℝ)^4-6*(r:ℝ)^3+18*(r:ℝ)^2-(12+c)*(r:ℝ)) := by
      unfold form
      rw [hm 1 (by norm_num), hm 2 (by norm_num), hm 3 (by norm_num), hm 4 (by norm_num)]
      ring
    have hy0 : 0≤ form c y := by
      rw [heq]; exact mul_nonneg (pow_nonneg ha.le _) (hr r hr₁ hrn)
    exact hy0.trans (hmin hxc)

/-- Sharp root inequality for arbitrary finite branching. -/
theorem universal_quartic {n : ℕ} (x : Fin n → ℝ) (hx : ∀i,0≤ x i) :
    0≤ form (18/31) x := by
  apply nonnegative_of_uniform (18/31) (by norm_num) ?_ x hx
  intro r hr _
  have hf : (18/31:ℝ)*(r:ℝ)^4-6*(r:ℝ)^3+18*(r:ℝ)^2-(12+18/31)*(r:ℝ) =
      (6/31:ℝ)*(r:ℝ)*((r:ℝ)-1)*((r:ℝ)-5)*(3*(r:ℝ)-13) := by ring
  rw [hf]
  by_cases hsmall : r≤4
  · interval_cases r <;> norm_num at *
  · have hr5 : (5:ℝ)≤ r := by exact_mod_cast (show 5≤ r by omega)
    have h₀ : (0:ℝ)≤ r := by positivity
    have h₁ : 0≤(r:ℝ)-1 := by linarith
    have h₂ : 0≤(r:ℝ)-5 := by linarith
    have h₃ : 0≤3*(r:ℝ)-13 := by linarith
    positivity

/-- Sharp root inequality when at most four branches are allowed. -/
theorem four_quartic {n : ℕ} (hn : n≤4) (x : Fin n → ℝ) (hx : ∀i,0≤ x i) :
    0≤ form (4/7) x := by
  apply nonnegative_of_uniform (4/7) (by norm_num) ?_ x hx
  intro r hr hrn
  have hr4 : r≤4 := hrn.trans hn
  interval_cases r <;> norm_num at *

/-- Every nonzero equality vector for the universal quartic has uniform positive
coordinates, on either one branch or exactly five branches. -/
theorem universal_zero_support {n : ℕ} (x : Fin n → ℝ) (hx : ∀i,0≤ x i)
    (hs : 0<∑i,x i) (hz : form (18/31) x=0) :
    ((Finset.univ.filter (fun i => x i≠0)).card=1 ∨
      (Finset.univ.filter (fun i => x i≠0)).card=5) ∧
    (∀i j,0< x i → 0< x j → x i=x j) := by
  classical
  have hxc : x∈simplex n (∑i,x i) := ⟨hx,rfl⟩
  have hmin : IsMinOn (form (18/31)) (simplex n (∑i,x i)) x := by
    intro y hy; rw [hz]; exact universal_quartic y hy.1
  obtain ⟨r,a,hrcard,hr₁,hrn,ha,hm⟩ := uniform_moments (by norm_num) hs hxc hmin
  have hprod : a^4*((6/31:ℝ)*(r:ℝ)*((r:ℝ)-1)*((r:ℝ)-5)*(3*(r:ℝ)-13))=0 := by
    calc _ = form (18/31) x := by
           unfold form
           rw [hm 1 (by norm_num),hm 2 (by norm_num),hm 3 (by norm_num),hm 4 (by norm_num)]
           ring
         _ = 0 := hz
  have hp : (6/31:ℝ)*(r:ℝ)*((r:ℝ)-1)*((r:ℝ)-5)*(3*(r:ℝ)-13)=0 :=
    (mul_eq_zero.mp hprod).resolve_left (ne_of_gt (pow_pos ha 4))
  have hr : r=1 ∨ r=5 := by
    by_cases hsmall : r≤5
    · interval_cases r <;> norm_num at *
    · have hlarge : (6:ℝ)≤ r := by exact_mod_cast (show 6≤ r by omega)
      have h₀ : (0:ℝ)< r := by linarith
      have h₁ : 0<(r:ℝ)-1 := by linarith
      have h₂ : 0<(r:ℝ)-5 := by linarith
      have h₃ : 0<3*(r:ℝ)-13 := by linarith
      have : 0<(6/31:ℝ)*(r:ℝ)*((r:ℝ)-1)*((r:ℝ)-5)*(3*(r:ℝ)-13) := by positivity
      linarith
  constructor
  · simpa only [hrcard] using hr
  · intro i j hi hj; exact minimizer_equal (by norm_num) hxc hmin hi hj

/-- Every nonzero equality vector with at most four coordinates is uniform on
one branch or exactly four branches. -/
theorem four_zero_support {n : ℕ} (hn : n≤4) (x : Fin n → ℝ) (hx : ∀i,0≤ x i)
    (hs : 0<∑i,x i) (hz : form (4/7) x=0) :
    ((Finset.univ.filter (fun i => x i≠0)).card=1 ∨
      (Finset.univ.filter (fun i => x i≠0)).card=4) ∧
    (∀i j,0< x i → 0< x j → x i=x j) := by
  classical
  have hxc : x∈simplex n (∑i,x i) := ⟨hx,rfl⟩
  have hmin : IsMinOn (form (4/7)) (simplex n (∑i,x i)) x := by
    intro y hy; rw [hz]; exact four_quartic hn y hy.1
  obtain ⟨r,a,hrcard,hr₁,hrn,ha,hm⟩ := uniform_moments (by norm_num) hs hxc hmin
  have hprod : a^4*((2/7:ℝ)*(r:ℝ)*((r:ℝ)-1)*((r:ℝ)-4)*(2*(r:ℝ)-11))=0 := by
    calc _ = form (4/7) x := by
           unfold form
           rw [hm 1 (by norm_num),hm 2 (by norm_num),hm 3 (by norm_num),hm 4 (by norm_num)]
           ring
         _ = 0 := hz
  have hp : (2/7:ℝ)*(r:ℝ)*((r:ℝ)-1)*((r:ℝ)-4)*(2*(r:ℝ)-11)=0 :=
    (mul_eq_zero.mp hprod).resolve_left (ne_of_gt (pow_pos ha 4))
  have hr4 : r≤4 := hrn.trans hn
  have hr : r=1 ∨ r=4 := by interval_cases r <;> norm_num at *
  constructor
  · simpa only [hrcard] using hr
  · intro i j hi hj; exact minimizer_equal (by norm_num) hxc hmin hi hj

end FourLeaf
