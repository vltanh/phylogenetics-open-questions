module

public import RootBlobImage.BranchDefs
public import RootBlobImage.RouteImage

@[expose] public section
namespace RootBlobImage

private theorem rate_shrink (a : Channel) (ha : Admissible a) (hra : K3Rates a)
    (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
    Admissible (mul a (jc t)) ∧ K3Rates (mul a (jc t)) := by
  refine ⟨mul_admissible ha (jc_strict ht ht').adm, ?_⟩
  have step : ∀ x y z : ℝ, 0 < x → y*z ≤ x → (y*t)*(z*t) ≤ x*t := by
    intro x y z hx h
    calc
      (y*t)*(z*t) = (y*z)*(t*t) := by ring
      _ ≤ x*(t*t) := mul_le_mul_of_nonneg_right h (by positivity)
      _ ≤ x*t := mul_le_mul_of_nonneg_left (by nlinarith) hx.le
  exact ⟨step _ _ _ ha.x_pos hra.1, step _ _ _ ha.y_pos hra.2.1,
    step _ _ _ ha.z_pos hra.2.2⟩

private theorem branch_strict {I : Type*} [Fintype I] (L : Branch I) (a : Channel)
    (ha : Admissible a) (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
    Strict (pathMixture L.weight L.length t a) := by
  apply mean_strict L.weight L.positive L.total (fun i => mul a (jc (t ^ L.length i)))
  intro i
  exact mul_strict ha (jc_strict (pow_pos ht _) (path_power_lt_one ht.le ht' _ (L.live i))).adm

private theorem adjust_branch {I : Type*} [Fintype I] (L : Branch I)
    (a : Channel) (ha : Admissible a) (hra : K3Rates a) (t c : ℝ)
    (hc : 0 < c) (h : c < pathCoefficient L.weight L.length t) :
    ∃ b, Admissible b ∧ K3Rates b ∧ pathMixture L.weight L.length t b = mul a (jc c) := by
  let d := pathCoefficient L.weight L.length t
  have hd : 0 < d := hc.trans h
  obtain ⟨h₁,h₂⟩ := rate_shrink a ha hra (c/d) (div_pos hc hd) ((div_lt_one hd).mpr h)
  refine ⟨_,h₁,h₂,?_⟩
  rw [path_mixture_factor]
  change mul (mul a (jc (c/d))) (jc d) = _
  ext <;> dsimp [mul,jc] <;> field_simp

theorem k3_binary_image {I J : Type*} [Fintype I] [Fintype J] (L : Branch I) (R : Branch J)
    (e : Channel) :
    (∃ p t : ℝ, ∃ a b : Channel, 0 < p ∧ p < 1 ∧ 0 < t ∧ t < 1 ∧
      Admissible a ∧ K3Rates a ∧ Admissible b ∧ K3Rates b ∧ binaryMean L R p t a b = e) ↔
    Strict e := by
  constructor
  · rintro ⟨p,t,a,b,hp,hp',ht,ht',ha,_,hb,_,rfl⟩
    exact blend_strict hp hp' (branch_strict L a ha t ht ht') (branch_strict R b hb t ht ht')
  intro he
  let n := max (Finset.univ.sup L.length) (Finset.univ.sup R.length)
  let t := pathTime e n
  have hl : ∀ i, L.length i ≤ n := fun i => le_trans
    (Finset.le_sup (f := L.length) (Finset.mem_univ i)) (le_max_left _ _)
  have hr : ∀ i, R.length i ≤ n := fun i => le_trans
    (Finset.le_sup (f := R.length) (Finset.mem_univ i)) (le_max_right _ _)
  have h₁ := (path_coefficient_gap L.weight L.length n
    (fun i => (L.positive i).le) L.total hl he).2
  have h₂ := (path_coefficient_gap R.weight R.length n
    (fun i => (R.positive i).le) R.total hr he).2
  let c := (1-margin e + min (pathCoefficient L.weight L.length t)
    (pathCoefficient R.weight R.length t)) / 2
  have hm := lt_min h₁ h₂
  have hc : 1-margin e < c := by dsimp only [c,t]; linarith
  have hd : 0 < c := by linarith [(margin_bounds e).1, he.adm.x_pos]
  have hlt : c < min (pathCoefficient L.weight L.length t)
      (pathCoefficient R.weight R.length t) := by dsimp only [c,t]; linarith
  obtain ⟨a,b,p,ha,hb,hra,hrb,hp,hp',heq⟩ :=
    k3_mixture (amplified_strict_of_gap he hd hc)
  obtain ⟨a',ha',hra',ea⟩ := adjust_branch L a ha hra t c hd (lt_min_iff.mp hlt).1
  obtain ⟨b',hb',hrb',eb⟩ := adjust_branch R b hb hrb t c hd (lt_min_iff.mp hlt).2
  have ht := path_time_bounds he n
  refine ⟨p,t,a',b',hp,hp',ht.1,ht.2,ha',hra',hb',hrb',?_⟩
  have he' : mul (blend p a b) (jc c) = e := by
    rw [heq]
    ext <;> dsimp [mul,jc,amplify] <;> field_simp
  unfold binaryMean
  rw [ea,eb]
  exact Eq.trans (by ext <;> dsimp [mul,jc,blend] <;> ring) he'

end RootBlobImage
