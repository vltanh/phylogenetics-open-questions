import LogLimits

noncomputable section
namespace WaldWhitney
open Filter Topology Set
variable {I : Type*} [Fintype I]
abbrev Coord (I : Type*) := I → ℝ

def logs (x : Coord I) : Coord I := fun i => Real.log (x i)
def Orbit (L : Submodule ℝ (Coord I)) : Set (Coord I) := {x | (∀ i, 0<x i) ∧ logs x ∈ L}

def restrict (S : Set I) : Coord I →ₗ[ℝ] Coord S := LinearMap.pi fun i => LinearMap.proj i.val

/-- A linear consistency relation on a subset of coordinates survives finite limits. -/
theorem lift_limit (L : Submodule ℝ (Coord I)) (S : Set I)
    (z : ℕ → Coord I) (hz : ∀ n, z n ∈ L) (a : Coord S)
    (lim : ∀ i : S, Tendsto (fun n => z n i.val) atTop (𝓝 (a i))) :
    ∃ h ∈ L, ∀ i : S, h i.val=a i := by
  classical
  let P := L.map (restrict S)
  have bounded : IsClosed (P : Set (Coord S)) := P.closed_of_finiteDimensional
  have mem : a∈P := bounded.mem_of_tendsto (f:=fun n => restrict S (z n))
    (tendsto_pi_nhds.mpr lim) (Eventually.of_forall fun n => ⟨_,hz n,rfl⟩)
  obtain ⟨h,hh,eq⟩ := mem
  exact ⟨h,hh,fun i => congrFun eq i⟩

theorem closure_logs (L : Submodule ℝ (Coord I)) (S : Set I) (y : Coord I)
    (near : y ∈ closure (Orbit L)) (positive : ∀ i ∈ S, 0<y i) :
    ∃ h ∈ L, ∀ i : S, h i.val=Real.log (y i.val) := by
  obtain ⟨x,hx,lim⟩ := mem_closure_iff_seq_limit.mp near
  exact lift_limit L S (fun n => logs (x n)) (fun n => (hx n).2) _
    (fun i => (Real.continuousAt_log (positive i i.property).ne').tendsto.comp
      (tendsto_pi_nhds.mp lim i))

def diagMul (x : Coord I) : Coord I →ₗ[ℝ] Coord I where
  toFun z i := x i*z i
  map_add' a b := by ext i; simp [mul_add]
  map_smul' t a := by ext i; simp [mul_left_comm]

def Tangent (L : Submodule ℝ (Coord I)) (x : Coord I) := L.map (diagMul x)

/-- Fixed support in the lower stratum. -/
def OnFace (S : Set I) (y : Coord I) := (∀ i ∈ S, 0<y i) ∧ ∀ i ∉ S, y i=0

/-- Every limiting secant has explicit approximants in the moving monomial
tangent spaces, even when the lower points move and the scale is signed. -/
theorem tangent_approximants (L : Submodule ℝ (Coord I)) (S : Set I)
    (x y : ℕ → Coord I) (p v : Coord I) (δ : ℕ → ℝ)
    (upper : ∀ n, x n∈Orbit L) (lower : ∀ n, y n∈closure (Orbit L))
    (fy : ∀ n, OnFace S (y n)) (fp : OnFace S p)
    (xp : Tendsto x atTop (𝓝 p)) (yp : Tendsto y atTop (𝓝 p))
    (nonzero : ∀ n, δ n≠0) (small : Tendsto δ atTop (𝓝 0))
    (sec : ∀ i, Tendsto (fun n => (x n i - y n i)/δ n) atTop (𝓝 (v i))) :
    ∃ w : ℕ → Coord I, (∀ n, w n ∈ Tangent L (x n)) ∧ Tendsto w atTop (𝓝 v) := by
  classical
  choose t ht teq using fun n => closure_logs L S (y n) (lower n) (fy n).1
  let z (n : ℕ) : Coord I := (δ n)⁻¹ • (logs (x n)-t n)
  have hz (n : ℕ) : z n∈L := L.smul_mem _ (L.sub_mem (upper n).2 (ht n))
  have zlim (i : S) : Tendsto (fun n => z n i.val) atTop (𝓝 (v i/p i)) := by
    have h := log_secant (fp.1 i i.property) (fun n => (upper n).1 i) (fun n => (fy n).1 i i.property)
      (tendsto_pi_nhds.mp xp i) (tendsto_pi_nhds.mp yp i) (sec i)
    apply h.congr'
    filter_upwards with n
    simp only [z,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,logs,teq n i,div_eq_inv_mul]
  obtain ⟨h,hh,hval⟩ := lift_limit L S z hz (fun i => v i/p i) zlim
  let K := {i : I | i∈S ∨ v i≠0}
  let kTarget (i : K) : ℝ := if i.val∈S then 0 else 1
  have neg := log_scale_atBot nonzero small
  let b (n : ℕ) : Coord I := (Real.log (δ n))⁻¹ • logs (x n)
  have blim (i : K) : Tendsto (fun n => b n i.val) atTop (𝓝 (kTarget i)) := by
    change Tendsto (fun n => (Real.log (δ n))⁻¹*Real.log (x n i)) _ _
    simp only [←div_eq_inv_mul]
    by_cases mem : i.val∈S
    · simpa only [kTarget,if_pos mem] using log_fixed (fp.1 i mem) (tendsto_pi_nhds.mp xp i) neg
    · have vi := i.property.resolve_left mem
      have rate : Tendsto (fun n => x n i / δ n) atTop (𝓝 (v i)) := by
        simpa only [(fy _).2 i mem,sub_zero] using sec i
      simpa only [kTarget,if_neg mem] using log_vanishing vi (fun n => (upper n).1 i) nonzero neg rate
  obtain ⟨k,hk,kval⟩ := lift_limit L K b (fun n => L.smul_mem _ (upper n).2) kTarget blim
  let w (n : ℕ) := diagMul (x n) (h + (δ n)⁻¹ • k)
  refine ⟨w,fun n => ⟨_,L.add_mem hh (L.smul_mem _ hk),rfl⟩,tendsto_pi_nhds.mpr fun i => ?_⟩
  by_cases si : i∈S
  · have ki : k i=0 := by simpa [kTarget,si] using kval ⟨i,Or.inl si⟩
    have hi := hval ⟨i,si⟩
    have atP := (tendsto_pi_nhds.mp xp i).mul_const (h i)
    have eq : p i*h i = v i := by rw [hi]; field_simp [(fp.1 i si).ne']
    simpa [w,diagMul,ki,eq] using atP
  · have x0 : Tendsto (fun n => x n i) atTop (𝓝 0) := fp.2 i si ▸ tendsto_pi_nhds.mp xp i
    have rate : Tendsto (fun n => x n i / δ n) atTop (𝓝 (v i)) := by
      simpa only [(fy _).2 i si,sub_zero] using sec i
    have eq : v i*k i=v i := by
      by_cases hv : v i=0
      · simp [hv]
      · have ki : k i=1 := by simpa [kTarget,si] using kval ⟨i,Or.inr hv⟩
        simp [ki]
    have ok := (x0.mul_const (h i)).add (rate.mul_const (k i))
    simp only [zero_mul,zero_add,eq] at ok
    apply ok.congr'
    filter_upwards with n
    change x n i*h i+(x n i/δ n)*k i=x n i*(h i+(δ n)⁻¹*k i)
    ring



/-- Sequential inner and outer limit properties of finite-dimensional planes. -/
def PlaneLimit (P : ℕ → Submodule ℝ (Coord I)) (Q : Submodule ℝ (Coord I)) : Prop :=
  (∀ v ∈ Q, ∃ z : ℕ → Coord I, (∀ n, z n∈P n) ∧ Tendsto z atTop (𝓝 v)) ∧
  (∀ (z : ℕ → Coord I) (v : Coord I), (∀ n, z n∈P n) → Tendsto z atTop (𝓝 v) → v∈Q)

def secantLine (x y : Coord I) : Submodule ℝ (Coord I) := Submodule.span ℝ {x-y}

/-- Moving linear projections converging in operator norm give the sequential
plane conditions. One may use the Euclidean orthogonal projections in any fixed
coordinate norm since all finite-dimensional norms here are equivalent. -/
theorem projection_plane_limit (P : ℕ → Submodule ℝ (Coord I)) (Q : Submodule ℝ (Coord I))
    (A : ℕ → Coord I →L[ℝ] Coord I) (B : Coord I →L[ℝ] Coord I)
    (conv : Tendsto A atTop (𝓝 B)) (values : ∀ n v, A n v∈P n)
    (fixN : ∀ n v, v ∈ P n → A n v=v) (fixB : ∀ v, B v=v ↔ v∈Q) : PlaneLimit P Q := by
  constructor
  · intro v hv
    refine ⟨fun n => A n v,fun n => values n v,?_⟩
    have point : Tendsto (fun n => A n v) atTop (𝓝 (B v)) :=
      (isBoundedBilinearMap_apply (𝕜:=ℝ) (E:=Coord I) (F:=Coord I)).continuous.tendsto _ |>.comp (conv.prodMk_nhds tendsto_const_nhds)
    simpa only [(fixB v).2 hv] using point
  · intro z v hz lim
    apply (fixB v).1
    have along : Tendsto (fun n => A n (z n)) atTop (𝓝 (B v)) :=
      (isBoundedBilinearMap_apply (𝕜:=ℝ) (E:=Coord I) (F:=Coord I)).continuous.tendsto _ |>.comp (conv.prodMk_nhds lim)
    exact tendsto_nhds_unique along (lim.congr' (Eventually.of_forall fun n => (fixN n _ (hz n)).symm))

/-- For any convergent sequence of secant lines and convergent tangent planes
the entire limiting secant line is contained in the limiting tangent plane. -/
theorem orbit_whitney_b (L : Submodule ℝ (Coord I)) (S : Set I)
    (x y : ℕ → Coord I) (p : Coord I) (upper : ∀ n, x n∈Orbit L)
    (lower : ∀ n, y n∈closure (Orbit L)) (fy : ∀ n, OnFace S (y n)) (fp : OnFace S p)
    (xp : Tendsto x atTop (𝓝 p)) (yp : Tendsto y atTop (𝓝 p))
    (C T : Submodule ℝ (Coord I)) (lines : PlaneLimit (fun n => secantLine (x n) (y n)) C)
    (planes : PlaneLimit (fun n => Tangent L (x n)) T) : C ≤ T := by
  classical
  intro v hv
  by_cases zero : v=0
  · rw [zero]; exact T.zero_mem
  obtain ⟨i,vi⟩ : ∃ i, v i≠0 := by
    by_contra! all
    exact zero (funext all)
  obtain ⟨w,hw,lim⟩ := lines.1 v hv
  choose a ha using fun n => Submodule.mem_span_singleton.mp (hw n)
  have coord (n : ℕ) (j : I) : a n * (x n j-y n j)=w n j := congrFun (ha n) j
  let δ (n : ℕ) := if a n=0 then 1 else (a n)⁻¹
  have nonzero (n : ℕ) : δ n≠0 := by unfold δ; split_ifs <;> simp_all
  have wi : ∀ᶠ n in atTop, w n i≠0 := (tendsto_pi_nhds.mp lim i).eventually_ne vi
  have small : Tendsto δ atTop (𝓝 0) := by
    have good := ((tendsto_pi_nhds.mp xp i).sub (tendsto_pi_nhds.mp yp i)).div
      (tendsto_pi_nhds.mp lim i) vi
    simp only [sub_self,zero_div] at good
    apply good.congr'
    filter_upwards [wi] with n hn
    change (x n i-y n i)/w n i=δ n
    rw [←coord] at hn ⊢
    have both := mul_ne_zero_iff.mp hn
    simp [δ,both.1,div_eq_mul_inv,both.2,mul_assoc]
  have sec (j : I) : Tendsto (fun n => (x n j-y n j)/δ n) atTop (𝓝 (v j)) := by
    apply (tendsto_pi_nhds.mp lim j).congr'
    filter_upwards [wi] with n hn
    have an : a n≠0 := fun h => hn (by rw [←coord,h,zero_mul])
    simp [δ,an,←coord n j,div_eq_mul_inv,mul_comm]
  obtain ⟨z,hz,zlim⟩ := tangent_approximants L S x y p v δ upper lower fy fp xp yp nonzero small sec
  exact planes.2 z v hz zlim

end WaldWhitney
