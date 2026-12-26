import MonomialWhitney

noncomputable section
namespace WaldWhitney
open Filter Topology Set
variable {I E F : Type*} [Fintype I] [Fintype E] [Fintype F]

/-- In a forest application I is the ordered taxon-pair set. The diagonal
has empty paths, and pairs from different components have present=false.
The proof works for any finite table of this form. -/
structure PathChart (I E : Type*) where
  present : I → Bool
  path : I → Finset E

def pathSum (G : PathChart I E) : Coord E →ₗ[ℝ] Coord I where
  toFun t i := if G.present i then ∑ e ∈ G.path i, t e else 0
  map_add' a b := by ext i; by_cases hi : G.present i <;> simp [hi,Finset.sum_add_distrib]
  map_smul' t a := by ext i; by_cases hi : G.present i <;> simp [hi,Finset.mul_sum]

def productChart (G : PathChart I E) (q : Coord E) (i : I) : ℝ :=
  if G.present i then ∏ e ∈ G.path i, q e else 0

def parameter (G : PathChart I E) (t : Coord E) (i : I) : ℝ :=
  if G.present i then Real.exp (pathSum G t i) else 0

def Grove (G : PathChart I E) : Set (Coord I) := {x | ∃ t : Coord E, (∀e,t e<0) ∧ parameter G t=x}

omit [Fintype I] [Fintype E] in
theorem chart_products (G : PathChart I E) (t : Coord E) :
    parameter G t=productChart G (fun e => Real.exp (t e)) := by
  ext i; by_cases hi : G.present i <;> simp [parameter,productChart,pathSum,hi,Real.exp_sum]

omit [Fintype I] [Fintype E] in
theorem grove_iff_products (G : PathChart I E) (x : Coord I) : x∈Grove G ↔
    ∃ q : Coord E, (∀e, q e∈Ioo 0 1) ∧ productChart G q=x := by
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨_,fun e => ⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr (ht e)⟩,(chart_products G t).symm⟩
  · rintro ⟨q,hq,rfl⟩
    refine ⟨fun e => Real.log (q e),fun e => Real.log_neg (hq e).1 (hq e).2,?_⟩
    rw [chart_products]; simp only [Real.exp_log (hq _).1]

def translate (G : PathChart I E) (x : Coord I) : Coord I :=
  fun i => x i+(if G.present i then 0 else 1)

omit [Fintype I] [Fintype E] in
theorem continuous_translate (G : PathChart I E) : Continuous (translate G) := by
  apply continuous_pi; intro i
  exact (continuous_apply i).add continuous_const

omit [Fintype I] [Fintype E] in
theorem translated_param (G : PathChart I E) (t : Coord E) (i : I) :
    translate G (parameter G t) i=Real.exp (pathSum G t i) := by
  by_cases hi : G.present i <;> simp [translate,parameter,pathSum,hi]

omit [Fintype I] [Fintype E] in
theorem translated_orbit (G : PathChart I E) : MapsTo (translate G) (Grove G) (Orbit (LinearMap.range (pathSum G))) := by
  rintro _ ⟨t,_,rfl⟩
  exact ⟨fun i => by rw [translated_param]; exact Real.exp_pos _,⟨t,by ext i; simp [logs,translated_param]⟩⟩

def active (G : PathChart I E) (H : PathChart I F) : Set I := {i | H.present i ∨ ¬ G.present i}

omit [Fintype I] [Fintype E] [Fintype F] in
theorem translated_face (G : PathChart I E) (H : PathChart I F) {x : Coord I} (h : x∈Grove H) :
    OnFace (active G H) (translate G x) := by
  obtain ⟨t,_,rfl⟩ := h
  constructor
  · intro i hi
    by_cases a : G.present i <;> by_cases b : H.present i <;>
      simp_all [active,translate,parameter,Real.exp_pos,OnFace]
    positivity
  · intro i hi
    by_cases a : G.present i <;> by_cases b : H.present i <;>
      simp_all [active,translate,parameter]

/-- The differential range in log edge coordinates, valid on the entire open grove. -/
def chartTangent (G : PathChart I E) (x : Coord I) := Tangent (LinearMap.range (pathSum G)) (translate G x)

omit [Fintype E] in
theorem parameter_derivative (G : PathChart I E) (t u : Coord E) :
    HasDerivAt (fun s : ℝ => parameter G (t+s • u))
      (diagMul (translate G (parameter G t)) (pathSum G u)) 0 := by
  apply hasDerivAt_pi.mpr
  intro i
  by_cases hi : G.present i
  · have h := ((hasDerivAt_const 0 (pathSum G t i)).add
      ((hasDerivAt_id (0:ℝ)).mul_const (pathSum G u i))).exp
    simpa [parameter,hi,map_add,map_smul,translated_param,diagMul] using h
  · simpa [parameter,hi,diagMul,translated_param,pathSum] using hasDerivAt_const (0:ℝ) (0:ℝ)

omit [Fintype I] in
theorem parameter_directions (G : PathChart I E) (t : Coord E) (ht : ∀e,t e<0) (u : Coord E) :
    ∀ᶠ s : ℝ in 𝓝 0, parameter G (t+s • u)∈Grove G := by
  have each (e : E) : ∀ᶠ s : ℝ in 𝓝 0, (t+s • u) e < 0 := by
    have con : Continuous (fun s : ℝ => t e + s*u e) := continuous_const.add (continuous_id.mul continuous_const)
    exact con.continuousAt.eventually_lt continuousAt_const (by simpa using ht e)
  filter_upwards [(Filter.eventually_all).2 each] with s hs
  exact ⟨_,hs,rfl⟩

theorem tangent_by_curves (G : PathChart I E) (t : Coord E) (ht : ∀e,t e<0)
    (v : Coord I) (hv : v∈chartTangent G (parameter G t)) :
    ∃ γ : ℝ → Coord I, γ 0=parameter G t ∧ (∀ᶠ s in 𝓝 0, γ s∈Grove G) ∧ HasDerivAt γ v 0 := by
  obtain ⟨h,⟨u,rfl⟩,rfl⟩ := hv
  exact ⟨fun s => parameter G (t+s • u),by simp,parameter_directions G t ht u,parameter_derivative G t u⟩

omit [Fintype E] [Fintype F] in
/-- Complete moving-secant version of Whitney (B) for adjacent path-product groves. -/
theorem wald_whitney_b (G : PathChart I E) (H : PathChart I F)
    (frontier : Grove H ⊆ closure (Grove G))
    (x y : ℕ → Coord I) (p : Coord I) (upper : ∀ n, x n∈Grove G)
    (lower : ∀ n, y n∈Grove H) (base : p∈Grove H)
    (xp : Tendsto x atTop (𝓝 p)) (yp : Tendsto y atTop (𝓝 p))
    (C T : Submodule ℝ (Coord I)) (lines : PlaneLimit (fun n => secantLine (x n) (y n)) C)
    (planes : PlaneLimit (fun n => chartTangent G (x n)) T) : C ≤ T := by
  have trans := continuous_translate G
  apply orbit_whitney_b (LinearMap.range (pathSum G)) (active G H)
    (fun n => translate G (x n)) (fun n => translate G (y n)) (translate G p)
    (fun n => translated_orbit G (upper n))
    (fun n => (translated_orbit G).closure trans (frontier (lower n)))
    (fun n => translated_face G H (lower n)) (translated_face G H base)
    (trans.continuousAt.tendsto.comp xp) (trans.continuousAt.tendsto.comp yp) C T _ planes
  have unchanged (a b : Coord I) : secantLine (translate G a) (translate G b)=secantLine a b := by
    unfold secantLine
    congr 2
    ext i; simp [translate]
  simpa only [unchanged] using lines

end WaldWhitney
