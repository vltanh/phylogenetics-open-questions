module
public import ClockTree.Main
public noncomputable section

namespace ClockTreeChallenge
open ClockTree MeasureTheory Set Filter
open scoped BigOperators Topology

theorem joint_density {n d : ℕ} (T : Tree n) (G : Measure (Clock n)) (hG : clockLaw T G) :
    incrementMixture (d:=d) T G=volume.withDensity (incDensity T G) := by
  exact ClockTree.joint_density (d:=d) T G hG

theorem tip_density {n d : ℕ} (hn : 2≤n) (T : Tree n) (hT : full T)
    (G : Measure (Clock n)) (hg : clockLaw T G) (root : Fin d → ℝ) :
    tipLaw T G root=volume.withDensity (tipDensity T G root) := by
  exact ClockTree.tip_density hn T hT G hg root

theorem tip_transform {n d : ℕ} (T : Tree n) (G : Measure (Clock n)) (hG : clockLaw T G)
    (root : Fin d → ℝ) (t : Fin d → Fin n → ℝ) :
    ‖tipFourier (tipLaw T G root) t‖=observed T G t := by
  exact ClockTree.tip_transform T G hG root t

theorem scalar_fork (a b : ℝ) : scalarPoly ((a+b)^2/2) (a^2/2) (b^2/2)=0 := by
  exact ClockTree.scalar_fork a b

theorem invisible_nonzero : scalarPoly 1 1 1=-3 := by
  exact ClockTree.invisible_nonzero

theorem planar_fork (r a b : ℝ) (hr : 0<r) (ha : 0<a) (hb : 0<b)
    (ab : |a-b|<r) (rs : r<a+b) :
    ∃ x y : ℝ, x^2+y^2=a^2 ∧ (r-x)^2+y^2=b^2 := by
  exact ClockTree.planar_fork r a b hr ha hb ab rs

theorem planar_open_image {n : ℕ} (T : Tree n) (hf : full T) (hn : 2≤n)
    (q : {C // C∈edges T} → ℝ) (box : ∀ e,(2:ℝ)/5<q e ∧ q e<3/5) :
    ∃ t : Fin 2 → Fin n → ℝ, ∀ e, query t e.1=q e := by
  exact ClockTree.planar_open_image T hf hn q box

theorem tilted_hessian {n : ℕ} (T : Tree n) (hf : full T) (hn : 2≤n)
    (G : Measure (Clock n)) (hg : clockLaw T G) (i j : Fin n) :
    let f := fun s t : ℝ => Real.log (observed T G (probe2 (s • impulse i+t • impulse j)))
    -(deriv (fun s => deriv (f s) 0) 0) = K T (tiltedMeans T G) i j ∧
    ∀ C∈edges T,0<tiltedMeans T G C := by
  exact ClockTree.tilted_hessian T hf hn G hg i j

theorem two_identifies {n : ℕ} (hn : 2≤n) (T U : Tree n) (hT : full T) (hU : full U)
    (G H : Measure (Clock n)) (hG : clockLaw T G) (hH : clockLaw U H)
    (same : ∀ t : Fin 2 → Fin n → ℝ, observed T G t=observed U H t) :
    edges T=edges U ∧ G=H := by
  exact ClockTree.two_identifies hn T U hT hU G H hG hH same

theorem tip_laws_identify {n : ℕ} (hn : 2≤n) (T U : Tree n) (hT : full T) (hU : full U)
    (G H : Measure (Clock n)) (hG : clockLaw T G) (hH : clockLaw U H)
    (root root' : Fin 2 → ℝ) (same : tipLaw T G root=tipLaw U H root') :
    edges T=edges U ∧ G=H := by
  exact ClockTree.tip_laws_identify hn T U hT hU G H hG hH root root' same

theorem scalar_obstruction {n : ℕ} (hn : 3≤n) (T : Tree n) (hT : full T) :
    ∃ G H : Measure (Clock n), clockLaw T G ∧ clockLaw T H ∧ smoothLaw T G ∧
      smoothLaw T H ∧ G≠H ∧ ∀ t : Fin 1 → Fin n → ℝ, observed T G t=observed T H t := by
  exact ClockTree.scalar_obstruction hn T hT

theorem two_tip_scalar (T U : Tree 2) (hT : full T) (hU : full U)
    (G H : Measure (Clock 2)) (hG : clockLaw T G) (hH : clockLaw U H)
    (same : ∀ t : Fin 1 → Fin 2 → ℝ, observed T G t=observed U H t) :
    edges T=edges U ∧ G=H := by
  exact ClockTree.two_tip_scalar T U hT hU G H hG hH same

theorem finite_scalar_identifies {n : ℕ} (hn : 2≤n) (T U : Tree n) (hT : full T) (hU : full U)
    (G H : Measure (Clock n)) (hG : clockLaw T G) (hH : clockLaw U H)
    (fg : ∃ S : Finset (Clock n), G ((S : Set (Clock n))ᶜ)=0)
    (fh : ∃ S : Finset (Clock n), H ((S : Set (Clock n))ᶜ)=0)
    (same : ∀ t : Fin 1 → Fin n → ℝ, observed T G t=observed U H t) :
    edges T=edges U ∧ G=H := by
  exact ClockTree.finite_scalar_identifies hn T U hT hU G H hG hH fg fh same

theorem independent_ratio (hi hj hv : ℝ) (hi0 : 0<hi) (hj0 : 0<hj) (hv0 : 0<hv) :
    Real.sqrt ((hv*hi)*(hv*hj)/(hi*hj))=hv := by
  exact ClockTree.independent_ratio hi hj hv hi0 hj0 hv0

theorem independent_identifies {n : ℕ} (hn : 2≤n) (T U : Tree n) (hT : full T) (hU : full U)
    (G H : Measure (Clock n)) (hG : clockLaw T G) (hH : clockLaw U H)
    (pg : productLaw T G) (ph : productLaw U H)
    (same : ∀ t : Fin 1 → Fin n → ℝ, observed T G t=observed U H t) :
    edges T=edges U ∧ G=H := by
  exact ClockTree.independent_identifies hn T U hT hU G H hG hH pg ph same

theorem calendar_difference (x y rest : ℝ) :
    ((x+y)^2+rest)/2-(x^2+y^2+rest)/2=x*y := by
  exact ClockTree.calendar_difference x y rest

theorem child_inverse (s v : ℝ) (positive : 0<s^2-4*v) :
    let x := (s+Real.sqrt (s^2-4*v))/2
    let y := (s-Real.sqrt (s^2-4*v))/2
    x+y=s ∧ x*y=v ∧ x≠y := by
  exact ClockTree.child_inverse s v positive

theorem ranked_open_image {n : ℕ} (hn : 2≤n) (s : Fin (n-1) → Cut n) (hs : ranked s) :
    ∃ V : Set (Fin (n-1) → ℝ), IsOpen V ∧ V.Nonempty ∧
      (∀ z∈V,∀ h,0<z h) ∧ ∀ z∈V, ∃ t : Fin n → ℝ, ∀ h,epochQuery (s h) t=z h := by
  exact ClockTree.ranked_open_image hn s hs

theorem ranked_identifies {n : ℕ} (hn : 2≤n) (s t : Fin (n-1) → Cut n)
    (hs : ranked s) (ht : ranked t) (G H : Measure (Fin (n-1) → ℝ))
    (hG : epochLaw (n:=n) G) (hH : epochLaw (n:=n) H)
    (same : ∀ u,calendar s G u=calendar t H u) : s=t ∧ G=H := by
  exact ClockTree.ranked_identifies hn s t hs ht G H hG hH same

theorem date_rescaling (time total : ℝ) (h : 0<time) : time*(total/time)=total := by
  exact ClockTree.date_rescaling time total h

theorem score_budget {B H : ℕ} (f : Fin B → Fin H → ℝ) (w : Fin H → ℝ)
    (positive : ∀ b,0<mix f w b) : ∑ h,w h*score f w h=B := by
  exact ClockTree.score_budget f w positive

theorem likelihood_gap {B H : ℕ} (f : Fin B → Fin H → ℝ) (p w : Fin H → ℝ)
    (hw : simplex w) (pm : ∀ b,0<mix f p b) (wm : ∀ b,0<mix f w b)
    (M : ℝ) (upper : ∀ h,score f p h≤M) : logLik f w-logLik f p≤M-B := by
  exact ClockTree.likelihood_gap f p w hw pm wm M upper

theorem likelihood_optimality {B H : ℕ} (f : Fin B → Fin H → ℝ) (p : Fin H → ℝ)
    (hp : simplex p) (hf : ∀ b h,0<f b h) :
    (∀ w,simplex w → logLik f w≤logLik f p) ↔ ∀ h,score f p h≤B := by
  exact ClockTree.likelihood_optimality f p hp hf
end ClockTreeChallenge
