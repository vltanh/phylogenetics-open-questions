module
public import Mathlib
@[expose] public noncomputable section
namespace ClockTree
open MeasureTheory
open scoped BigOperators
inductive Tree (n : ℕ) where
 | leaf (i : Fin n)
 | fork (left right : Tree n)
deriving DecidableEq
def tips {n : ℕ} : Tree n → List (Fin n)
 | .leaf i => [i]
 | .fork l r => tips l ++ tips r
def allClades {n : ℕ} : Tree n → Finset (Finset (Fin n))
 | .leaf i => {{i}}
 | .fork l r => insert (tips (.fork l r)).toFinset (allClades l ∪ allClades r)
def edges {n : ℕ} : Tree n → Finset (Finset (Fin n))
 | .leaf _ => ∅
 | .fork l r => allClades l ∪ allClades r
def full {n : ℕ} (T : Tree n) := (tips T).Nodup ∧ (tips T).toFinset=Finset.univ
abbrev Clade (n : ℕ) := Finset (Fin n)
abbrev Clock (n : ℕ) := Clade n → ℝ
def clockLaw {n : ℕ} (T : Tree n) (G : Measure (Clock n)) :=
  IsProbabilityMeasure G ∧ ∀ᵐ w ∂G, (∀ C∈edges T, 0<w C) ∧ (∀ C∉edges T,w C=0)
abbrev IncIdx {n : ℕ} (T : Tree n) (d : ℕ) := Fin d × {C // C∈edges T}
def incrementLaw {n d : ℕ} (T : Tree n) (w : Clock n) : Measure (IncIdx T d → ℝ) :=
  Measure.pi fun j => ProbabilityTheory.gaussianReal 0 (w j.2.1).toNNReal
def incrementMixture {n d : ℕ} (T : Tree n) (G : Measure (Clock n)) : Measure (IncIdx T d → ℝ) :=
  G.bind (incrementLaw T)
def tipSum {n d : ℕ} (T : Tree n) (root : Fin d → ℝ) (x : IncIdx T d → ℝ) :
    Fin d → Fin n → ℝ := fun j i =>
  root j+∑ e : {C // C∈edges T}, if i∈e.1 then x (j,e) else 0
def tipLaw {n d : ℕ} (T : Tree n) (G : Measure (Clock n)) (root : Fin d → ℝ) :=
  Measure.map (tipSum T root) (incrementMixture T G)
def incDensity {n d : ℕ} (T : Tree n) (G : Measure (Clock n)) (x : IncIdx T d → ℝ) :=
  ∫⁻ w, ∏ j : IncIdx T d, ProbabilityTheory.gaussianPDF 0 (w j.2.1).toNNReal (x j) ∂G
def tipFourier {n d : ℕ} (P : Measure (Fin d → Fin n → ℝ)) (t : Fin d → Fin n → ℝ) :=
  ∫ x, Complex.exp (Complex.I * (↑(∑ j,∑ i,t j i*x j i) : ℂ)) ∂P

def query {n d : ℕ} (t : Fin d → Fin n → ℝ) (C : Clade n) :=
  (∑ j,(∑ i∈C,t j i)^2)/2
def observed {n d : ℕ} (T : Tree n) (G : Measure (Clock n)) (t : Fin d → Fin n → ℝ) :=
  ∫ w,Real.exp (-(∑ C∈edges T,w C*query t C)) ∂G
def pad {n : ℕ} (T : Tree n) (x : {C // C∈edges T} → ℝ) : Clock n :=
  fun C => if h : C∈edges T then x ⟨C,h⟩ else 0
def productLaw {n : ℕ} (T : Tree n) (G : Measure (Clock n)) :=
  ∃ ν : {C // C∈edges T} → Measure ℝ, (∀ e, IsProbabilityMeasure (ν e)) ∧
    G=Measure.map (pad T) (Measure.pi ν)
def smoothLaw {n : ℕ} (T : Tree n) (G : Measure (Clock n)) :=
  ∃ f : ({C // C∈edges T} → ℝ) → ℝ, ContDiff ℝ ⊤ f ∧ HasCompactSupport f ∧
    (∀ x,0≤ f x) ∧ G=Measure.map (pad T) (volume.withDensity fun x => ENNReal.ofReal (f x))
def scalarPoly (p a b : ℝ) := (p-a-b)^2-4*a*b
def K {n : ℕ} (T : Tree n) (w : Clock n) (i j : Fin n) :=
  ∑ C∈edges T, if i∈C ∧ j∈C then w C else 0
def tipGaussian {n d : ℕ} (T : Tree n) (w : Clock n) (root : Fin d → ℝ)
    (x : Fin d → Fin n → ℝ) : ℝ :=
  let cov : Matrix (Fin n) (Fin n) ℝ := K T w
  ∏ j, (((2*Real.pi)^n * cov.det).sqrt)⁻¹ *
    Real.exp (-(∑ i, ∑ k, (x j i-root j) * (cov⁻¹) i k * (x j k-root j))/2)
def tipDensity {n d : ℕ} (T : Tree n) (G : Measure (Clock n)) (root : Fin d → ℝ)
    (x : Fin d → Fin n → ℝ) :=
  ∫⁻ w, ENNReal.ofReal (tipGaussian T w root x) ∂G

def tilt {n : ℕ} (T : Tree n) (w : Clock n) :=
  Real.exp (-(∑ C∈edges T,(C.card:ℝ)^2*w C/2))
def tiltedMeans {n : ℕ} (T : Tree n) (G : Measure (Clock n)) : Clock n :=
  fun C => (∫ w,w C*tilt T w ∂G)/(∫ w,tilt T w ∂G)
def probe2 {n : ℕ} (u : Fin n → ℝ) : Fin 2 → Fin n → ℝ := ![fun _ => 1,u]
def impulse {n : ℕ} (i : Fin n) : Fin n → ℝ := fun j => if j=i then 1 else 0

def mix {B H : ℕ} (f : Fin B → Fin H → ℝ) (w : Fin H → ℝ) (b : Fin B) := ∑ h,w h*f b h
def simplex {H : ℕ} (w : Fin H → ℝ) := (∀ h,0≤w h) ∧ ∑ h,w h=1
def logLik {B H : ℕ} (f : Fin B → Fin H → ℝ) (w : Fin H → ℝ) := ∑ b,Real.log (mix f w b)
def score {B H : ℕ} (f : Fin B → Fin H → ℝ) (w : Fin H → ℝ) (h : Fin H) :=
  ∑ b,f b h/mix f w b

abbrev Cut (n : ℕ) := Finset (Clade n)
def splitInto {n : ℕ} (S S' : Cut n) := ∃ C∈S, ∃ L R : Clade n,
  L.Nonempty ∧ R.Nonempty ∧ Disjoint L R ∧ L ∪ R=C ∧ S'=insert L (insert R (S.erase C))
def ranked {n : ℕ} (s : Fin (n-1) → Cut n) :=
  (∀ h, (h:ℕ)=0 → ∃ L R : Clade n, L.Nonempty ∧ R.Nonempty ∧
     Disjoint L R ∧ L∪R=Finset.univ ∧ s h={L,R}) ∧
  (∀ h k, (k:ℕ)=(h:ℕ)+1 → splitInto (s h) (s k)) ∧
  (∀ h, (h:ℕ)+1=n-1 → s h=Finset.univ.image (fun i : Fin n => ({i}:Clade n)))
def epochQuery {n : ℕ} (s : Cut n) (t : Fin n → ℝ) := (∑ C∈s,(∑ i∈C,t i)^2)/2
def calendar {n : ℕ} (s : Fin (n-1) → Cut n) (G : Measure (Fin (n-1) → ℝ)) (t : Fin n → ℝ) :=
  ∫ U, Real.exp (-(∑ h,U h*epochQuery (s h) t)) ∂G
def epochLaw {n : ℕ} (G : Measure (Fin (n-1) → ℝ)) :=
  IsProbabilityMeasure G ∧ ∀ᵐ U ∂G, ∀ h,0<U h
end ClockTree

namespace ClockTreeChallenge
open ClockTree MeasureTheory Set Filter
open scoped BigOperators Topology

theorem joint_density {n d : ℕ} (T : Tree n) (G : Measure (Clock n)) (hG : clockLaw T G) :
    incrementMixture (d:=d) T G=volume.withDensity (incDensity T G) := by
  sorry

theorem tip_density {n d : ℕ} (hn : 2≤n) (T : Tree n) (hT : full T)
    (G : Measure (Clock n)) (hg : clockLaw T G) (root : Fin d → ℝ) :
    tipLaw T G root=volume.withDensity (tipDensity T G root) := by
  sorry

theorem tip_transform {n d : ℕ} (T : Tree n) (G : Measure (Clock n)) (hG : clockLaw T G)
    (root : Fin d → ℝ) (t : Fin d → Fin n → ℝ) :
    ‖tipFourier (tipLaw T G root) t‖=observed T G t := by
  sorry

theorem scalar_fork (a b : ℝ) : scalarPoly ((a+b)^2/2) (a^2/2) (b^2/2)=0 := by
  sorry

theorem invisible_nonzero : scalarPoly 1 1 1=-3 := by
  sorry

theorem planar_fork (r a b : ℝ) (hr : 0<r) (ha : 0<a) (hb : 0<b)
    (ab : |a-b|<r) (rs : r<a+b) :
    ∃ x y : ℝ, x^2+y^2=a^2 ∧ (r-x)^2+y^2=b^2 := by
  sorry

theorem planar_open_image {n : ℕ} (T : Tree n) (hf : full T) (hn : 2≤n)
    (q : {C // C∈edges T} → ℝ) (box : ∀ e,(2:ℝ)/5<q e ∧ q e<3/5) :
    ∃ t : Fin 2 → Fin n → ℝ, ∀ e, query t e.1=q e := by
  sorry

theorem tilted_hessian {n : ℕ} (T : Tree n) (hf : full T) (hn : 2≤n)
    (G : Measure (Clock n)) (hg : clockLaw T G) (i j : Fin n) :
    let f := fun s t : ℝ => Real.log (observed T G (probe2 (s • impulse i+t • impulse j)))
    -(deriv (fun s => deriv (f s) 0) 0) = K T (tiltedMeans T G) i j ∧
    ∀ C∈edges T,0<tiltedMeans T G C := by
  sorry

theorem two_identifies {n : ℕ} (hn : 2≤n) (T U : Tree n) (hT : full T) (hU : full U)
    (G H : Measure (Clock n)) (hG : clockLaw T G) (hH : clockLaw U H)
    (same : ∀ t : Fin 2 → Fin n → ℝ, observed T G t=observed U H t) :
    edges T=edges U ∧ G=H := by
  sorry

theorem tip_laws_identify {n : ℕ} (hn : 2≤n) (T U : Tree n) (hT : full T) (hU : full U)
    (G H : Measure (Clock n)) (hG : clockLaw T G) (hH : clockLaw U H)
    (root root' : Fin 2 → ℝ) (same : tipLaw T G root=tipLaw U H root') :
    edges T=edges U ∧ G=H := by
  sorry

theorem scalar_obstruction {n : ℕ} (hn : 3≤n) (T : Tree n) (hT : full T) :
    ∃ G H : Measure (Clock n), clockLaw T G ∧ clockLaw T H ∧ smoothLaw T G ∧
      smoothLaw T H ∧ G≠H ∧ ∀ t : Fin 1 → Fin n → ℝ, observed T G t=observed T H t := by
  sorry

theorem two_tip_scalar (T U : Tree 2) (hT : full T) (hU : full U)
    (G H : Measure (Clock 2)) (hG : clockLaw T G) (hH : clockLaw U H)
    (same : ∀ t : Fin 1 → Fin 2 → ℝ, observed T G t=observed U H t) :
    edges T=edges U ∧ G=H := by
  sorry

theorem finite_scalar_identifies {n : ℕ} (hn : 2≤n) (T U : Tree n) (hT : full T) (hU : full U)
    (G H : Measure (Clock n)) (hG : clockLaw T G) (hH : clockLaw U H)
    (fg : ∃ S : Finset (Clock n), G ((S : Set (Clock n))ᶜ)=0)
    (fh : ∃ S : Finset (Clock n), H ((S : Set (Clock n))ᶜ)=0)
    (same : ∀ t : Fin 1 → Fin n → ℝ, observed T G t=observed U H t) :
    edges T=edges U ∧ G=H := by
  sorry

theorem independent_ratio (hi hj hv : ℝ) (hi0 : 0<hi) (hj0 : 0<hj) (hv0 : 0<hv) :
    Real.sqrt ((hv*hi)*(hv*hj)/(hi*hj))=hv := by
  sorry

theorem independent_identifies {n : ℕ} (hn : 2≤n) (T U : Tree n) (hT : full T) (hU : full U)
    (G H : Measure (Clock n)) (hG : clockLaw T G) (hH : clockLaw U H)
    (pg : productLaw T G) (ph : productLaw U H)
    (same : ∀ t : Fin 1 → Fin n → ℝ, observed T G t=observed U H t) :
    edges T=edges U ∧ G=H := by
  sorry

theorem calendar_difference (x y rest : ℝ) :
    ((x+y)^2+rest)/2-(x^2+y^2+rest)/2=x*y := by
  sorry

theorem child_inverse (s v : ℝ) (positive : 0<s^2-4*v) :
    let x := (s+Real.sqrt (s^2-4*v))/2
    let y := (s-Real.sqrt (s^2-4*v))/2
    x+y=s ∧ x*y=v ∧ x≠y := by
  sorry

theorem ranked_open_image {n : ℕ} (hn : 2≤n) (s : Fin (n-1) → Cut n) (hs : ranked s) :
    ∃ V : Set (Fin (n-1) → ℝ), IsOpen V ∧ V.Nonempty ∧
      (∀ z∈V,∀ h,0<z h) ∧ ∀ z∈V, ∃ t : Fin n → ℝ, ∀ h,epochQuery (s h) t=z h := by
  sorry

theorem ranked_identifies {n : ℕ} (hn : 2≤n) (s t : Fin (n-1) → Cut n)
    (hs : ranked s) (ht : ranked t) (G H : Measure (Fin (n-1) → ℝ))
    (hG : epochLaw (n:=n) G) (hH : epochLaw (n:=n) H)
    (same : ∀ u,calendar s G u=calendar t H u) : s=t ∧ G=H := by
  sorry

theorem date_rescaling (time total : ℝ) (h : 0<time) : time*(total/time)=total := by
  sorry

theorem score_budget {B H : ℕ} (f : Fin B → Fin H → ℝ) (w : Fin H → ℝ)
    (positive : ∀ b,0<mix f w b) : ∑ h,w h*score f w h=B := by
  sorry

theorem likelihood_gap {B H : ℕ} (f : Fin B → Fin H → ℝ) (p w : Fin H → ℝ)
    (hw : simplex w) (pm : ∀ b,0<mix f p b) (wm : ∀ b,0<mix f w b)
    (M : ℝ) (upper : ∀ h,score f p h≤M) : logLik f w-logLik f p≤M-B := by
  sorry

theorem likelihood_optimality {B H : ℕ} (f : Fin B → Fin H → ℝ) (p : Fin H → ℝ)
    (hp : simplex p) (hf : ∀ b h,0<f b h) :
    (∀ w,simplex w → logLik f w≤logLik f p) ↔ ∀ h,score f p h≤B := by
  sorry
end ClockTreeChallenge
