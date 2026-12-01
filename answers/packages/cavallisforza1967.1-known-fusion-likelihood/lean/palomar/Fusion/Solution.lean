module
public import Fusion.Main
public import Fusion.Weights

public noncomputable section

namespace FusionChallenge
open Fusion
open scoped BigOperators

theorem pulse_squared (w a b : ℝ) (hw : 0 ≤ w) (hw' : w ≤ 1) :
    squareRootPulse w a b ^ 2 = w*a^2 + (1-w)*b^2 := by
  exact Fusion.pulse_squared w a b hw hw'

theorem pulse_unit {I : Type*} [Fintype I] (w : ℝ) (hw : 0 ≤ w) (hw' : w ≤ 1)
    (a b : I → ℝ) (ha : ∑ i, a i ^ 2 = 1) (hb : ∑ i, b i ^ 2 = 1) :
    ∑ i, squareRootPulse w (a i) (b i) ^ 2 = 1 := by
  exact Fusion.pulse_unit w hw hw' a b ha hb

theorem pulse_eq_chord (w a b : ℝ) (hw : 0 < w) (hw' : w < 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    squareRootPulse w a b = w*a + (1-w)*b ↔ a = b := by
  exact Fusion.pulse_eq_chord w a b hw hw' ha hb

theorem two_copy_example :
    let heterozygous := fun p : ℝ => 2*p*(1-p)
    heterozygous ((0+1)/2) = 1/2 ∧ (heterozygous 0 + heterozygous 1)/2 = 0 := by
  exact Fusion.two_copy_example

theorem donor_cover {V H : Type*} (parents : H → V × V) (s : Set V) :
    covers parents s ↔ ∃ donor : H → V, (∀ h, donor h ∈ s) ∧
      ∀ h, donor h = (parents h).1 ∨ donor h = (parents h).2 := by
  exact Fusion.donor_cover parents s

theorem two_shared {V : Type*} [DecidableEq V] (a b c d : V) :
    (∃ s : Finset V, s.card ≤ 1 ∧ (a ∈ s ∨ b ∈ s) ∧ (c ∈ s ∨ d ∈ s)) ↔
      (a = c ∨ a = d ∨ b = c ∨ b = d) := by
  exact Fusion.two_shared a b c d

theorem prune_eq {K : Type} [Fintype K] (t : Forest) (f : Kernel t K) (p : K) :
    prune t f p = ∑ x : Config K t, weight t f p x := by
  exact Fusion.prune_eq t f p

theorem mask_weight {K : Type} (t : Forest) (f : Kernel t K) (p : K) (x : Config K t)
    (ok : Address t → K → Prop) :
    letI := Classical.propDecidable
    weight t (masked f ok) p x =
      if ∀ i, ok i (read t x i) then weight t f p x else 0 := by
  exact Fusion.mask_weight t f p x ok

theorem fusion_likelihood {D K : Type} [Fintype D] [Fintype K] (t : Forest)
    (donor : D → Address t) (f : (D → K) → Kernel t K) (rootParent : K) :
    letI := Classical.propDecidable
    (∑ x : Config K t, weight t (f (fun d => read t x (donor d))) rootParent x) =
      ∑ env : D → K, prune t
        (masked (f env) (fun i s => ∀ d, donor d = i → env d = s)) rootParent := by
  exact Fusion.fusion_likelihood t donor f rootParent

theorem covariance_entry {I E W : Type*} [Fintype E] [DecidableEq E] [Fintype W]
    (A : Matrix I E ℝ) (Z : Matrix E W ℝ) (C : Matrix W W ℝ) (v : E → ℝ)
    (h : Z * C * Z.transpose = Matrix.diagonal v) (i j : I) :
    ((A * Z) * C * (A * Z).transpose) i j = ∑ e, A i e * v e * A j e := by
  exact Fusion.covariance_entry A Z C v h i j

theorem weight_lipschitz (pq : List (ℝ × ℝ))
    (hu : ∀ b ∈ pq, (0 ≤ b.1 ∧ b.1 ≤ 1) ∧ (0 ≤ b.2 ∧ b.2 ≤ 1))
    (f : List Bool → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    |average (pq.map Prod.fst) f - average (pq.map Prod.snd) f| ≤
      (pq.map (fun b => |b.1-b.2|)).sum := by
  exact Fusion.weight_lipschitz pq hu f hf

theorem uniform_mesh_error (pq : List (ℝ × ℝ)) (radius : ℝ)
    (hu : ∀ b ∈ pq, (0 ≤ b.1 ∧ b.1 ≤ 1) ∧ (0 ≤ b.2 ∧ b.2 ≤ 1))
    (hgrid : ∀ b ∈ pq, |b.1-b.2| ≤ radius)
    (f : List Bool → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    average (pq.map Prod.fst) f ≤ average (pq.map Prod.snd) f + pq.length * radius := by
  exact Fusion.uniform_mesh_error pq radius hu hgrid f hf

end FusionChallenge
