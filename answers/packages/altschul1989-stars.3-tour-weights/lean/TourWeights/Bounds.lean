module
public import TourWeights.Defs
public noncomputable section
namespace TourWeights
open scoped BigOperators

theorem count_edges {P E : Type*} [Fintype P] [Fintype E] [DecidableEq E]
    (path : P → Finset E) (x : P → ℝ) (y : E → ℝ) :
    (∑ p, x p*distance path y p) = ∑ e, y e*load path x e := by
  classical
  calc
    (∑ p, x p*distance path y p) =
      ∑ p, ∑ e, if e ∈ path p then x p*y e else 0 := by
        apply Finset.sum_congr rfl
        intro p _;rw [distance,Finset.mul_sum,← Finset.sum_filter];simp
    _ = ∑ e, y e*load path x e := by
      rw [Finset.sum_comm];apply Finset.sum_congr rfl
      intro e _;unfold load;rw [Finset.mul_sum];apply Finset.sum_congr rfl
      intro p _;split <;> simp_all [mul_comm]

theorem feasible_lower {P E : Type*} [Fintype P] [Fintype E] [DecidableEq P] [DecidableEq E]
    (path : P → Finset E) (c x : P → ℝ) (y : E → ℝ) (q : P) (U : ℝ)
    (hy : ∀ e,0≤y e) (hU : ∑ e,y e≤U) (hc : ∀ p,c p≤distance path y p)
    (hx : ∀ p,0≤x p) (hq : 0<x q) (cap : ∀ e,load path x e≤1) :
    distance path y q ≤ objective U c x q := by
  classical
  have small : (∑ p ∈ Finset.univ.erase q, c p*x p) ≤
      ∑ p ∈ Finset.univ.erase q, x p*distance path y p :=
    Finset.sum_le_sum fun p _ => by simpa [mul_comm] using mul_le_mul_of_nonneg_left (hc p) (hx p)
  have bound : (∑ p, x p*distance path y p) ≤ ∑ e,y e := by
    rw [count_edges];exact Finset.sum_le_sum fun e _ => by simpa using mul_le_mul_of_nonneg_left (cap e) (hy e)
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ q)] at bound
  unfold objective
  apply (le_div_iff₀ hq).2
  linarith [mul_comm (x q) (distance path y q)]

theorem tour_gap {P : Type*} (c d : P → ℝ) (D : Finset P) (q : P) (U Y : ℝ)
    (twice : d q + (∑ p ∈ D,d p) = 2*Y) :
    offTour U D c - d q = 2*(U-Y) + ∑ p ∈ D,(d p-c p) := by
  unfold offTour;rw [Finset.sum_sub_distrib];linarith

theorem tour_exact {P : Type*} (c d : P → ℝ) (D : Finset P) (q : P) (U : ℝ)
    (twice : d q + (∑ p ∈ D,d p) = 2*U) (tight : ∀ p ∈ D,c p=d p) :
    offTour U D c = d q := by
  have eq := tour_gap c d D q U U twice
  have zero : (∑ p ∈ D,(d p-c p))=0 := Finset.sum_eq_zero fun p hp => by rw [tight p hp];ring
  rw [zero] at eq; linarith

theorem tour_accuracy {P : Type*} (c d : P → ℝ) (D : Finset P) (q : P) (U Y η δ : ℝ)
    (twice : d q + (∑ p ∈ D,d p)=2*Y) (budget : U-Y≤η) (slack : ∀ p ∈ D,d p-c p≤δ) :
    offTour U D c - d q ≤ 2*η+D.card*δ := by
  rw [tour_gap c d D q U Y twice]
  have h := Finset.sum_le_sum slack
  simpa using add_le_add (by linarith : 2*(U-Y)≤2*η) h

/-- Maximal left and right orders with specified endpoints concatenate optimally at fixed join endpoints. -/
theorem endpoint_join (left right : Set ℝ) (a b bridge : ℝ) (ha : IsGreatest left a) (hb : IsGreatest right b) :
    IsGreatest {s : ℝ | ∃ u ∈ left, ∃ v ∈ right,s=u+bridge+v} (a+bridge+b) := by
  constructor
  · exact ⟨a,ha.1,b,hb.1,rfl⟩
  · rintro w ⟨u,hu,v,hv,rfl⟩;linarith [ha.2 hu,hb.2 hv]

theorem vertex_ratio {I : Type*} [Fintype I] (α denominator numerator : I → ℝ) (best : ℝ)
    (ha : ∀ i,0≤α i) (hd : ∀ i,0≤denominator i)
    (hzero : ∀ i,denominator i=0 → 0≤numerator i)
    (hratio : ∀ i,0<denominator i → best≤numerator i/denominator i)
    (pos : 0 < ∑ i,α i*denominator i) :
    best ≤ (∑ i,α i*numerator i)/(∑ i,α i*denominator i) := by
  apply (le_div_iff₀ pos).2
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have h : best*denominator i≤numerator i := by
    rcases (hd i).eq_or_lt with h|h
    · simpa [h.symm] using hzero i h.symm
    · exact (le_div_iff₀ h).1 (hratio i h)
  calc
    _ = α i*(best*denominator i) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (ha i)

theorem copy_capacity {V : Type*} [Fintype V] (flow : V → V → ℝ) (cap : V → ℝ) (i : V)
    (row : ∑ j,flow i j≤cap i) (col : ∑ j,flow j i≤cap i) :
    (∑ j,rounded flow i j)≤cap i/2 := by
  unfold rounded;rw [←Finset.sum_div,Finset.sum_add_distrib];linarith

theorem copy_reward {V : Type*} [Fintype V] (flow c : V → V → ℝ) (sym : ∀ i j,c i j=c j i) :
    (∑ i,∑ j,c i j*rounded flow i j)/2 = (∑ i,∑ j,c i j*flow i j)/4 := by
  have flip : (∑ i,∑ j,c i j*flow j i) = ∑ i,∑ j,c i j*flow i j := by
    rw [Finset.sum_comm];apply Finset.sum_congr rfl
    intro i _;apply Finset.sum_congr rfl;intro j _;rw [sym j i]
  have scale : (∑ i,∑ j,c i j*rounded flow i j) =
      ((∑ i,∑ j,c i j*flow i j)+(∑ i,∑ j,c i j*flow j i))/4 := by
    simp_rw [rounded, ← mul_div_assoc, mul_add, ← Finset.sum_div, Finset.sum_add_distrib]
  rw [scale,flip];ring

theorem better_assignment (U Wone Whalf : ℝ) :
    min ((U-Wone/4)/1) ((U-Whalf/4)/(1/2)) =
      min (U-Wone/4) (2*U-Whalf/2) := by
  congr 1 <;> ring
end TourWeights
