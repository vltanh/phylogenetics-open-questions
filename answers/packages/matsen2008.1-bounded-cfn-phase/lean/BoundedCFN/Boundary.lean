import BoundedCFN.Witness

namespace BoundedCFN
open scoped BigOperators

theorem common_saturated {a b lo c : ℝ} {q : Moments}
    (hband : Band a b lo c) (heq : c*(a+b)^2 = 4*a*b)
    (h : common a b lo c q) (T : Fin 3) :
    2*a*b*(scoreTotal q-score q T) = c*(a+b)^2*score q T := by
  have h0 := model_triple_bound hband (h 0)
  have h1 := model_triple_bound hband (h 1)
  have h2 := model_triple_bound hband (h 2)
  rw [heq] at h0 h1 h2 ⊢
  fin_cases T <;> dsimp [scoreTotal] at * <;> nlinarith

theorem positive_component_saturated {a b lo c : ℝ} {T : Fin 3} {q : Moments}
    (hband : Band a b lo c) {n : ℕ} (v : Fin n → ℝ) (p : Fin n → Edges)
    (hv : ∀ i, 0 ≤ v i) (hp : ∀ i, Admissible a b lo c (p i))
    (hq : ∀ j, q j = ∑ i, v i * fourier T (p i) j)
    (heq : 2*a*b*(scoreTotal q-score q T) = c*(a+b)^2*score q T)
    (i : Fin n) (hi : 0 < v i) :
    2*a*b*(scoreTotal (fourier T (p i))-score (fourier T (p i)) T) =
      c*(a+b)^2*score (fourier T (p i)) T := by
  let g : Fin n → ℝ := fun k => v k *
    (c*(a+b)^2*score (fourier T (p k)) T -
      2*a*b*(scoreTotal (fourier T (p k))-score (fourier T (p k)) T))
  have hg : ∀ k, 0 ≤ g k := fun k => mul_nonneg (hv k)
    (sub_nonneg.mpr (component_triple_bound hband (hp k) T))
  have hsum : (∑ k, g k) = 0 := by
    have hlinear : (∑ k, g k) = c*(a+b)^2*score q T-
        2*a*b*(scoreTotal q-score q T) := by
      rw [aggregate_score v p T T q hq, aggregate_total v p T q hq]
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _
      unfold g
      ring
    rw [hlinear]
    linarith
  have hle : g i ≤ ∑ k, g k := Finset.single_le_sum (fun k _ => hg k)
    (Finset.mem_univ i)
  have hzero : g i = 0 := by rw [hsum] at hle; linarith [hg i]
  have hz := (mul_eq_zero.mp hzero).resolve_left (ne_of_gt hi)
  linarith

theorem boundary_support {a b lo c : ℝ} {T : Fin 3} {q : Moments}
    (hband : Band a b lo c) (heq : c*(a+b)^2 = 4*a*b)
    (hcommon : common a b lo c q) {n : ℕ} (v : Fin n → ℝ) (p : Fin n → Edges)
    (hv : ∀ i, 0 ≤ v i) (hp : ∀ i, Admissible a b lo c (p i))
    (hq : ∀ j, q j = ∑ i, v i * fourier T (p i) j)
    (i : Fin n) (hi : 0 < v i) :
    (p i).t = c ∧ (((p i).x=a ∧ (p i).y=b) ∨ ((p i).x=b ∧ (p i).y=a)) ∧
      (((p i).z=a ∧ (p i).w=b) ∨ ((p i).z=b ∧ (p i).w=a)) := by
  exact component_equality hband (hp i) T
    (positive_component_saturated hband v p hv hp hq
      (common_saturated hband heq hcommon T) i hi)

theorem supported_constant {n : ℕ} (v f : Fin n → ℝ) (k : ℝ)
    (hv : ∀ i, 0 ≤ v i) (hs : (∑ i, v i) = 1)
    (hf : ∀ i, 0 < v i → f i = k) : (∑ i, v i*f i) = k := by
  calc
    (∑ i, v i*f i) = ∑ i, v i*k := by
      apply Finset.sum_congr rfl
      intro i hi
      by_cases hz : v i = 0
      · simp [hz]
      · rw [hf i (lt_of_le_of_ne (hv i) (Ne.symm hz))]
    _ = k := by rw [← Finset.sum_mul, hs]; ring

theorem balanced_coordinates {a b c : ℝ} {p : Edges} (T : Fin 3)
    (hp : p.t=c ∧ ((p.x=a ∧ p.y=b) ∨ (p.x=b ∧ p.y=a)) ∧
      ((p.z=a ∧ p.w=b) ∨ (p.z=b ∧ p.w=a))) :
    fourier T p (ownFirst T) = a*b ∧ fourier T p (ownSecond T) = a*b ∧
      fourier T p 7 = (a*b)^2 := by
  rcases p with ⟨x,y,z,w,t⟩
  dsimp only at hp
  rcases hp with ⟨rfl,(⟨rfl,rfl⟩ | ⟨rfl,rfl⟩),(⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)⟩ <;>
    fin_cases T <;> refine ⟨?_, ?_, ?_⟩ <;> simp [fourier, relabel, base, ownFirst, ownSecond] <;> ring

theorem boundary_coordinates {a b lo c : ℝ} {q : Moments}
    (hband : Band a b lo c) (heq : c*(a+b)^2 = 4*a*b)
    (hcommon : common a b lo c q) (T : Fin 3) :
    q 0 = 1 ∧ q (ownFirst T) = a*b ∧ q (ownSecond T) = a*b ∧ q 7 = (a*b)^2 := by
  rcases hcommon T with ⟨n,v,p,hv,hs,hp,hq⟩
  have hc : ∀ i, 0 < v i →
      fourier T (p i) (ownFirst T) = a*b ∧
      fourier T (p i) (ownSecond T) = a*b ∧ fourier T (p i) 7 = (a*b)^2 := by
    intro i hi
    exact balanced_coordinates T (boundary_support hband heq hcommon v p hv hp hq i hi)
  constructor
  · rw [hq 0]
    have hn : ∀ i, fourier T (p i) 0 = 1 := by
      intro i
      fin_cases T <;> simp [fourier, relabel, base]
    simpa [hn] using hs
  constructor
  · rw [hq (ownFirst T)]
    exact supported_constant v _ (a*b) hv hs (fun i hi => (hc i hi).1)
  constructor
  · rw [hq (ownSecond T)]
    exact supported_constant v _ (a*b) hv hs (fun i hi => (hc i hi).2.1)
  · rw [hq 7]
    exact supported_constant v _ ((a*b)^2) hv hs (fun i hi => (hc i hi).2.2)

theorem common_boundary_singleton {a b lo c : ℝ} (hband : Band a b lo c)
    (heq : c*(a+b)^2 = 4*a*b) (q : Moments) :
    common a b lo c q ↔ q = boundaryPoint a b := by
  constructor
  · intro hq
    have h0 := boundary_coordinates hband heq hq 0
    have h1 := boundary_coordinates hband heq hq 1
    have h2 := boundary_coordinates hband heq hq 2
    norm_num [ownFirst, ownSecond] at h0 h1 h2
    funext j
    fin_cases j <;> simp [boundaryPoint] <;> tauto
  · rintro rfl
    exact boundary_witness hband heq

/-- Unique weights on the four forced balanced configurations, in order 5,6,9,10. -/
theorem balanced_weights_unique {a b c u v w z : ℝ} (ha : 0 < a) (hab : a < b)
    (heq : c*(a+b)^2 = 4*a*b) (hs : u+v+w+z = 1)
    (h13 : c*(u*a^2+(v+w)*a*b+z*b^2) = a*b)
    (h14 : c*(v*a^2+(u+z)*a*b+w*b^2) = a*b)
    (h23 : c*(w*a^2+(u+z)*a*b+v*b^2) = a*b)
    (h24 : c*(z*a^2+(v+w)*a*b+u*b^2) = a*b) :
    u=1/4 ∧ v=1/4 ∧ w=1/4 ∧ z=1/4 := by
  have hb : 0 < b := lt_trans ha hab
  have hk : (a+b)^2 ≠ 0 := by positivity
  have hc : c ≠ 0 := by intro hh; rw [hh] at heq; nlinarith [mul_pos ha hb]
  have hd : a^2-b^2 ≠ 0 := by
    have hd0 : 0 < (b-a)*(b+a) := by positivity
    nlinarith
  have huz : u=z := by
    have hmul : c*(a^2-b^2)*(u-z) = 0 := by nlinarith [h13,h24]
    have hdiff := (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hc hd)
    linarith
  have hvw : v=w := by
    have hmul : c*(a^2-b^2)*(v-w) = 0 := by nlinarith [h14,h23]
    have hdiff := (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hc hd)
    linarith
  have hd2 : (b-a)^2 ≠ 0 := pow_ne_zero _ (ne_of_gt (sub_pos.mpr hab))
  have huv : u=v := by
    have hmul : c*(b-a)^2*(u-v) = 0 := by rw [← huz, ← hvw] at h13 h14; nlinarith
    have hdiff := (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hc hd2)
    linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

end BoundedCFN
