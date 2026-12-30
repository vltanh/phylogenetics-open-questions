module

public import JointAncestry.Moments
public import JointAncestry.Reference

@[expose] public section
noncomputable section
open scoped Classical
namespace JointAncestry

theorem pair_minorization {S : Type*} [Fintype S] (V : Set S) (c : ℝ)
    (p a : Law (Routing S)) (h : covers V c p a) (x y : S)
    (hx : x ∈ V) (hy : y ∈ V) (F : Option S → Option S → ℝ)
    (hf : ∀ i j, 0 ≤ F i j) :
    c * avg p (fun u => F (u x) (u y)) ≤ avg a (fun u => F (u x) (u y)) := by
  let f := fun z : Option S × Option S => F z.1 z.2
  have lower : c * avg (massAt p x y) f ≤ avg (massAt a x y) f := by
    unfold avg
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h x hx y hy i) (hf _ _)
  simpa only [massAt,avg_push,f] using lower

private theorem transfer {S : Type*} [Fintype S] (V : Set S) (c b : ℝ)
    (hc : 0 ≤ c) (p a : Law (Routing S)) (hk : keeps V p) (h : covers V c p a)
    (R A : S → S → ℝ) (hb : bounded A) (hz : betweenOn V b R A)
    (x y : S) (hx : x ∈ V) (hy : y ∈ V) :
    c*b * avg p (fun u => extendPair R (u x) (u y)) ≤
      avg a (fun u => extendPair A (u x) (u y)) := by
  rw [mul_assoc,← avg_scale p]
  refine le_trans (mul_le_mul_of_nonneg_left (avg_mono p ?_) hc)
    (pair_minorization V c p a h x y hx hy (extendPair A) ?_)
  · intro u hu
    obtain ⟨i,hi,ei⟩ := hk u hu x hx
    obtain ⟨j,hj,ej⟩ := hk u hu y hy
    rw [ei,ej,extendPair,extendPair]
    exact (hz i hi j hj).1
  · rintro (_|i) (_|j) <;> simp [extendPair,(hb _ _).1]

private theorem complementary {S : Type*} [Fintype S] (V : Set S) (c b : ℝ)
    (hc : 0 ≤ c) (p a : Law (Routing S)) (hk : keeps V p) (h : covers V c p a)
    (R A : S → S → ℝ) (hb : bounded A) (hz : betweenOn V b R A)
    (x y : S) (hx : x ∈ V) (hy : y ∈ V) :
    avg a (fun u => extendPair A (u x) (u y)) ≤
      c*b * avg p (fun u => extendPair R (u x) (u y)) + (1-c*b) := by
  have low := pair_minorization V c p a h x y hx hy
    (fun i j => (-1) * extendPair A i j + 1)
    (by rintro (_|i) (_|j) <;> simp [extendPair]; linarith [(hb i j).2])
  have hp : avg p (fun u => (-b) * extendPair R (u x) (u y) + b) ≤
      avg p (fun u => (-1) * extendPair A (u x) (u y) + 1) := by
    apply avg_mono
    intro u hu
    obtain ⟨i,hi,ei⟩ := hk u hu x hx
    obtain ⟨j,hj,ej⟩ := hk u hu y hy
    rw [ei,ej,extendPair,extendPair]
    linarith [(hz i hi j hj).2]
  have he := le_trans (mul_le_mul_of_nonneg_left hp hc) low
  simp only [avg_affine] at he
  linarith

theorem perturbation {S : Type*} [Fintype S] (V : Set S) (c q : ℝ)
    (hc : 0 ≤ c) (hc' : c ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (M : S → S → ℝ) (hm : bounded M) (r a : List (Law (Routing S)))
    (h : faithful V c r a) :
    betweenOn V (c^r.length) (moments q M r) (moments q M a) := by
  unfold faithful at h
  induction h with
  | nil => simp [betweenOn]
  | @cons p a t u head _ ih =>
    intro x hx y hy
    have hb := moments_bounded q hq hq' M hm u
    have l := transfer V c _ hc p a head.1 head.2 _ _ hb ih x y hx hy
    have z := complementary V c _ hc p a head.1 head.2 _ _ hb ih x y hx hy
    have hw : 0 ≤ attenuation q x y ∧ attenuation q x y ≤ 1 := by
      unfold attenuation
      split <;> simp_all
    simp only [List.length_cons,pow_succ',moments,update]
    have hv := sub_nonneg.mpr (show c^(t.length+1) ≤ 1 from pow_le_one₀ hc hc')
    rw [pow_succ'] at hv
    constructor
    · linarith only [mul_le_mul_of_nonneg_left l hw.1]
    · linarith only [mul_le_mul_of_nonneg_left z hw.1,mul_le_of_le_one_left hv hw.2]

theorem pair_advantage {S : Type*} [Fintype S] (V : Set S) (c q ρ : ℝ)
    (hc : 0 ≤ c) (hc' : c ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1) (hp : 0 ≤ ρ) (hp' : ρ ≤ 1)
    (p : Law (Genome S)) (hm : bounded (pair p)) (hf : founder V (pair p))
    (m : Law (S → Bool)) (hs : mutation m q)
    (r a : List (Law (Routing S))) (h : faithful V c r a)
    (x y z : S) (hx : x ∈ V) (hy : y ∈ V) (hz : z ∈ V)
    (d e : ℕ) (hd : d < r.length) (he : d < e)
    (near : schedule ρ r x y d) (far : schedule ρ r x z e) :
    gap q ρ c r.length d ≤ pair (census p m a) x y - pair (census p m a) x z := by
  have hk : ∀ b ∈ r, keeps V b := by
    clear hd near far
    unfold faithful at h
    induction h with
    | nil => simp
    | cons h _ ih =>
      intro b hb
      rcases List.mem_cons.mp hb with h'|h'
      · subst b; exact h.1
      · exact ih b h'
  have h₁ := perturbation V c q hc hc' hq hq' _ hm r a h
  have h₂ := (h₁ x hx y hy).1
  have h₃ := (h₁ x hx z hz).2
  rw [waiting_moment V _ hf q ρ r hk x y hx hy d near] at h₂
  rw [waiting_moment V _ hf q ρ r hk x z hx hz e far] at h₃
  rw [pair_recursion p m q hs]
  unfold gap
  linarith only [h₂,h₃,mul_le_mul_of_nonneg_left (reference_gap q ρ hq hq' hp hp' _ d e hd he)
    (pow_nonneg hc r.length)]


end JointAncestry
end
