module

public import QuintetIdeals.Defs

@[expose] public noncomputable section

namespace QuintetIdeals


open MvPolynomial

variable {K : Type*} [CommRing K]

/-- A cleared expression agrees with the original polynomial modulo H. -/
def Cleared (i σ : Observed →+* K) (D H p : Observed) : Prop :=
  ∃ (n : ℕ) (w : Observed), i w = i D ^ n * σ p ∧ H ∣ D^n * p - w

private lemma cleared_mul {i σ : Observed →+* K} {D H p q : Observed}
    (hp : Cleared i σ D H p) (hq : Cleared i σ D H q) :
    Cleared i σ D H (p*q) := by
  obtain ⟨n, v, hv, hv'⟩ := hp
  obtain ⟨m, w, hw, hw'⟩ := hq
  refine ⟨n+m,v*w,?_,?_⟩
  · rw [map_mul, hv, hw, map_mul, pow_add]
    ring
  rw [show D^(n+m)*(p*q)-v*w = (D^n*p-v)*(D^m*q) + v*(D^m*q-w) by rw [pow_add]; ring]
  exact dvd_add (dvd_mul_of_dvd_left hv' _) (dvd_mul_of_dvd_right hw' _)

/-- Simultaneously clear a common denominator and keep the congruence modulo H. -/
lemma clear_all (i σ : Observed →+* K) (D H : Observed)
    (hc : ∀ z, σ (C z) = i (C z))
    (hx : ∀ j, Cleared i σ D H (X j)) (p : Observed) : Cleared i σ D H p := by
  induction p using MvPolynomial.induction_on with
  | C z => exact ⟨0, C z, by simp [hc], by simp⟩
  | add p q hp hq =>
    obtain ⟨n, v, hv, hv'⟩ := hp
    obtain ⟨m, w, hw, hw'⟩ := hq
    refine ⟨n+m,D^m*v + D^n*w,?_,?_⟩
    · rw [map_add, map_mul, map_mul, map_pow, map_pow, hv, hw, map_add, pow_add]
      ring
    rw [show D^(n+m)*(p+q)-(D^m*v+D^n*w) =
      D^m*(D^n*p-v) + D^n*(D^m*q-w) by rw [pow_add]; ring]
    exact dvd_add (dvd_mul_of_dvd_right hv' _) (dvd_mul_of_dvd_right hw' _)
  | mul_X _ j hp => exact cleared_mul hp (hx j)

lemma cancel_prime {r H p : Observed} (hr : Prime r) (hn : ¬ r ∣ H)
    (n : ℕ) (h : H ∣ r^n * p) : H ∣ p := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ', mul_assoc] at h
    obtain ⟨q, hq⟩ := h
    have hdiv : r ∣ H*q := by rw [← hq]; exact dvd_mul_right _ _
    obtain ⟨u, rfl⟩ := (hr.dvd_or_dvd hdiv).resolve_left hn
    rw [mul_left_comm H r u] at hq
    exact ih ⟨u, mul_left_cancel₀ hr.ne_zero hq⟩

lemma cleared_eq {i σ : Observed →+* K} {D H p : Observed} (h : σ p = i p) :
    Cleared i σ D H p := ⟨0,p,by simp [h],by simp⟩

lemma clear_dvd (i σ : Observed →+* K) (hi : Function.Injective i) (H : Observed)
    (j : Fin 6) (hc : ∀ z, σ (C z) = i (C z))
    (hx : ∀ n, Cleared i σ (X j) H (X n)) (hn : ¬ X j ∣ H)
    (p : Observed) (hp : σ p = 0) : H ∣ p := by
  obtain ⟨n,w,hw,hh⟩ := clear_all i σ (X j) H hc hx p
  have hz : w = 0 := hi (by rw [hw,hp,mul_zero,map_zero])
  rw [hz, sub_zero] at hh
  exact cancel_prime prime_X hn n hh

/-- Transport an affine vanishing ideal through an observation symmetry. -/
theorem kernel_under_reflection {R S : Type*} [CommRing R] [CommRing S]
    (map : R →+* S) (reflect : R ≃+* R) :
    RingHom.ker (map.comp reflect.toRingHom) = Ideal.comap reflect.toRingHom (RingHom.ker map) := by
  rfl

end QuintetIdeals
