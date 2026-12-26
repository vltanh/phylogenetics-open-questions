module

public import QuintetIdeals.Factor

@[expose] public noncomputable section

namespace QuintetIdeals


open MvPolynomial

abbrev RationalFunctions := FractionRing Observed

def emb : Observed →+* RationalFunctions := algebraMap Observed RationalFunctions

lemma emb_inj : Function.Injective emb := IsFractionRing.injective _ _

lemma emb_nonzero {p : Observed} (hp : p ≠ 0) : emb p ≠ 0 :=
  fun h => hp (emb_inj (h.trans (map_zero emb).symm))

/-- Pullback followed by a rational inverse with denominators supported at b=1. -/
structure Chart (pull : Observed →+* Observed) where
  back : Observed →+* RationalFunctions
  coeff : ∀ z, back (C z) = emb (C z)
  clear : ∀ j, Cleared emb back s 1 (X j)
  inverse : back.comp pull = emb
  fixed : pull s = s

lemma transfer (pull : Observed →+* Observed) (ch : Chart pull)
    (F H : Observed) (hn : ¬ s ∣ F) (e : ℕ) (he : pull (s*F) = s^e * H)
    (p : Observed) (hp : H ∣ pull p) : F ∣ p := by
  obtain ⟨q,hq⟩ := hp
  obtain ⟨n,w,hw,_⟩ := clear_all emb ch.back s 1 ch.coeff ch.clear q
  have hb (z : Observed) : ch.back (pull z) = emb z :=
    DFunLike.congr_fun ch.inverse z
  have hs : ch.back s = emb s := by simpa only [ch.fixed] using hb s
  have h1 : emb p = ch.back H * ch.back q := by rw [← hb, hq, map_mul]
  have h2 : emb s * emb F = emb s ^ e * ch.back H := by
    calc
      _ = ch.back (pull (s*F)) := by rw [hb, map_mul]
      _ = _ := by rw [he, map_mul, map_pow, hs]
  apply cancel_prime prime_s hn (e+n)
  refine ⟨s*w, emb_inj ?_⟩
  simp only [map_mul, map_pow, pow_add, hw, h1]
  linear_combination -(emb s ^ n * ch.back q) * h2

/-- Equality with a principal kernel entails irreducibility in the integral domain. -/
lemma full_of_chart (model : Observed →+* Parameters) (num H : Observed)
    (pull : Observed →+* Observed) (ch : Chart pull)
    (e : ℕ) (hn : ∃ F, s*F = num ∧ ¬ s ∣ F) (he : pull num = s^e * H)
    (hs : model s ≠ 0) (hz : model num = 0)
    (hk : ∀ p, model p = 0 → H ∣ pull p) :
    isFullReducedIdeal model num := by
  obtain ⟨F,hF,hnF⟩ := hn
  have hm : model F = 0 := by
    rw [← hF, map_mul] at hz
    exact (mul_eq_zero.mp hz).resolve_left hs
  have ht : RingHom.ker model = Ideal.span {F} := by
    ext p
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    constructor
    · intro hp
      exact transfer pull ch F H hnF e (by rw [hF]; exact he) p (hk p hp)
    rintro ⟨u,rfl⟩
    rw [map_mul, hm, zero_mul]
  have hp : Prime F := by
    apply (Ideal.span_singleton_prime (show F ≠ 0 from fun h => hnF (h ▸ dvd_zero s))).mp
    rw [← ht]
    exact RingHom.ker_isPrime model
  exact ⟨F,hF,hnF,hp.irreducible,ht⟩

end QuintetIdeals
