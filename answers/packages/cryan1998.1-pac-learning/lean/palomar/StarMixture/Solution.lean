module
public import StarMixture.Best
public section

namespace StarMixtureChallenge
open StarMixture Finset

theorem phi_nonneg (t : ℝ) (h : 0 < t) : 0 ≤ phi t :=
  StarMixture.phi_nonneg t h

theorem scalar (p q : ℝ) (a : 0 ≤ p) (b : 0 ≤ q) (h : 0 < p → 0 < q) :
    3*(p-q)^2 ≤ 2*(p+2*q)*(p*Real.log (p/q) - p + q) :=
  StarMixture.scalar p q a b h

theorem dual (p q t : ℝ) (a : 0 ≤ p) (b : 0 ≤ q) (h : 0 < p → 0 < q) :
    (6*t) * |p-q| ≤ 6 * (p*Real.log (p/q) - p + q) + t^2*(p+2*q) :=
  StarMixture.dual p q t a b h

theorem pinsker {A : Type} [Fintype A] (p q : A → ℝ) (a : probability p)
    (b : probability q) (h : supported p q) : full p q ^ 2 ≤ 2 * relative p q :=
  StarMixture.pinsker p q a b h

theorem transfer {A : Type} [Fintype A] (p q : A → ℝ) (a : probability p)
    (b : probability q) (h : supported p q) (ε : ℝ) (e : 0 ≤ ε)
    (v : relative p q ≤ ε^2/2) : full p q ≤ ε :=
  StarMixture.transfer p q a b h ε e v

theorem law_prob {I H A : Type} [Fintype I] [Fintype H] [Fintype A] [DecidableEq I]
    (p : Mixture I H A) : probability (law p) :=
  StarMixture.law_prob p

theorem row_on {H A : Type} [Fintype A] [DecidableEq H]
    (e : A ↪ H) (r : A → ℝ) (a : A) :
    extendRow e r (e a) = r a :=
  StarMixture.row_on e r a

theorem row_prob {H A : Type} [Fintype H] [Fintype A] [DecidableEq H]
    (e : A ↪ H) (r : A → ℝ) (h : probability r) :
    probability (extendRow e r) :=
  StarMixture.row_prob e r h

theorem star_on {I H A : Type} [Fintype I] [Fintype H] [Fintype A] [DecidableEq H]
    (e : A ↪ H) (p : Mixture I H A) (s : I → A) :
    emit e p (e ∘ s) = law p s :=
  StarMixture.star_on e p s

theorem star_off {I H A : Type} [Fintype I] [Fintype H] [Fintype A] [DecidableEq H]
    (e : A ↪ H) (p : Mixture I H A) (t : I → H)
    (h : t ∉ Set.range (fun s : I → A => e ∘ s)) : emit e p t = 0 :=
  StarMixture.star_off e p t h

theorem star_prob {I H A : Type} [Fintype I] [Fintype H] [Fintype A] [DecidableEq I] [DecidableEq H]
    (e : A ↪ H) (p : Mixture I H A) : probability (emit e p) :=
  StarMixture.star_prob e p

theorem star_error {I H A : Type} [Fintype I] [Fintype H] [Fintype A] [DecidableEq I] [DecidableEq H]
    (e : A ↪ H) (p q : Mixture I H A) :
    full (emit e p) (emit e q) = full (law p) (law q) :=
  StarMixture.star_error e p q

theorem star_transfer {I H A : Type} [Fintype I] [Fintype H] [Fintype A] [DecidableEq I] [DecidableEq H]
    (e : A ↪ H) (p q : Mixture I H A) (ε : ℝ) (h : 0 ≤ ε)
    (s : supported (law p) (law q)) (k : relative (law p) (law q) ≤ ε^2/2) :
    probability (emit e q) ∧ full (emit e p) (emit e q) ≤ ε :=
  StarMixture.star_transfer e p q ε h s k

theorem best (c : ℝ) (l : 0 ≤ c) (u : c < 2) :
    ∃ p q : Bool → ℝ, probability p ∧ probability q ∧ supported p q ∧
      c * relative p q < full p q ^ 2 :=
  StarMixture.best c l u

end StarMixtureChallenge
