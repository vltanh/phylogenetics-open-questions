module

public import LinkedNetwork.Core

set_option autoImplicit false

@[expose] public section

namespace LinkedNetwork
noncomputable section
open Finset
open scoped Classical

def marginal (β : ℝ) := 1 / (1+β)

def pairBalance (β r a b c : ℝ) :=
  (1+2*β+2*r)*a = 1+2*r*b ∧
  (3+2*β+r)*b = 2*marginal β + a + r*c ∧
  (6+2*β)*c = 2*marginal β + 4*b

def scalePair (β r : ℝ) := (3+2*β)*(3+β) + r*(1+β)

def denominator (β r : ℝ) := 1+2*β+2*r*(1-(3+β)/scalePair β r)

def joint (β r : ℝ) := (marginal β)^2 * (1 + β^2 / denominator β r)

def constantPair (β r : ℝ) := (1+6*marginal β+9*joint β r)/256

end
end LinkedNetwork
