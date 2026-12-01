module
public import IsingPair.Star
public section
namespace IsingPairChallenge
open IsingPair

/-- Result 1. -/
theorem triple_marginal (p : Bool → Bool → Bool → ℝ)
    (flip : ∀ x y z, p (!x) (!y) (!z) = p x y z)
    (norm : moment p (fun _ _ _ => 1) = 1) (x y z : Bool) :
    p x y z = atom (moment p (fun x y _ => spin x *spin y))
      (moment p (fun x _ z => spin x*spin z)) (moment p (fun _ y z => spin y*spin z)) x y z := by
  exact IsingPair.triple_marginal p flip norm x y z

/-- Result 1. -/
theorem triple_information (b c t : ℝ) :
    binaryInformation (fun x (o : Bool × Bool) => atom b c t x o.1 o.2) = information b c t := by
  exact IsingPair.triple_information b c t

/-- Result 1. -/
theorem information_score (r : Correlations) : information r.b r.c r.t = score phi r.b r.c r.t := by
  exact IsingPair.information_score r

/-- Result 2. -/
theorem posterior_contraction (r : Correlations) (f : ℝ → ℝ) (hf : ConvexOn ℝ (Set.Icc 0 1) f) :
    score f r.b r.c r.t ≤ score f r.b r.c (r.b*r.c) := by
  exact IsingPair.posterior_contraction r f hf

/-- Result 3. -/
theorem marginal_bound (p : Bool → Bool → Bool → ℝ)
    (flip : ∀ x y z, p (!x) (!y) (!z) = p x y z)
    (norm : moment p (fun _ _ _ => 1) = 1) (r : Correlations)
    (xy : moment p (fun x y _ => spin x*spin y) = r.b)
    (xz : moment p (fun x _ z => spin x*spin z) = r.c)
    (yz : moment p (fun _ y z => spin y*spin z) = r.t) :
    binaryInformation (fun x (o : Bool × Bool) => p x o.1 o.2) ≤ phi r.b+phi r.c-phi (r.b*r.c) := by
  exact IsingPair.marginal_bound p flip norm r xy xz yz

/-- Result 3. -/
theorem sharp_attained (r : Correlations) (h : r.t=r.b*r.c) :
    information r.b r.c r.t = phi r.b + phi r.c - phi (r.b*r.c) := by
  exact IsingPair.sharp_attained r h

/-- Result 3. -/
theorem phi_pos {x : ℝ} (hx : 0<x) (hx' : x≤1) : 0 < phi x := by
  exact IsingPair.phi_pos hx hx'

/-- Result 3. -/
theorem pair_subadditivity (r : Correlations) :
    information r.b r.c r.t ≤ phi r.b + phi r.c := by
  exact IsingPair.pair_subadditivity r

/-- Result 3. -/
theorem screened_bound {T : Type*} [Fintype T] (r : Correlations)
    (K : (Bool × Bool) → T → ℝ) (hk : ∀ o u, K o u ≠ 0)
    (norm : ∀ o, ∑ u, K o u = 1) :
    binaryInformation (fun x (z : (Bool × Bool) × T) =>
      atom r.b r.c r.t x z.1.1 z.1.2 * K z.1 z.2) ≤ phi r.b+phi r.c-phi (r.b*r.c) := by
  exact IsingPair.screened_bound r K hk norm

/-- Result 4. -/
theorem star_factor {b c t : ℝ} (hb : 0<b) (hc : 0<c) (ht : 0<t)
    (hbc : b*c≤t) (hbt : b*t≤c) (hct : c*t≤b) :
    ∃ a d e : ℝ, a ∈ Set.Icc 0 1 ∧ d ∈ Set.Icc 0 1 ∧ e ∈ Set.Icc 0 1 ∧
      ∀ x y z : Bool, atom b c t x y z =
        (∑ s : Bool, (1+a*spin s*spin x)*(1+d*spin s*spin y)*(1+e*spin s*spin z))/16 := by
  exact IsingPair.star_factor hb hc ht hbc hbt hct

/-- Result 4. -/
theorem glue_factors {I : Type*} [Fintype I] [DecidableEq I] (F : I → ℝ) (G : I → Bool → ℝ)
    (local_eq : ∀ i, F i = ∑ s, G i s) :
    (∏ i, F i) = ∑ hidden : I → Bool, ∏ i, G i (hidden i) := by
  exact IsingPair.glue_factors F G local_eq

end IsingPairChallenge
