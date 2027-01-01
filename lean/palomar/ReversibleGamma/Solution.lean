module

public import ReversibleGamma.Main

@[expose] public noncomputable section

open ReversibleGamma

namespace ReversibleGammaChallenge

open Real (exp)
open MeasureTheory ProbabilityTheory Set

theorem gamma_survival (p α t : ℝ) (ha : 0 < α) (ht : 0 ≤ t) :
    p + (1-p) * (∫ x : ℝ in Ioi 0, gammaPDFReal α 1 x * exp (-(t*x))) = survival p α t := by
  exact @ReversibleGamma.gamma_survival p α t ha ht

theorem forestLength_is_cut_sum (g : Geometry) (j : Part) :
    forestLength g j = ∑ i : Fin 5, if required j i then ![g.a,g.b,g.c,g.d,g.e] i else 0 := by
  exact @ReversibleGamma.forestLength_is_cut_sum g j

theorem cumulative_is_connectivity (w : Part → ℝ) (j : Part) :
    cumulative w j = ∑ k : Part, if refines j k then w k else 0 := by
  exact @ReversibleGamma.cumulative_is_connectivity w j

theorem partitions_complete : ∀ v : Leaf → Leaf, (∀ l, v l ≤ l ∧ v (v l) = v l) →
    ∃ j, rep j = v := by
  exact @ReversibleGamma.partitions_complete

theorem siteLaw_injective {S : Type*} [DecidableEq S] [Fintype S] (colors : Fin 3 ↪ S) (π ρ : S → ℝ) (hp : ∀ z, 0 < π z)
    (hπ : ∑ z, π z = 1) (hρ : ∑ z, ρ z = 1) (r k : Rates) (g h : Geometry) (s t : Split)
    (hs : Canonical g s) (ht : Canonical h t) (eq : siteLaw π r g s = siteLaw ρ k h t) :
    π = ρ ∧ s = t ∧ r = k ∧ g = h := by
  exact @ReversibleGamma.siteLaw_injective S _ _ colors π ρ hp hπ hρ r k g h s t hs ht eq

theorem readings_injective (r s : Rates) (g k : Geometry) (h : readings r g = readings s k) :
    r = s ∧ g = k := by
  exact @ReversibleGamma.readings_injective r s g k h

theorem spectral_rates (r s : Rates) {x y X Y u v U V : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hX : x < X) (hY : y ≤ Y)
    (hu : 0 < u) (hv : 0 < v) (hU : u < U) (hV : v ≤ V)
    (h : spectralTriple r x y = spectralTriple s u v)
    (H : spectralTriple r X Y = spectralTriple s U V) :
    r.p = s.p ∧ r.shape = s.shape := by
  exact @ReversibleGamma.spectral_rates r s x y X Y u v U V hx hy hX hY hu hv hU hV h H

theorem fourth_moment {Ω I : Type*} [Fintype Ω] [Fintype I]
    (π : Ω → ℝ) (U : I → Ω → ℝ) (v : I → ℝ)
    (hu : Modes π U) (hv : ∀ i, 0 ≤ v i)
    (r : Rates) (g : Geometry) (i j k l : I) :
    average r (prune π U v g (U i) (U j) (U k) (U l)) =
      ∑ m, weight π (U i * U j) (U m) * weight π (U k * U l) (U m) *
        survival r.p r.shape (g.a*v i + g.b*v j + g.c*v k + g.d*v l + g.e*v m) := by
  exact @ReversibleGamma.fourth_moment Ω I _ _ π U v hu hv r g i j k l

theorem mode_overlap {Ω I J : Type*} [Fintype Ω] [Fintype I] [Fintype J]
    (π : Ω → ℝ) (U : I → Ω → ℝ) (V : J → Ω → ℝ) (v : I → ℝ) (w : J → ℝ)
    (hu : Modes π U) (hz : Modes π V)
    (obs : action π U v = action π V w) (i : I) (j : J)
    (hn : weight π (U i) (V j) ≠ 0) : v i = w j := by
  exact @ReversibleGamma.mode_overlap Ω I J _ _ _ π U V v w hu hz obs i j hn

theorem pair_identification {Ω I J : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype I] [Fintype J]
    (π : Ω → ℝ) (U : I → Ω → ℝ) (V : J → Ω → ℝ) (v : I → ℝ) (w : J → ℝ)
    (r : Rates) (d e : ℝ) (hd : 0 < d) (he : 0 < e)
    (hv : ∀ i, 0 ≤ v i) (hw : ∀ j, 0 ≤ w j)
    (hu : Modes π U) (hz : Modes π V)
    (nv : meanDiagonal π (action π U v) = 1) (nw : meanDiagonal π (action π V w) = 1)
    (obs : pairTransition π U v r d = pairTransition π V w r e) :
    d = e ∧ action π U v = action π V w := by
  exact @ReversibleGamma.pair_identification Ω I J _ _ _ _ π U V v w r d e hd he hv hw hu hz nv nw obs

theorem common_modes {Ω I J : Type*} [Fintype Ω] [Fintype I] [Fintype J]
    (π : Ω → ℝ) (U : I → Ω → ℝ) (V : J → Ω → ℝ) (v : I → ℝ) (w : J → ℝ)
    (r s : Rates) (d e : ℝ) (hd : 0 < d) (he : 0 < e)
    (hv : ∀ i, 0 ≤ v i) (hw : ∀ j, 0 ≤ w j)
    (hu : Modes π U) (hz : Modes π V)
    (obs : pairTransition π U v r d = pairTransition π V w s e) :
    ∃ z : I → ℝ, (∀ i, ∃ j, z i = w j) ∧ (∀ j, ∃ i, z i = w j) ∧
      (∀ i k, v i < v k ↔ z i < z k) ∧
      (∀ h : ℝ → ℝ, action π U (h ∘ z) = action π V (h ∘ w)) ∧
      (∀ i, survival r.p r.shape (d * v i) = survival s.p s.shape (e * z i)) := by
  exact @ReversibleGamma.common_modes Ω I J _ _ _ π U V v w r s d e hd he hv hw hu hz obs

theorem pair_grid_identification {Ω I J X : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype I] [Fintype J]
    (π : Ω → ℝ) (U : I → Ω → ℝ) (V : J → Ω → ℝ) (v : I → ℝ) (w : J → ℝ)
    (r s : Rates) (d e : X → ℝ) (hd : ∀ x, 0 < d x) (he : ∀ x, 0 < e x)
    (hv : ∀ i, 0 ≤ v i) (hw : ∀ j, 0 ≤ w j)
    (hu : Modes π U) (hz : Modes π V)
    (nv : meanDiagonal π (action π U v) = 1) (nw : meanDiagonal π (action π V w) = 1)
    (rich : ((∃ i j, 0 < v i ∧ v i < v j) ∧ (∃ x y z, d x < d y ∧ d y < d z)) ∨
      ((∃ i j k, 0 < v i ∧ v i < v j ∧ v j < v k) ∧ (∃ x y, d x < d y)))
    (obs : ∀ x, pairTransition π U v r (d x) = pairTransition π V w s (e x)) :
    r = s ∧ action π U v = action π V w ∧ d = e := by
  exact @ReversibleGamma.pair_grid_identification Ω I J X _ _ _ _ π U V v w r s d e hd he hv hw hu hz nv nw rich obs

theorem same_state_distance {Ω I : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype I]
    (π : Ω → ℝ) (U : I → Ω → ℝ) (v : I → ℝ) (r : Rates) (a : Ω) (d e : ℝ)
    (ha : 0 < π a) (hv : ∀ i, 0 ≤ v i) (hd : 0 ≤ d) (he : 0 ≤ e)
    (witness : ∃ i, 0 < v i ∧ U i a ≠ 0)
    (obs : π a * pairTransition π U v r d (fun x => if x = a then 1 else 0) a =
      π a * pairTransition π U v r e (fun x => if x = a then 1 else 0) a) :
    d = e := by
  exact @ReversibleGamma.same_state_distance Ω I _ _ _ π U v r a d e ha hv hd he witness obs

theorem same_state_witness {Ω I : Type*} [Fintype Ω] [DecidableEq Ω] [Nontrivial Ω]
    [Fintype I] {π : Ω → ℝ} {U : I → Ω → ℝ} {v : I → ℝ} (a : Ω)
    (hu : Modes π U) (hv : ∀ i, 0 ≤ v i) (hz : ∀ i, v i = 0 → ∀ x y, U i x = U i y) :
    ∃ i, 0 < v i ∧ U i a ≠ 0 := by
  exact @ReversibleGamma.same_state_witness Ω I _ _ _ _ π U v a hu hv hz

theorem tricolor_mixture {S : Type*} [DecidableEq S]
    (colors : Fin 3 ↪ S) (π : S → ℝ) (hp : ∀ x, 0 < π x) (v w : Part → ℝ)
    (missing : ∃ s : Split, v (displayedPart s) = w (displayedPart s))
    (eq : colorMix π v = colorMix π w) : v = w := by
  exact @ReversibleGamma.tricolor_mixture S _ colors π hp v w missing eq

theorem tied_cherry {a b c d e s l : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d)
    (he : 0 < e) (hl : s < l)
    (ab : a+b = s ∨ a+b = l) (cd : c+d = s ∨ c+d = l)
    (ac : a+c+e = s ∨ a+c+e = l) (ad : a+d+e = s ∨ a+d+e = l)
    (bd : b+d+e = s ∨ b+d+e = l) :
    (c = d ∧ c+d = s ∧ d ≤ b ∧ b ≤ e+d ∧ b+e+d = l) ∨
    (a = b ∧ a+b = s ∧ b ≤ d ∧ d ≤ e+b ∧ d+e+b = l) := by
  exact @ReversibleGamma.tied_cherry a b c d e s l hab hcd he hl ab cd ac ad bd

theorem grid_rates (r s : Rates) {x y z u v w A B : ℝ}
    (hx : 0 < x) (hy : x < y) (hz : y < z) (hu : 0 < u) (hv : u < v) (hw : v < w)
    (ha : 1 < A) (hb : 1 < B)
    (e₁ : ratePair r A x = ratePair s B u) (e₂ : ratePair r A y = ratePair s B v)
    (e₃ : ratePair r A z = ratePair s B w) : r = s := by
  exact @ReversibleGamma.grid_rates r s x y z u v w A B hx hy hz hu hv hw ha hb e₁ e₂ e₃

theorem simple_separation {Ω I : Type*} [Fintype Ω] [Fintype I] [Nontrivial I]
    (π w : Ω → ℝ) (f : I → Ω → ℝ) (s b : I → ℝ) (d t u : ℝ)
    (hπ : ∀ x, 0 < π x) (hw : w ≠ 0)
    (norm : ∀ i, weight π (f i) (f i) = 1)
    (orth : ∀ i j, i ≠ j → weight π (f i) (f j) = 0)
    (sq : ∀ x, w x ^ 2 = 1 + ∑ i, s i * f i x)
    (mult : ∀ i x, w x * f i x = s i * w x + b i * f i x)
    (hs : ∃ i, s i ≠ 0)
    (cross : ∀ i j, i ≠ j → u * weight π (f i * f j) (f i * f j) = 0)
    (pair : ∀ i j, d + b i * b j * t + u * weight π (rest w (f i) (b i))
      (rest w (f j) (b j)) = 0) :
    d = 0 ∧ u = 0 ∧ ∃ i j, i ≠ j ∧ f i * f j ≠ 0 := by
  exact @ReversibleGamma.simple_separation Ω I _ _ _ π w f s b d t u hπ hw norm orth sq mult hs cross pair

theorem multiple_separation {Ω : Type*} [Fintype Ω]
    (π : Ω → ℝ) (E F : Submodule ℝ (Ω → ℝ)) (d t u q : ℝ)
    (hπ : ∀ x, 0 < π x)
    (basis : ∃ v ∈ F, ∃ w ∈ F, weight π v v = 1 ∧ weight π w w = 1 ∧ weight π v w = 0)
    (prod : ∀ v ∈ F, ∀ w ∈ F, centered π v w ∈ E)
    (pureEq : ∀ v ∈ F, ∀ w ∈ F, d * weight π v w ^ 2 +
      t * weight π (centered π v w) (centered π v w) = 0)
    (mixedEq : ∀ v ∈ F, ∀ w ∈ F, ∀ x ∈ E, ∀ y ∈ E,
      u * weight π v w * weight π x y + q * weight π (centered π v w) (x * y) = 0) :
    d = 0 ∧ u = 0 := by
  exact @ReversibleGamma.multiple_separation Ω _ π E F d t u q hπ basis prod pureEq mixedEq

theorem ternary_rates (r s : Rates) (g k : Fork) (ρ κ : ℝ)
    (hn : κ = 0 → ρ ≠ 0) (hg : κ = 0 → g.m < g.n) (hk : κ = 0 → k.m < k.n)
    (eq : forkData ρ κ r g = forkData ρ κ s k) : r = s := by
  exact @ReversibleGamma.ternary_rates r s g k ρ κ hn hg hk eq

theorem tripod_collision {Ω : Type*} [DecidableEq Ω] (π : Ω → ℝ) :
    tripodCell π ⟨31/76, 1, by norm_num, by norm_num, by norm_num⟩ (19/7) =
    tripodCell π ⟨7/16, 2, by norm_num, by norm_num, by norm_num⟩ 1 := by
  exact @ReversibleGamma.tripod_collision Ω _ π

theorem binary_collision :
    signs ⟨3/11, 1, by norm_num, by norm_num, by norm_num⟩ (11/5) =
    signs ⟨1/3, 2, by norm_num, by norm_num, by norm_num⟩ 1 := by
  exact @ReversibleGamma.binary_collision

theorem separateLaw_injective {S : Type*} [Fintype S] [DecidableEq S] (colors : Fin 3 ↪ S) (π ρ η ξ : S → ℝ) (hp : ∀ x, 0 < π x)
    (hπ : ∑ z, π z = 1) (hρ : ∑ z, ρ z = 1) (r k : Rates) (g h : Geometry) (s t : Split)
    (hs : Canonical g s) (ht : Canonical h t) (eq : separateLaw π η r g s = separateLaw ρ ξ k h t) :
    π = ρ ∧ s = t ∧ r = k ∧ g = h ∧ (r.p ≠ 0 → η = ξ) := by
  exact @ReversibleGamma.separateLaw_injective S _ _ colors π ρ η ξ hp hπ hρ r k g h s t hs ht eq

theorem quartet_and_pairs {S : Type*} [Fintype S] [DecidableEq S] {X : Type*} (colors : Fin 3 ↪ S) (π ρ η ξ : S → ℝ)
    (hp : ∀ x, 0 < π x) (hπ : ∑ z, π z = 1) (hρ : ∑ z, ρ z = 1)
    (r k : Rates) (g h : Geometry) (s t : Split) (hs : Canonical g s) (ht : Canonical h t)
    (eq : separateLaw π η r g s = separateLaw ρ ξ k h t)
    (D E : X → X → ℝ) (hD : ∀ i j, 0 ≤ D i j) (hE : ∀ i j, 0 ≤ E i j)
    (pairs : ∀ i j, pairOff π r (colors 0) (colors 1) (D i j) =
      pairOff ρ k (colors 0) (colors 1) (E i j)) :
    π = ρ ∧ r = k ∧ D = E ∧ (r.p ≠ 0 → η = ξ) := by
  exact @ReversibleGamma.quartet_and_pairs S _ _ X colors π ρ η ξ hp hπ hρ r k g h s t hs ht eq D E hD hE pairs

end ReversibleGammaChallenge
