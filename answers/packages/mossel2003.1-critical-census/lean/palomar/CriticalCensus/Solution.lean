module

public import CriticalCensus.Main

@[expose] public noncomputable section

open CriticalCensus

namespace CriticalCensusChallenge

open scoped Classical

theorem forest_const {q : ℕ} {M : Channel q} (hM : Stochastic M) (b n : ℕ) (xs : Level q) (c : ℝ) :
    forest b M n xs (fun _ => c) = c := by
  exact @CriticalCensus.forest_const q M hM b n xs c

theorem forest_split {q : ℕ} (b : ℕ) (M : Channel q) (n k : ℕ) (xs : Level q) (f : Level q → ℝ) :
    forest b M (n+k) xs f = forest b M n xs (fun t => forest b M k t f) := by
  exact @CriticalCensus.forest_split q b M n k xs f

theorem forest_append {q : ℕ} {M : Channel q} (hM : Stochastic M) (b n : ℕ) (xs ys : Level q)
    (f : Level q → ℝ) :
    forest b M n (xs ++ ys) f =
      forest b M n xs (fun u => forest b M n ys (fun v => f (u ++ v))) := by
  exact @CriticalCensus.forest_append q M hM b n xs ys f

theorem law_box {q : ℕ} {M : Channel q} (hM : Stochastic M) (b n : ℕ) (i : Fin q) {f : Counts q → ℝ}
    (hf : box f) : 0 ≤ law b M n i f ∧ law b M n i f ≤ 1 := by
  exact @CriticalCensus.law_box q M hM b n i f hf

theorem survival_zero {q : ℕ} (b : ℕ) (M : Channel q) (R : Set (Fin q)) (i : Fin q) :
    survival b M R 0 i = if i ∈ R then 0 else 1 := by
  exact @CriticalCensus.survival_zero q b M R i

theorem survival_step {q : ℕ} {b : ℕ} {M : Channel q} (hM : Stochastic M)
    (R : Set (Fin q)) (n : ℕ) (i : Fin q) :
    survival b M R (n+1) i =
      1 - (1 - ∑ j, M i j * survival b M R n j)^b := by
  exact @CriticalCensus.survival_step q b M hM R n i

theorem survival_closed {q : ℕ} {b : ℕ} {M : Channel q} {R : Set (Fin q)}
    (hM : Stochastic M) (hR : Closed M R) (n : ℕ) {i : Fin q} (hi : i ∈ R) :
    survival b M R n i = 0 := by
  exact @CriticalCensus.survival_closed q b M R hM hR n i hi

theorem extinction_criterion {q : ℕ} {b : ℕ} {M : Channel q} {R : Set (Fin q)}
    (hb : 2 ≤ b) (hM : Stochastic M) (hR : Closed M R) :
    Extinct b M R ↔ ¬ Expanding b M R := by
  exact @CriticalCensus.extinction_criterion q b M R hb hM hR

theorem census_reduction {q : ℕ} {b : ℕ} {M : Channel q} {R : Set (Fin q)}
    (hM : Stochastic M) (hne : R.Nonempty) (hR : Closed M R)
    (hF : Forgets b M R) :
    Forgets b M Set.univ ↔ Extinct b M R := by
  exact @CriticalCensus.census_reduction q b M R hM hne hR hF

theorem census_criterion {q : ℕ} {b : ℕ} {M : Channel q} {R : Set (Fin q)}
    (hb : 2 ≤ b) (hM : Stochastic M) (hne : R.Nonempty) (hR : Closed M R)
    (hF : Forgets b M R) :
    Forgets b M Set.univ ↔ ¬ Expanding b M R := by
  exact @CriticalCensus.census_criterion q b M R hb hM hne hR hF

theorem critical_erasure {b : ℕ} (hb : 2 ≤ b) :
    (b : ℝ) * ((1 / Real.sqrt b)^2) = 1 ∧
    Stochastic (erasure (1 / Real.sqrt b)) ∧
    ¬ Forgets b (erasure (1 / Real.sqrt b)) Set.univ := by
  exact @CriticalCensus.critical_erasure b hb

theorem stride_control {d : ℕ} (hd : 0 < d) (B : Channel d) (hs : spectralBound B) :
    ∃ D : ℝ, 0 < D ∧ ∀ s n : ℕ, d * s ≤ n → ∀ v : Vec d,
      ‖(B ^ n).mulVec v‖ ^ 2 ≤
        D * ∑ p ∈ Finset.range d, ‖(B ^ (n - (p+1)*s)).mulVec v‖ ^ 2 := by
  exact @CriticalCensus.stride_control d hd B hs

theorem energy_identity {d : ℕ} (B W : Channel d) (r : ℕ) (v : Vec d) :
    energy B W r v = form (gramian B W r) v := by
  exact @CriticalCensus.energy_identity d B W r v

theorem control_energy {d : ℕ} (hd : 0 < d) (B W : Channel d) {H : ℕ}
    (hH : 0 < H) (hs : spectralBound B) (ho : observed B W H) :
    ∃ K : ℝ, 0 < K ∧ leverage B W H K := by
  exact @CriticalCensus.control_energy d hd B W H hH hs ho

theorem census_gaussian {d b H : ℕ} {M : Channel (d+1)} {π : Vec (d+1)}
    {θ C : ℝ} {decode : ℕ → Vec d → Counts (d+1)}
    (hd : 0 < d) (hb : 2 ≤ b) (hH : 0 < H) (hM : Stochastic M)
    (hs : spectralBound (dual b M)) (ho : observed (dual b M) (innovation M π) H)
    (ht : 0 < θ) (ht' : θ < 1) (hc : 1 ≤ C)
    (hD : Decodes b H M π decode) (hL : BlockEstimate b H M π θ C decode)
    (hp : Primitive M) (hπ : Stationary M π) (hG : GaussianRules (dual b M) (innovation M π) H C) :
    ∃ D : ℝ, 0 < D ∧ ∀ n ≥ H, ∀ i f, box f →
      |law b M n i f - transition (dual b M) (innovation M π) n (f ∘ decode n)
        (centered b π 0 [i])| ≤ D / ((n:ℝ)+1) := by
  exact @CriticalCensus.census_gaussian d b H M π θ C decode hd hb hH hM hs ho ht ht' hc hD hL hp hπ hG

theorem census_rate {d b H : ℕ} {M : Channel (d+1)} {π : Vec (d+1)}
    {θ C : ℝ} {decode : ℕ → Vec d → Counts (d+1)}
    (hd : 0 < d) (hb : 2 ≤ b) (hH : 0 < H) (hM : Stochastic M)
    (hs : spectralBound (dual b M)) (ho : observed (dual b M) (innovation M π) H)
    (ht : 0 < θ) (ht' : θ < 1) (hc : 1 ≤ C)
    (hD : Decodes b H M π decode) (hL : BlockEstimate b H M π θ C decode)
    (hp : Primitive M) (hπ : Stationary M π) (hG : GaussianRules (dual b M) (innovation M π) H C) :
    ∃ D : ℝ, 0 < D ∧ ∀ n ≥ H, ∀ i j,
      distance b M n i j ≤ D / Real.sqrt ((n:ℝ)+1) := by
  exact @CriticalCensus.census_rate d b H M π θ C decode hd hb hH hM hs ho ht ht' hc hD hL hp hπ hG

theorem census_forgets {d b H : ℕ} {M : Channel (d+1)} {π : Vec (d+1)}
    {θ C : ℝ} {decode : ℕ → Vec d → Counts (d+1)}
    (hd : 0 < d) (hb : 2 ≤ b) (hH : 0 < H) (hM : Stochastic M)
    (hs : spectralBound (dual b M)) (ho : observed (dual b M) (innovation M π) H)
    (ht : 0 < θ) (ht' : θ < 1) (hc : 1 ≤ C)
    (hD : Decodes b H M π decode) (hL : BlockEstimate b H M π θ C decode)
    (hp : Primitive M) (hπ : Stationary M π) (hG : GaussianRules (dual b M) (innovation M π) H C) :
    Forgets b M Set.univ := by
  exact @CriticalCensus.census_forgets d b H M π θ C decode hd hb hH hM hs ho ht ht' hc hD hL hp hπ hG

theorem census_profile {d b H : ℕ} {M : Channel (d+1)} {π : Vec (d+1)}
    {θ C : ℝ} {decode : ℕ → Vec d → Counts (d+1)}
    (hd : 0 < d) (hb : 2 ≤ b) (hH : 0 < H) (hM : Stochastic M)
    (hs : spectralBound (dual b M)) (ho : observed (dual b M) (innovation M π) H)
    (ht : 0 < θ) (ht' : θ < 1) (hc : 1 ≤ C)
    (hD : Decodes b H M π decode) (hL : BlockEstimate b H M π θ C decode)
    (hp : Primitive M) (hπ : Stationary M π) (hG : GaussianRules (dual b M) (innovation M π) H C)
    (hR : RoundedProfile b H (dual b M) (innovation M π) π C decode) :
    ∃ D : ℝ, 0 < D ∧ ∀ n ≥ H, ∀ i j,
      |distance b M n i j - PairProfile (dual b M) (innovation M π) n
        (centered b π 0 [i]) (centered b π 0 [j])| ≤ D / ((n:ℝ)+1) := by
  exact @CriticalCensus.census_profile d b H M π θ C decode hd hb hH hM hs ho ht ht' hc hD hL hp hπ hG hR

theorem centered_defects {d b : ℕ} {M : Channel (d+1)} {π : Vec (d+1)}
    {θ : ℝ} (hb : 2 ≤ b) (hM : Stochastic M) (hp : Primitive M)
    (hs : Stationary M π) (ht : 0 < θ) (ht' : θ < 1) :
    ∃ D : ℝ, 0 < D ∧ Centering b M π θ D := by
  exact @CriticalCensus.centered_defects d b M π θ hb hM hp hs ht ht'

end CriticalCensusChallenge
