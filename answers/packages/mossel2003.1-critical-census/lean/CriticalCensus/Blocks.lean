module

public import CriticalCensus.Cancellation
public import CriticalCensus.Mixture
public import CriticalCensus.Duality

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

def observe {d : ℕ} (b : ℕ) (π : Vec (d+1)) (J : Noise d) (j r : ℕ)
    (g : Vec d → ℝ) (ys : Level (d+1)) : ℝ :=
  if r = 0 then blur J j g (counts ys) else g (centered b π j ys)

theorem block_compare {d b H : ℕ} {M : Channel (d+1)} {π : Vec (d+1)}
    {θ C : ℝ} {J : Noise d} (hd : 0 < d) (hb : 2 ≤ b) (hH : 0 < H)
    (hM : Stochastic M) (hπ : Stationary M π) (ht : 0 < θ) (ht' : θ < 1) (hc : 1 ≤ C)
    (hD : Cells b H M π θ C J) (hL : LocalLimit b H M π θ C J)
    (j h r : ℕ) (hh : H ≤ h) (hh' : h ≤ 2*H) (xs : Level (d+1)) (hx : xs.length = b^j)
    (hv : (gramian (dual b M) (innovation M π) h).PosDef)
    (g : Vec d → ℝ) (hg : box g) (hm : Measurable g) (L : ℝ) (hpos : 0 ≤ L)
    (hfit : if r = 0 then L = 1 else quadraticError L g) :
    |forest b M h xs (observe b π J (j+h) r g) -
      transition (dual b M) (innovation M π) h g (centered b π j xs)| ≤
      (2*C) * L * residual b π θ j xs := by
  sorry

end CriticalCensus
