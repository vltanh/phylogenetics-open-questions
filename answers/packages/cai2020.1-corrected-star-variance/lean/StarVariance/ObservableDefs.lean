module
public import StarVariance.TestDefs

@[expose] public noncomputable section
namespace StarVariance

def pairLaw (r : ℚ) (k : ℕ) : Table :=
  if k = 2 then correlationJoint r else if k = 3 then joint3 else joint0

structure Experiment (Ω I : Type*) [Fintype Ω] [Fintype I] (n m : ℕ) (r : ℚ) (c : ℝ) where
  w : Ω → ℚ
  Y : I → Ω → ℚ
  overlap : I → I → ℕ
  nonempty : 0 < Fintype.card I
  nonneg : ∀ ω, 0 ≤ w ω
  mass : ∑ ω, w ω = 1
  bit : ∀ i ω, (Y i ω)^2 = Y i ω
  diagonal : ∀ i, overlap i i = 4
  two : ∀ i, (∑ j, if overlap i j = 2 then (1:ℚ) else 0) = 3*((n:ℚ)-4)*((n:ℚ)-5)
  three : ∀ i, (∑ j, if overlap i j = 3 then (1:ℚ) else 0) = 4*((n:ℚ)-4)
  single : ∀ i, expect w (Y i) = outlierMean m (pearson m c)
  pairs : ∀ i j, j ≠ i → expect w (fun ω => Y i ω * Y j ω) =
    outlierJoint m (pairLaw r (overlap i j)) (pearson m c)

def measured {Ω I : Type*} [Fintype Ω] [Fintype I] {n m : ℕ} {r : ℚ} {c : ℝ}
    (e : Experiment Ω I n m r c) : ℚ :=
  let total := fun ω => ∑ i, e.Y i ω
  expect e.w (fun ω => (total ω - expect e.w total)^2) /
    ((Fintype.card I : ℚ)*(1/20)*(1-1/20))

end StarVariance
