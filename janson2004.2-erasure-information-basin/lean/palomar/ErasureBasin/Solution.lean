import ErasureBasin.Main

/-! Four matching target proofs; source-audited, not compiled. -/

noncomputable section
open scoped BigOperators

namespace ErasureBasinChallenge

open ErasureBasin

variable {I X Y : Type*} [Fintype I] [Fintype X] [Fintype Y]

theorem pointwise_tensor_bound {π : Prior I} {L : ℝ} (hL : 1 ≤ L)
    (hbound : ∀ i, 1 ≤ L * π.weight i) {f g : I → ℝ}
    (hf : IsDensity π.weight f) (hg : IsDensity π.weight g) :
    let u : I → ℝ := fun i => f i - 1
    let v : I → ℝ := fun i => g i - 1
    let A := energy π.weight u
    let B := energy π.weight v
    let c := inner π.weight u v
    let d := inner π.weight (fun i => (u i)^2) v
    let e := inner π.weight u (fun i => (v i)^2)
    jointPoint π.weight f g ≤
      A+B+2*c+2*d+2*e-c*(A+B) + tensorConstant L*A*B := by
  exact ErasureBasin.pointwise_tensor_bound hL hbound hf hg

theorem tensorization {π : Prior I} {L : ℝ} (hL : 1 ≤ L)
    (hbound : ∀ i, 1 ≤ L * π.weight i)
    (E : Experiment π X) (F : Experiment π Y) :
    jointInformation E F ≤ information E + information F +
      tensorConstant L * information E * information F := by
  exact ErasureBasin.tensorization hL hbound E F

theorem pairTV_square_le {π : Prior I} {L : ℝ} (hL : 0 ≤ L)
    (hbound : ∀ i, 1 ≤ L * π.weight i) (E : Experiment π X) (i j : I) :
    (pairTV E i j)^2 ≤ L * information E := by
  exact ErasureBasin.pairTV_square_le hL hbound E i j

theorem erasure_broadcast_bound {π : Prior I} {L r δ γ t : ℝ} (hL : 1 ≤ L)
    (hbound : ∀ i, 1 ≤ L*π.weight i) (hr0 : 0 ≤ r)
    (M : StationaryKernel π) (hr : EnergyContraction π M.value r)
    (b : ℕ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hbasin : (b:ℝ)*r*(1+tensorConstant L*r*δ)^(b-1) ≤ γ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hstart : t*((Fintype.card I:ℝ)-1) ≤ δ)
    (n : ℕ) (i j : I) :
    information (treeExperiment M b (erasureExperiment π t ht0 ht1) n) ≤
      γ^n*t*((Fintype.card I:ℝ)-1) ∧
    (pairTV (treeExperiment M b (erasureExperiment π t ht0 ht1) n) i j)^2 ≤
      L*γ^n*t*((Fintype.card I:ℝ)-1) := by
  exact ErasureBasin.erasure_broadcast_bound hL hbound hr0 M hr b hγ0 hγ1 hbasin ht0 ht1 hstart n i j

end ErasureBasinChallenge
