module
public import FastMulRFSCritical.Defs

@[expose] public noncomputable section
namespace FastMulRFSCritical

def flowGrowth (birth death t : ℝ) : ℝ := Real.exp ((birth - death) * t)

def flowTime (birth death t : ℝ) : ℝ :=
  if birth = death then birth * t else birth * (flowGrowth birth death t - 1) / (birth - death)

def flowDen (u q : ℝ) : ℝ := 1 + u * (1 - q)

def flowPGF (birth death q t : ℝ) : ℝ :=
  1 - flowGrowth birth death t * (1 - q) / flowDen (flowTime birth death t) q

def flowJac (birth death q t : ℝ) : ℝ :=
  flowGrowth birth death t / flowDen (flowTime birth death t) q ^ 2

def flowSide (birth death e a t : ℝ) : ℝ :=
  flowPGF birth death (e + a) t - flowPGF birth death e t

def flowKernel (e a b z u : ℝ) : ℝ :=
  flowDen u z ^ 2 / (flowDen u e ^ 2 * flowDen u (e + a) * flowDen u (e + b))

def flowPrimitive (e a b z u : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..u, flowKernel e a b z v

def mixedFlow (birth death a b z m₀ : ℝ) (I : ℝ → ℝ) (t : ℝ) : ℝ :=
  flowJac birth death z t * (m₀ + 2 * a * b * I (flowTime birth death t))

end FastMulRFSCritical
