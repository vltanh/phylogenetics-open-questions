module

public import FiveCycleImages.BarrierDefs
public import FiveCycleImages.Full

@[expose] public noncomputable section

namespace FiveCycleImages


def height (b t y R : ℝ) : ℝ :=
  b*(3*t*R*(1-R^2) + b^2*y*(1-R^6))

def rowData (b t y R n s : ℝ) : Signals :=
  ⟨s,n+y,b,t-n,n+b*y,t*R-n⟩

lemma data_center (b t y R n s : ℝ) : (rowData b t y R n s).center = n-b*t*R := by
  unfold rowData Signals.center
  dsimp
  ring

lemma data_delta (b t y R n s : ℝ) :
    (rowData b t y R n s).delta = (1-b)^3*t^2*(n-b*t*R^3) := by
  simp only [rowData, Signals.delta, Signals.left, Signals.mid, Signals.mass]
  ring

lemma data_excess (b t y R n s : ℝ) :
    (rowData b t y R n s).excess = (1-b)^7*t^6*(s-height b t y R) := by
  let q := rowData b t y R n s
  have hl : q.left = (1-b)*t := by simp only [q,rowData,Signals.left,Signals.mass]; ring
  have hm : q.mid = (1-b)*t*R := by simp only [q,rowData,Signals.mid,Signals.mass]; ring
  have hy : q.a-q.d = (1-b)*y := by simp only [q,rowData]; ring
  change q.excess = _
  rw [Signals.excess, hl, hm, hy]
  change s*(1-b)*((1-b)*t)^6 - b*(3*((1-b)*t*R)*(((1-b)*t)^2-((1-b)*t*R)^2)*
    ((1-b)*t)^4 + b^2*((1-b)*y)*(((1-b)*t)^6-((1-b)*t*R)^6)) = _
  generalize 1-b = d
  unfold height
  ring

lemma no_reverse (j : Row) (p : Params) : (signals (mirror (render j false p))).s = 0 := by
  cases j <;> simp [signals, render, orient, mirror, expand0, expand1, expand4, expand5, expand6]

lemma data_B (p : Params) :
    signals (render .B false p) = rowData p.b p.t p.y p.x (p.b*p.t*p.x^3)
      (height p.b p.t p.y p.x + (1-p.z)*p.x^3*p.b*(p.t + p.x^3*p.b^2*p.y)) := by
  simp [signals, height, render, orient, expand0, reduce0, output04, rowData]
  repeat' first | constructor | ring1

lemma data_AB (p : Params) :
    signals (render .AB false p) = rowData p.b p.t p.y p.x
      (p.b*p.t*p.x^3*((p.z+2)/3)) (height p.b p.t p.y p.x) := by
  simp [signals, height, render, orient, expand4, reduce0, output04, rowData]
  repeat' first | constructor | ring1

lemma data_BC (p : Params) (ht : 0 < p.t) :
    signals (render .BC false p) = rowData p.b p.t p.y (p.z/p.t)
      (p.b*p.z*p.x^2) (p.b*(3*p.z*(1-p.x^2) + p.b^2*p.y*(1-p.x^6))) := by
  simp [signals, render, orient, expand5, reduce0, output5, rowData, mul_div_cancel₀ _ ht.ne']
  repeat' first | constructor | ring1

lemma data_C (p : Params) :
    (signals (render .C false p)).s = (p.z-1)*(p.b*p.x+p.y*p.b^3) ∧
    (signals (render .C false p)).center = 0 := by
  simp [Signals.center, signals, render, orient, expand1, reduce0, output1]
  repeat' first | constructor | ring1

lemma data_CD (p : Params) (hx : 0 < p.x) :
    (signals (render .CD false p)).s = 0 ∧
    (signals (render .CD false p)).center = p.b*p.z*(1-p.x^2) ∧
    (signals (mirror (render .CD false p))).center = p.b*p.y*(p.x^2-p.b^2)/p.x^2 := by
  simp [Signals.center, signals, render, mirror, orient, expand6, reduce0, output6]
  constructor
  · ring
  field_simp
  ring

end FiveCycleImages
