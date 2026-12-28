module

public import SpectralRecovery.SwitchData

set_option autoImplicit false

@[expose] public section

namespace SpectralRecovery.Switch
noncomputable section
open scoped Classical

open Lane

inductive Mode where
  | regular | xu | xv | yu | yv
  deriving DecidableEq, Fintype

def has (i : Lane) (p : Triple) : Bool := i == p.1 || i == p.2.1 || i == p.2.2

def mode (p : Triple) : Mode :=
  if has z p && (has x p || has y p) && (has u p || has v p) then
    if has x p then (if has u p then .xu else .xv)
    else if has u p then .yu else .yv
  else .regular

def mate (p : Triple) : Triple :=
  if !(has z p) && (has u p || has v p) then flipTriple p else p

def patternAt (g : Bool) (i j : Lane) (t : ℕ) :=
  if t < 10 then together g t i j else terminal i == terminal j

def traceAt (g : Bool) (p : Triple) (t : ℕ) : ℕ :=
  (if patternAt g p.1 p.2.1 t then 1 else 0) +
  (if patternAt g p.1 p.2.2 t then 2 else 0) +
  (if patternAt g p.2.1 p.2.2 t then 4 else 0)

def calendar (g : Bool) (p : Triple) : List ℕ :=
  (List.range 12).map (fun i => traceAt g p (i+1))

def early : Mode → ℕ
  | .xu | .xv => 2
  | _ => 1

def late (g : Bool) : Mode → ℕ
  | .xu => if g then 7 else 5
  | .xv => if g then 6 else 7
  | .yu => if g then 5 else 7
  | .yv => if g then 7 else 6
  | .regular => 0

def checkCalendar (g : Bool) (p : Triple) : Bool :=
  let s := early (mode p)
  let l := late g (mode p)
  let a := traceAt g p 1
  let b := traceAt g p 12
  [1,2,4].contains a && [1,2,4].contains b && a != b &&
    calendar g p == List.replicate s a ++ List.replicate (l-s) 0 ++ List.replicate (12-l) b

def classCheck (p : Triple) : Bool :=
  if mode p == .regular then calendar false p == calendar true (mate p)
  else checkCalendar false p && checkCalendar true p

def decay (r : ℝ) := Real.exp (-r)

def base₂ (k m : ℝ) := k/(k+2*m)

def base₃ (k m : ℝ) := k/(k+m) * base₂ k m

def partialMerger (k m : ℝ) (n : ℕ) :=
  ∫ t in (0:ℝ)..(n:ℝ), k * Real.exp (-(k+m)*t)

/-- Expected product of the three nucleotide signs after survival through
the common initial stem, for a pair followed by a different pair. -/
def term (k m : ℝ) (e l : ℕ) :=
  base₂ k m * partialMerger k m e * ((decay m^l)^2+(decay m^12)^2)/2 +
  decay k^e * decay m^l * (decay m^12)^2 *
    (base₂ k m * partialMerger k m (12-l) + base₃ k m * (decay k*decay m)^(12-l))

def evaluation (k m : ℝ) (g : Bool) (f : List ℕ → ℝ) (p : Triple) : ℝ :=
  if mode p = .regular then f (calendar g p)
  else term k m (early (mode p)) (late g (mode p))

def meanSite (k m : ℝ) (g : Bool) (f : List ℕ → ℝ) :=
  (∑ p, evaluation k m g f p) / 216

def sign : Fin 3 → Fin 4 → ℝ :=
  ![![1,1,-1,-1],![1,-1,1,-1],![1,-1,-1,1]]

def transition (a : ℝ) (i j : Fin 4) : ℝ :=
  (1-a)/4 + if i = j then a else 0

def pushSign (k : Fin 3) (a : ℝ) (i : Fin 4) :=
  ∑ j : Fin 4, transition a i j * sign k j

def cherryScore (a b c : ℝ) (i : Fin 4) :=
  (∑ j : Fin 4, transition b i j * (pushSign 0 a j * pushSign 1 a j)) * pushSign 2 c i

end
end SpectralRecovery.Switch
