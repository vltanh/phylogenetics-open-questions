module

public import RTDMosaic.TestDefs

@[expose] public section

noncomputable section
open Finset

namespace RTDMosaic

def runPair (K : ℕ) (b : Bool) : List ℕ :=
  if b then [K+1,K] else [K,K+1]

def code (K : ℕ) (x : List Bool) : DNA :=
  train K (K :: (x.flatMap (runPair K) ++ [K]))

def front (K : ℕ) : DNA :=
  List.replicate K Base.C ++ List.replicate K Base.A ++ List.replicate (K-1) Base.C

def tile (K : ℕ) (b : Bool) : DNA :=
  [Base.C] ++ List.replicate (if b then K+1 else K) Base.A ++
    List.replicate K Base.C ++ List.replicate (if b then K else K+1) Base.A ++
    List.replicate (K-1) Base.C

def back (K : ℕ) : DNA :=
  [Base.C] ++ List.replicate K Base.A ++ List.replicate K Base.C

def localWindow (K : ℕ) (s : DNA) (i : ℕ) : DNA :=
  window s (3*K-1 + i*(4*K+1)) (K+2)

def readout (K : ℕ) (s : DNA) (i : ℕ) : Bool :=
  decide ((feature (localWindow K s i) [Base.C]).1 = 0)

def encode (K n : ℕ) (z : ℕ → Bool) : DNA :=
  code K (List.ofFn fun i : Fin (n+1) => z i)

def sampleLoss (K : ℕ) (panel : Finset DNA) (s : DNA) : ℕ → Bool → ℝ :=
  localLoss panel (localWindow K s) (testRefs K)

def minority (n : ℕ) (z : ℕ → Bool) : ℕ :=
  min (mismatches n z (fun _ => false)).card (mismatches n z (fun _ => true)).card

/-- Longer windows allow the panel to consist solely of length k words. -/
def scaleTemplate (K k : ℕ) (a : Bool) : DNA :=
  (train k [K+a.toNat]).take (K+2*k)

def scaleWindow (K k : ℕ) (s : DNA) (i : ℕ) : DNA :=
  window s (3*K-k + i*(4*K+1)) (K+2*k)

def scaleLoss (K k : ℕ) (g : ℝ → ℝ) (panel : Finset DNA) (s : DNA) (i : ℕ) (a : Bool) : ℝ :=
  transformed g panel (scaleWindow K k s i) (scaleTemplate K k a)

end RTDMosaic
