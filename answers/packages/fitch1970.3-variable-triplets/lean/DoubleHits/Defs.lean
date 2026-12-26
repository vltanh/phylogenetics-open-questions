module
public import Mathlib

@[expose] public noncomputable section
namespace DoubleHits
open Finset
open scoped Classical

variable {I S K : Type}

def law [Fintype I] (w : I → ℝ) :=
  (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1

def avg [Fintype I] (w f : I → ℝ) := ∑ i, w i * f i

def mix (b x y : ℝ) := b*x + (1-b)*y

def chain (T : (K → ℝ) → K → ℝ) (g : K → ℝ) : ℕ → K → ℝ
  | 0 => g
  | n+1 => T (chain T g n)

abbrev Full (S I K : Type) := S × (I → K)

def weights (q : ℝ) (active : S → I → Bool) (s : S) (i : I) :=
  if active s i then q else 0

def globalStep [Fintype I] [Fintype S] [Fintype K]
    (w : S → ℝ) (active : S → I → Bool) (q b : ℝ)
    (P : K → K → ℝ) (f : Full S I K → ℝ) (x : Full S I K) :=
  avg (weights q active x.1) fun i =>
    avg (P (x.2 i)) fun y =>
      let z := Function.update x.2 i y
      mix b (f (x.1,z)) (avg w (fun s => f (s,z)))

def start (a : ℝ) (f : Bool → K → ℝ) (k : K) := mix a (f true k) (f false k)

def refresh (a b : ℝ) (f : Bool → K → ℝ) (t : Bool) (k : K) :=
  mix b (f t k) (start a f k)

def step [Fintype K] (a q b : ℝ) (P : K → K → ℝ)
    (f : Bool → K → ℝ) (t : Bool) (k : K) :=
  if t then mix q (avg (P k) (refresh a b f t)) (refresh a b f t k)
  else refresh a b f t k

def tag [Fintype K] (a q b : ℝ) (P : K → K → ℝ)
    (g : K → ℝ) : ℕ → Bool → K → ℝ
  | 0 => fun _ => g
  | n+1 => step a q b P (tag a q b P g n)

def single (active : S → I → Bool) (i : I) (f : Bool → K → ℝ)
    (x : Full S I K) := f (active x.1 i) (x.2 i)

def countValue [Fintype I] (g : K → ℝ) (x : Full S I K) := ∑ i, g (x.2 i)

def perSite [Fintype K] (a q b : ℝ) (P : K → K → ℝ) (g : K → ℝ) (n : ℕ) (k : K) :=
  start a (tag a q b P g n) k

abbrev H := Fin 4

def changed : H → H → ℝ :=
  ![![0, 1, 0, 0],
    ![1/9, 2/9, 2/3, 0],
    ![0, 2/9, 4/9, 1/3],
    ![0, 0, 1/3, 2/3]]

def seen : H → H → ℝ :=
  ![![0, 1, 0, 0],
    ![0, 1/3, 2/3, 0],
    ![0, 0, 2/3, 1/3],
    ![0, 0, 0, 1]]

def double : H → ℝ := ![0,0,1,0]

def expected (N a q b : ℝ) (n : ℕ) := N * perSite a q b changed double n 0

def same (u q b : ℝ) (j : ℕ) := u + (q-u)*b^j

def lost (a b : ℝ) := (1-b)*(1-a)

def reportMean [Fintype K] (T : (K → ℝ) → K → ℝ) (initial : K → ℝ)
    (d : ℕ → ℝ) (limit : ℕ) (f : K → ℝ) :=
  ∑ n ∈ range (limit+1), d n * avg initial (chain T f n)

end DoubleHits
