import Collinear.StatementCounterexample

open scoped NNReal

-- BEGIN TREE DEFINITIONS
namespace Collinear.JC
noncomputable section

def kernel (a b : DNA) : ℚ≥0 := if a = b then 5 / 8 else 1 / 8
def doubleKernel (a b : DNA) : ℚ≥0 := if a = b then 7 / 16 else 3 / 16

def referenceMass (a b c : DNA) : ℚ≥0 :=
  ∑ z : DNA, (1 / 4) * doubleKernel z a * doubleKernel z b * doubleKernel z c

def midpointMass (a b c x : DNA) : ℚ≥0 :=
  ∑ z : DNA, (1 / 4) * kernel z x * kernel x a * doubleKernel z b * doubleKernel z c

def leafMass (a b c x : DNA) : ℚ≥0 :=
  ∑ u : DNA, midpointMass a b c u * kernel u x

def posterior (leaf : Bool) (a b c x : DNA) : ℚ≥0 :=
  (if leaf then leafMass a b c x else midpointMass a b c x) / referenceMass a b c

/- A literal joint term on centre z, two midpoints u,v, two ghost leaves x,y,
   and observed tips a,b,c. The third pendant edge is already composed. -/
def joint (a b c z u v x y : DNA) : ℚ≥0 :=
  (1 / 4) * kernel z u * kernel u a * kernel u x *
    kernel z v * kernel v b * kernel v y * doubleKernel z c

def background (leaf : Bool) (x : DNA) : ℚ≥0 :=
  if leaf then (if x = 0 then 223 / 424 else 67 / 424)
  else (if x = 0 then 85 / 106 else 7 / 106)

def rowX (leaf : Bool) (x : DNA) : ℚ≥0 :=
  if leaf then
    if x = 0 then 123 / 264 else if x = 1 then 51 / 264 else 45 / 264
  else if x = 0 then 45 / 66 else if x = 1 then 9 / 66 else 6 / 66

def rowY (leaf : Bool) (x : DNA) : ℚ≥0 :=
  if leaf then
    if x = 0 then 67 / 264 else if x = 1 then 103 / 264 else 47 / 264
  else if x = 0 then 17 / 66 else if x = 1 then 35 / 66 else 7 / 66

/- Branch false is the first reference pendant edge; true is the second.
   Reference column X=(A,C,A), Y=(C,A,A), B=(A,A,A). -/
def markerRow (leaf branch : Bool) (b : ℕ) (x : DNA) : ℚ≥0 :=
  if b % 2 = 0 then (if branch then rowY leaf x else rowX leaf x)
  else (if branch then rowX leaf x else rowY leaf x)

/- Columns are indexed by (block, offset), with k positions per complete block.
   A block ends with X or Y; its first k-1 positions are B. The final block
   contains only its first k-1 B positions. -/
def blockColumn (leaf branch : Bool) (k b r : ℕ) (x : DNA) : ℚ≥0 :=
  if r + 1 = k then markerRow leaf branch b x else background leaf x

def windowColumn (leaf branch : Bool) (k b r t : ℕ) (x : DNA) : ℚ≥0 :=
  if r + t < k then blockColumn leaf branch k b (r + t) x
  else blockColumn leaf branch k (b + 1) (r + t - k) x

def blockWindowScore (leaf branch : Bool) (k b : ℕ) (r : Fin k)
    (word : Fin k → DNA) : ℚ≥0 :=
  ∏ t : Fin k, windowColumn leaf branch k b r.val t.val (word t)

def pairedSwap (m : ℕ) (b : Fin (2 * m)) : Fin (2 * m) :=
  if h : b.val % 2 = 0 then
    ⟨b.val + 1, by have := b.isLt; omega⟩
  else ⟨b.val - 1, by have := b.isLt; omega⟩

/- This is the complete maximum over the two ghost types and every valid
   length-k window in (B^(k-1) X B^(k-1) Y)^m B^(k-1). -/
def branchDatabase (branch : Bool) (m k : ℕ) (word : Fin k → DNA) : ℚ≥0 :=
  Finset.univ.sup fun leaf : Bool =>
    Finset.univ.sup fun b : Fin (2 * m) =>
      Finset.univ.sup fun r : Fin k => blockWindowScore leaf branch k b.val r word

end
end Collinear.JC
-- END TREE DEFINITIONS
