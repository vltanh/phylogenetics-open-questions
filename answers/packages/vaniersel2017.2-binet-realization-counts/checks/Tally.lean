import BinetCounts

open BinetCounts

def pairIndex (a b : ℕ) := a + b * (b - 1) / 2

def observation (ticket a b : ℕ) : Bool :=
  if a = b then false else
    let i := pairIndex (min a b) (max a b)
    ticket / 3^i % 3 == (if a < b then 1 else 2)

def tally (n ticket : ℕ) :=
  countNetworks (fun a b => observation ticket a b = true) (Finset.range n)

#eval IO.println (toString ((List.range 4).map fun n =>
  (List.range (3^((n+1)*n/2))).map fun ticket => tally (n+1) ticket))
