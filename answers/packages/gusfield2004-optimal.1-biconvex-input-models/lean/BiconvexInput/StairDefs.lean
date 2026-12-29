module

public import BiconvexInput.EndpointDefs

@[expose] public section
namespace BiconvexInput

def stairL (k x : ℕ) : ℕ :=
  if x < 8*k then 0 else
  if x < 16*k then x - 8*k - x%4/2 else x - 8*k + 1 + x%2

def stairR (k x : ℕ) : ℕ := max x (8*k-1)

def shiftL (k i x : ℕ) : ℕ :=
  if x = 8*k + 4*i ∨ x = 16*k + 4*i then stairL k x + 1
  else if x = 8*k + 4*i + 2 ∨ x = 16*k + 4*i + 1 then stairL k x - 1
  else stairL k x

def shiftR (k i x : ℕ) : ℕ :=
  if x = 8*k + 4*i ∨ x = 16*k + 4*i then stairR k x + 1
  else if x = 8*k + 4*i + 2 ∨ x = 16*k + 4*i + 1 then stairR k x - 1
  else stairR k x

def stair (k : ℕ) : BiGraph (Fin (24*k)) (Fin (24*k)) :=
  intervals (24*k) (fun x => stairL k x.val) (fun x => stairR k x.val)

def shifted {k : ℕ} (i : Fin k) : BiGraph (Fin (24*k)) (Fin (24*k)) :=
  intervals (24*k) (fun x => shiftL k i.val x.val) (fun x => shiftR k i.val x.val)

def consistent {m : ℕ} (l r : Fin m → ℕ) : Prop :=
  ∀ x y, l x < l y → r x ≤ r y

def midRank {m : ℕ} (l r : Fin m → ℕ) (i : Fin m) : ℕ :=
  (l i + r i)*m + i.val

end BiconvexInput
