module

public import BiconvexInput.StairDefs

@[expose] public section
namespace BiconvexInput

def point {k : ℕ} (i : Fin k) (column : Bool) (h : Fin 4) : ℕ :=
  if column then
    if h.val = 0 then 4*i.val else
    if h.val = 1 then 8*k+4*i.val+1 else
    if h.val = 2 then 16*k+4*i.val+1 else 8*k+4*i.val+2
  else
    if h.val = 0 then 8*k+4*i.val else
    if h.val = 1 then 16*k+4*i.val else
    if h.val = 2 then 16*k+4*i.val+1 else 8*k+4*i.val+2

def nextPoint (column : Bool) (h : Fin 4) : Fin 4 :=
  if column then h+3 else h+1

def pad {k : ℕ} (column : Bool) (h : Fin 4) (j : Fin k) : ℕ :=
  if h.val = 0 ∨ (column = false ∧ h.val = 3) then 4*k+j.val else
  if column = true ∧ h.val = 2 then 20*k+j.val else 12*k+j.val

def front {k : ℕ} (i : Fin k) (column : Bool) (h : Fin 4) (changed : Bool) :
    Option (Fin k) → ℕ
  | none => point i (!column) (if changed then nextPoint column h else h)
  | some j => pad column h j

def near (l r : ℕ → ℕ) (column : Bool) (x y : ℕ) : Prop :=
  if column then l y ≤ x ∧ x ≤ r y else l x ≤ y ∧ y ≤ r x

def rest (l r : ℕ → ℕ) {k : ℕ} (i : Fin k) (column : Bool) (h : Fin 4)
    (changed : Bool) (y : ℕ) : Prop :=
  near l r column (point i column h) y ∧ ∀ j, front i column h changed j ≠ y

end BiconvexInput
