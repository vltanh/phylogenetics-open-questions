module

public import EntryRepair.Defs

@[expose] public section

namespace EntryRepair

variable {U V R C : Type}

/-- The left vertices are protected. A mask selects right vertices for deletion. -/
def keep (mask : V → Bool) : Sum U V → Prop
  | .inl _ => True
  | .inr v => mask v = false

def Colored (G : Sum U V → Sum U V → Prop) (mask : V → Bool) : Prop :=
  ∃ f : Sum U V → Bool, ∀ x y, G x y → keep mask x → keep mask y → f x ≠ f y

def Protected (G : Sum U V → Sum U V → Prop) (items : List V) (k : Nat) : Prop :=
  ∃ mask : V → Bool, (items.filter mask).length ≤ k ∧ Colored G mask

def OCT (G : V → V → Prop) (k : Nat) : Prop :=
  ∃ deleted : List V, deleted.length ≤ k ∧
    ∃ f : V → Bool, ∀ x y, G x y → x ∉ deleted → y ∉ deleted → f x ≠ f y

abbrev Copy (U V : Type) (k : Nat) := Sum (U × Fin (k+1)) V

def forget (k : Nat) : Copy U V k → Sum U V
  | .inl (u,_) => .inl u
  | .inr v => .inr v

def copies (G : Sum U V → Sum U V → Prop) (k : Nat) (x y : Copy U V k) : Prop :=
  G (forget k x) (forget k y)

/-- Every fragment pair conflicting at any locus is adjacent. -/
def RowAdj (M : Matrix R C Bool) : Sum Empty R → Sum Empty R → Prop
  | .inr r, .inr s => ∃ c a b, M r c = some a ∧ M s c = some b ∧ a ≠ b
  | _, _ => False

def Mixed (M : Matrix R C Bool) (c : C) : Prop :=
  ∃ r s, M r c = some false ∧ M s c = some true

/-- Each protected row pair has opposite colors. Only mixed columns have incident edges. -/
def ColumnAdj (M : Matrix R C Bool) : Sum (R × Bool) C → Sum (R × Bool) C → Prop
  | .inl (r,a), .inl (s,b) => r = s ∧ a ≠ b
  | .inl (r,a), .inr c => Mixed M c ∧ M r c = some a
  | .inr c, .inl (r,a) => Mixed M c ∧ M r c = some a
  | .inr _, .inr _ => False

def RowBudget (M : Matrix R C Bool) (rows : List R) (k : Nat) : Prop :=
  ∃ d : R → Bool, (rows.filter d).length ≤ k ∧
    ∃ s : R → Bool, ∃ h : Bool → C → Bool, Fits (erase M (fun r _ => d r)) s h

def ColumnBudget (M : Matrix R C Bool) (cols : List C) (k : Nat) : Prop :=
  ∃ d : C → Bool, (cols.filter d).length ≤ k ∧
    ∃ s : R → Bool, ∃ h : Bool → C → Bool, Fits (erase M (fun _ c => d c)) s h

def actual (M : Matrix R C Bool) (mask : R → C → Bool) (p : R × C) : Bool :=
  (M p.1 p.2).isSome && mask p.1 p.2

end EntryRepair
