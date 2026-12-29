import Collinear.StatementSaturation

open scoped NNReal

-- BEGIN DATABASE_RISK DEFINITIONS
namespace Collinear.JC
noncomputable section
open scoped Classical

def swapColumn (c : RefColumn) : RefColumn := (c.2.1,c.1,c.2.2)
def swapAlignment (k N : ℕ) (A : Fin N → Fin k → RefColumn) :
    Fin N → Fin k → RefColumn := fun b t => swapColumn (A b t)
def swapObservation (k N : ℕ) :
    ((Fin N → Fin k → RefColumn) × (Fin N → Fin k → DNA)) ≃
    ((Fin N → Fin k → RefColumn) × (Fin N → Fin k → DNA)) where
  toFun z := (swapAlignment k N z.1,z.2)
  invFun z := (swapAlignment k N z.1,z.2)
  left_inv z := by
    rcases z with ⟨A,q⟩
    rfl
  right_inv z := by
    rcases z with ⟨A,q⟩
    rfl

def databaseView (k N : ℕ) (A : Fin N → Fin k → RefColumn)
    (branch : Bool) (w : Fin k → DNA) : ℚ≥0 :=
  fullDatabase branch (N*k) k (flatColumn k N A) w

def databaseQueryDecision (k N : ℕ)
    (rule : (Bool → (Fin k → DNA) → ℚ≥0) → (Fin N → Fin k → DNA) → Bool)
    (z : (Fin N → Fin k → RefColumn) × (Fin N → Fin k → DNA)) : Bool :=
  rule (databaseView k N z.1) z.2

end
end Collinear.JC
-- END DATABASE_RISK DEFINITIONS
