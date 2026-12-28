module

public import NetworkFit.Defs
public import WholeGeneML.Search

@[expose] public section

namespace NetworkFit
open WholeGeneML
noncomputable section

/-- All rows at a candidate use the same network and numerical coordinates.
Each word specifies a product of locus averages and a known positive multiplier. -/
structure Table (P I Q : Type) (Y : Q → Type) where
  vertices : I → ℕ
  graph : (i : I) → Network (vertices i)
  observations : (i : I) → (q : Q) → Y q → List (Locus (vertices i) P)
  multiplier : I → (q : Q) → Y q → ℝ
  positive : ∀ i q y, 0 < multiplier i q y

variable {P I Q Ω : Type} {Y : Q → Type}

def Table.candidate (T : Table P I Q Y) (i : I) (q : Q) (y : Y q) : Candidate P :=
  ⟨T.vertices i, T.graph i, T.observations i q y⟩

def Table.mass (T : Table P I Q Y) (t : I × (P → ℝ)) (q : Q) (y : Y q) : ℝ :=
  T.multiplier t.1 q y * (T.candidate t.1 q y).score t.2

/-- A model can omit boundaries, subject to including all interior settings. -/
structure Fit (P I Q Ω : Type) (Y : Q → Type) [Fintype Q] where
  table : Table P I Q Y
  null : Set (I × (P → ℝ))
  contains : ∀ i x, interior x → (i, x) ∈ null
  physical : ∀ t ∈ null, cube t.2 ∧ ∀ q y, (table.candidate t.1 q y).validAt t.2
  positive : ∀ t ∈ null, ∀ q y, 0 < table.mass t q y
  observe : (q : Q) → Ω → Y q
  weight : Q → ℝ
  predict : (q : Q) → Y q → ℝ
  weights : ∀ q, 0 ≤ weight q
  numerators : ∀ q y, 0 ≤ predict q y

variable [Fintype Q]

def Fit.value (F : Fit P I Q Ω Y) (t : I × (P → ℝ)) :=
  evidence Y F.observe F.weight F.predict (F.table.mass t)

def Fit.target (F : Fit P I Q Ω Y) := profile F.null F.value

def Fit.grid (F : Fit P I Q Ω Y) (k : ℕ) :=
  profile (Set.univ : Set (I × (P → Fin (k+1)))) fun ij =>
    F.value (ij.1, point k ij.2)

/-- The draw budget can depend on the actual observations. -/
def Fit.bounded (F : Fit P I Q Ω Y) (D : Ω → ℕ) :=
  ∀ data i q, (F.table.candidate i q (F.observe q data)).budget ≤ D data

def Fit.lower (F : Fit P I Q Ω Y) (D : Ω → ℕ) (k : ℕ) (data : Ω) : ℝ :=
  fraction k ^ D data * F.grid k data

end
end NetworkFit
