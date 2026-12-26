module

public import LengthPriors

@[expose] public section

namespace LengthPriors

/-- Length-bin assignments. Relabelling the arcs precomposes the assignment
with the inverse arc permutation. -/
@[ext] structure GridAssignment (E : Type*) (q : ℕ) where
  color : E → Fin q

instance {E : Type*} [Finite E] {q : ℕ} : Finite (GridAssignment E q) :=
  Finite.of_injective GridAssignment.color (fun _ _ => GridAssignment.ext)

instance {G E : Type*} [Group G] [MulAction G E] {q : ℕ} :
    MulAction G (GridAssignment E q) where
  smul g x := ⟨fun e => x.color (g⁻¹ • e)⟩
  one_smul x := by
    apply GridAssignment.ext
    funext e
    change x.color ((1 : G)⁻¹ • e) = x.color e
    simp
  mul_smul g h x := by
    apply GridAssignment.ext
    funext e
    change x.color ((g*h)⁻¹ • e) = x.color (h⁻¹ • (g⁻¹ • e))
    simp [mul_smul]

variable {G E : Type*} [Group G] [MulAction G E]

private def fixedGridEquiv (q : ℕ) (g : G) :
    MulAction.fixedBy (GridAssignment E q) g ≃
    {x : E → Fin q // ∀ e, x ((arcPerm (E := E) g) e) = x e} where
  toFun x := ⟨x.val.color, fun e => by
    have eq := congrArg (fun z : GridAssignment E q => z.color (g • e)) x.property
    change x.val.color (g⁻¹ • (g • e)) = x.val.color (g • e) at eq
    change x.val.color (g • e) = x.val.color e
    simpa using eq.symm⟩
  invFun x := ⟨⟨x.val⟩, by
    apply GridAssignment.ext
    funext e
    have eq := x.property (g⁻¹ • e)
    change x.val (g⁻¹ • e) = x.val e
    change x.val (g • (g⁻¹ • e)) = x.val (g⁻¹ • e) at eq
    simpa using eq.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Burnside on the actual quotient of q-bin branch assignments, with every
fixed-point term evaluated from its arc-cycle defect. This version is valid
at q = 0 and for nonfaithful actions as well. -/
theorem grid_orbit_formula [Fintype G] [Fintype E] [DecidableEq E] (q : ℕ) :
    Nat.card (MulAction.orbitRel.Quotient G (GridAssignment E q)) * Fintype.card G =
      ∑ g : G, q ^ (Fintype.card E - defect (arcPerm (E := E) g)) := by
  classical
  let : Fintype (MulAction.orbitRel.Quotient G (GridAssignment E q)) := Fintype.ofFinite _
  let (g : G) : Fintype (MulAction.fixedBy (GridAssignment E q) g) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, ← MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group]
  apply Finset.sum_congr rfl
  intro g _
  rw [← Nat.card_eq_fintype_card, Nat.card_congr (fixedGridEquiv (E := E) q g),
    grid_fixed_card]

end LengthPriors
