module

public import Mathlib.Tactic
public import Mathlib.Logic.Equiv.Sum

@[expose] public section

namespace SymmetryCounting

/-- Directed graph automorphisms preserving vertex colors and fixed vertices. -/
def DirectedAut {V : Type*} (arc : V → V → Prop) (color : V → ℕ) (pin : V → Prop) :=
  {f : Equiv.Perm V // (∀ u v, arc (f u) (f v) ↔ arc u v) ∧
    (∀ v, color (f v) = color v) ∧ (∀ v, pin v → f v = v)}

namespace Pieces

variable {V I : Type*} (B : V → I) (arc : V → V → Prop) (color : V → ℕ) (pin : V → Prop)

abbrev Fiber (i : I) := {v : V // B v = i}

abbrev Local (i : I) := DirectedAut (fun u v : Fiber B i => arc u.val v.val)
  (fun v => color v.val) (fun v => pin v.val)

variable {B arc color pin}

def restrict (f : DirectedAut arc color pin) (fixed : ∀ v, B (f.val v) = B v) (i : I) :
    Local B arc color pin i :=
  ⟨f.val.subtypeEquiv (p := fun v => B v = i) (fun v => by simp [fixed v]),
    fun u v => f.property.1 _ _, fun v => f.property.2.1 _,
    fun v h => Subtype.ext (f.property.2.2 _ h)⟩

def gluePerm (g : ∀ i, Local B arc color pin i) : Equiv.Perm V :=
  (Equiv.sigmaFiberEquiv B).permCongr (Equiv.sigmaCongrRight fun i => (g i).val)

theorem glue_at (g : ∀ i, Local B arc color pin i) {i : I} (v : Fiber B i) :
    gluePerm g v.val = ((g i).val v).val := by
  rcases v with ⟨v, rfl⟩
  rfl

theorem glue_index (g : ∀ i, Local B arc color pin i) (v : V) :
    B (gluePerm g v) = B v := ((g (B v)).val ⟨v, rfl⟩).property

theorem glue_fixed (g : ∀ i, Local B arc color pin i) (v : V) (hv : pin v) :
    gluePerm g v = v := congrArg Subtype.val ((g (B v)).property.2.2 ⟨v, rfl⟩ hv)

/-- Cross-component arcs can be checked locally because both endpoints are pinned. -/
def glue (cross : ∀ u v, arc u v → B u ≠ B v → pin u ∧ pin v)
    (g : ∀ i, Local B arc color pin i) : DirectedAut arc color pin := by
  refine ⟨gluePerm g, fun u v => ?_, fun v => (g (B v)).property.2.1 ⟨v, rfl⟩, glue_fixed g⟩
  by_cases huv : B u = B v
  · let x : Fiber B (B v) := ⟨u, huv⟩
    let y : Fiber B (B v) := ⟨v, rfl⟩
    simpa only [← glue_at g x, ← glue_at g y] using (g (B v)).property.1 x y
  · constructor
    · intro edge
      obtain ⟨hu, hv⟩ := cross _ _ edge (by simpa only [glue_index] using huv)
      have eu := (gluePerm g).injective (glue_fixed g _ hu)
      have ev := (gluePerm g).injective (glue_fixed g _ hv)
      rwa [eu, ev] at edge
    · intro edge
      obtain ⟨hu, hv⟩ := cross _ _ edge huv
      rwa [glue_fixed g _ hu, glue_fixed g _ hv]

/-- A unique crossing arc between two fixed components has fixed endpoints. -/
theorem unique_crossing_fixed (f : DirectedAut arc color pin)
    (fixed : ∀ v, B (f.val v) = B v) {u v : V} (edge : arc u v)
    (unique : ∀ x y, arc x y → B x = B u → B y = B v → x = u ∧ y = v) :
    f.val u = u ∧ f.val v = v :=
  unique _ _ ((f.property.1 u v).mpr edge) (fixed u) (fixed v)

/-- Adding individually fixed ports to the pin set preserves the group order. -/
def addPins (ports : V → Prop)
    (forced : ∀ f : DirectedAut arc color pin, ∀ v, ports v → f.val v = v) :
    DirectedAut arc color pin ≃ DirectedAut arc color (fun v => pin v ∨ ports v) where
  toFun f := ⟨f.val, f.property.1, f.property.2.1,
    fun v h => h.elim (f.property.2.2 v) (forced f v)⟩
  invFun f := ⟨f.val, f.property.1, f.property.2.1, fun v h => f.property.2.2 v (.inl h)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The explicit restriction/gluing bijection for a fixed partition. -/
def productEquiv (fixed : ∀ f : DirectedAut arc color pin, ∀ v, B (f.val v) = B v)
    (cross : ∀ u v, arc u v → B u ≠ B v → pin u ∧ pin v) :
    DirectedAut arc color pin ≃ (∀ i, Local B arc color pin i) where
  toFun f := restrict f (fixed f)
  invFun := glue cross
  left_inv f := by apply Subtype.ext; ext v; rfl
  right_inv g := by
    funext i
    apply Subtype.ext
    ext v
    exact glue_at g v

theorem count_product [Fintype I] [Finite V]
    (fixed : ∀ f : DirectedAut arc color pin, ∀ v, B (f.val v) = B v)
    (cross : ∀ u v, arc u v → B u ≠ B v → pin u ∧ pin v) :
    Nat.card (DirectedAut arc color pin) = ∏ i, Nat.card (Local B arc color pin i) := by
  classical
  rw [Nat.card_congr (productEquiv fixed cross), Nat.card_pi]

end Pieces
end SymmetryCounting
