module

public import TypeFourteen.Roles

@[expose] public noncomputable section
namespace TypeFourteenProof
open TypeFourteen


def rel (p : Coords ℝ) (i : Fin 3) := p (Fin.castAdd 6 i)

private lemma cut_positions :
    ∀ (r : Fin 8) (i : Fin 3) (l : Fin 6),
    (cut (choice r) 0 (Fin.natAdd 3 i) 1 2 l = true ↔ choice r i = true ∧ l = 2) ∧
    (cut (choice r) 1 (Fin.natAdd 3 i) 0 2 l = false) ∧
    (cut (choice r) 2 (Fin.natAdd 3 i) 0 1 l = true ↔ choice r i = false ∧ l = 3) := by
  decide +kernel

lemma entry (p : Coords ℝ) (r : Fin 8) (i : Fin 3) :
    contribution p 0 (Fin.natAdd 3 i) 1 2 r =
      (if choice r i then switchMass (rel p) (choice r) else 0)*(1-p 5) ∧
    contribution p 1 (Fin.natAdd 3 i) 0 2 r = 0 ∧
    contribution p 2 (Fin.natAdd 3 i) 0 1 r =
      (if choice r i then 0 else switchMass (rel p) (choice r))*(1-p 6) := by
  simp only [contribution, fun l => (cut_positions r i l).1,
    fun l => (cut_positions r i l).2.1, fun l => (cut_positions r i l).2.2]
  cases he : choice r i <;> simp [switchMass, rel]

set_option maxHeartbeats 800000 in
private lemma marginal (p : Inheritance) (i : Fin 3) :
    (∑ r : Fin 8, if choice r i then switchMass p (choice r) else 0) = p i ∧
    (∑ r : Fin 8, if choice r i then 0 else switchMass p (choice r)) = 1-p i := by
  fin_cases i <;> simp [switchMass,Fin.sum_univ_succ,Fin.prod_univ_succ,choice,
    Nat.testBit] <;> constructor <;> ring

theorem true_point (p : Coords ℝ) (i : Fin 3) :
    testPoint p (0,1,2) (Fin.natAdd 3 i) =
      (p (Fin.castAdd 6 i)*(1-p 5),(1-p (Fin.castAdd 6 i))*(1-p 6)) := by
  simp only [testPoint, signal, fun r => (entry p r i).1,
    fun r => (entry p r i).2.1, fun r => (entry p r i).2.2, Finset.sum_const_zero,
    sub_zero, ← Finset.sum_mul, (marginal (rel p) i).1, (marginal (rel p) i).2]
  rfl

theorem true_assignment (p : Coords ℝ) : testArea p standard = 0 := by
  have h (i : Fin 3) := true_point p i
  let a := p (Fin.castAdd 6 (0 : Fin 3))
  let b := p (Fin.castAdd 6 (1 : Fin 3))
  let c := p (Fin.castAdd 6 (2 : Fin 3))
  have ha : testPoint p (0,1,2) 3 = (a*(1-p 5),(1-a)*(1-p 6)) := h 0
  have hb : testPoint p (0,1,2) 4 = (b*(1-p 5),(1-b)*(1-p 6)) := h 1
  have hc : testPoint p (0,1,2) 5 = (c*(1-p 5),(1-c)*(1-p 6)) := h 2
  simp only [testArea,standard,ha,hb,hc]
  ring

theorem role_recovery (p : Coords ℝ) (hp : certified p) (t : Assignment) (ht : t ∈ candidates) :
    testArea p t = 0 ↔ t = standard := by
  constructor
  · intro h
    exact by_contra fun hn => hp t ht hn h
  · rintro rfl
    exact true_assignment p

end TypeFourteenProof
