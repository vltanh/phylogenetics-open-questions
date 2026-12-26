module
public import Growth.Residual6
import Mathlib.Tactic
/-! Exhaust the residual pairs of exceptional branches. -/
@[expose] public section
namespace LeafGrowth
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

theorem residual : ∀ x ∈ exceptional, ∀ y ∈ exceptional,
    x.n ≤ y.n → BaseCases x y := by
  change ∀ x ∈ [small[0], small[1], small[2], small[3], small[4], small[5], small[6], small[7], small[9], small[10], small[11], small[12], small[13], small[16], small[17], small[18], small[19], small[21], small[22], small[32], small[33], small[38], small[43], small[44], small[61], small[84]], _
  simp only [List.forall_mem_cons]
  exact ⟨residual0, residual1, residual2, residual3, residual4, residual5, residual6, residual7, residual9, residual10, residual11, residual12, residual13,
    residual16, residual17, residual18, residual19, residual21, residual22, residual32, residual33, residual38, residual43, residual44, residual61, residual84, by simp⟩

theorem base_valid (x y : Tree) (hx : profile x ∈ small) (hy : profile y ∈ small)
    (hn : 10 ≤ leaves x+leaves y) (r : Row) (hr : r ∈ rows) :
    Valid r (leaves x+leaves y) (merge (deck x) (deck y)) := by
  rcases classified _ hx with ex | okx
  · rcases classified _ hy with ey | oky
    · rcases le_total (leaves x) (leaves y) with h|h
      · exact valid_cases (x:=profile x) (y:=profile y) hr hn (residual _ ex _ ey h)
      · rw [merge_comm, Nat.add_comm]
        exact valid_cases (x:=profile y) (y:=profile x) hr
          (by change 10 ≤ leaves y+leaves x; omega) (residual _ ey _ ex h)
    · exact valid_attach x y hx (small_valid oky) r hr
  · rw [merge_comm, Nat.add_comm]
    exact valid_attach y x hy (small_valid okx) r hr
end LeafGrowth
