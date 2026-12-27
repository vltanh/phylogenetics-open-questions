module
public import CladeTriplets.Arithmetic
public section
namespace CladeTriplets
open Finset
open scoped Classical
theorem reverseScan.spec {n : ℕ} {T : Tree n} {C : Fin n → Clade n}
    (p : reverseScan T C) : scan (reverseTree T) true C := by
  obtain ⟨S,h,q⟩ := p
  have e : S = reverseTree T := by
    have v : S.nodes = (reverseTree T).nodes := h
    exact (show ∀ A B : Tree n, A.nodes = B.nodes → A = B by
      rintro ⟨a,_⟩ ⟨b,_⟩
      simp) _ _ v
  exact e ▸ q

theorem reverse_scan_exists {n : ℕ} (T : Tree n) :
    ∃ C : Fin n → Clade n, reverseScan T C := by
  obtain ⟨C,h⟩ := scan_exists (reverseTree T) true
  exact ⟨C,reverseTree T,rfl,h⟩
end CladeTriplets
