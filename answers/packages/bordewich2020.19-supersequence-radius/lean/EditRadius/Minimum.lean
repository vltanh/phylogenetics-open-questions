module

public import EditRadius.Densities
public import EditRadius.Scripts

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem trace_spec {W X : Word} {A : Finset ℕ} (h : inside A X) :
    optimumScript W X A (shortTrace W A X) := by
  have ex : ∃ s, optimumScript W X A s := by
    simpa only [optimumScript, Nat.zero_add] using legal_complete W X 0 A h
  rw [shortTrace, dite_eq_left ex]
  exact ex.choose_spec

theorem minimum_exists {I : Type} [Fintype I] (T : I → Word) (A : Finset ℕ)
    (ha : A.Nonempty) (insideT : ∀ i, inside A (T i)) :
    ∃ X, inside A X ∧ minimumSum T X := by
  let cost (X : Word) := ∑ i, lev (T i) X
  obtain ⟨X, best⟩ := Nat.sInf_mem (Set.range_nonempty cost)
  obtain ⟨a, ha⟩ := ha
  let f := fun c => if c ∈ A then c else a
  have fix (i : I) : (T i).map f = T i := by
    calc
      (T i).map f = (T i).map id := List.map_congr_left fun c hc => ite_eq_left (insideT i c hc)
      _ = T i := List.map_id _
  refine ⟨X.map f, ?_, fun Y => ?_⟩
  · intro c hc
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hc
    by_cases hb : b ∈ A <;> simp [f, hb, ha]
  · have opt : cost X ≤ cost Y := best.trans_le (Nat.sInf_le (Set.mem_range_self Y))
    refine le_trans (sum_le_sum fun i _ => ?_) opt
    simpa only [fix] using lev_map f (T i) X

theorem min_bound {I : Type} [Fintype I] [Nonempty I] {T : I → Word} {X : Word} {d : ℕ}
    (opt : minimumSum T X) (diam : ∀ i j, lev (T i) (T j) ≤ d) :
    ∀ i, lev (T i) X ≤ 2*d := by
  have symm (Y : Word) : ∑ i, lev Y (T i) = ∑ i, lev (T i) Y :=
    sum_congr rfl fun _ _ => lev_symm ..
  intro i
  rw [lev_symm]
  refine diameter_bound T d diam X (fun Y => ?_) i
  rw [symm, symm]
  exact opt Y

end EditRadius
