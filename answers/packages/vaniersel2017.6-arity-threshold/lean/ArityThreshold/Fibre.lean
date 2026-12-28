module
public import ArityThreshold.Deck
@[expose] public noncomputable section
namespace ArityThreshold
open scoped Classical
open Finset Relation

theorem candidate_iff {n L : ℕ} (M : Net n) : M ∈ candidates n L ↔ M.size ≤ L := by
  constructor
  · intro h
    obtain ⟨s,hs,g⟩ := mem_biUnion.mp h
    obtain ⟨w,_,rfl⟩ := mem_image.mp g
    exact Nat.lt_succ_iff.mp (mem_range.mp hs)
  intro h
  obtain ⟨s,r,f,E⟩ := M
  let g := (univ : Finset (Fin s × Fin s)).filter fun ab => E ab.1 ab.2
  refine mem_biUnion.mpr ⟨s,mem_range.mpr (Nat.lt_succ_iff.mpr h),
    mem_image.mpr ⟨(r,f,g),mem_univ _,?_⟩⟩
  have e : (fun a b => (a,b) ∈ g) = E := by funext a b; simp [g]
  simp only [e]

theorem fibre_exact {n k : ℕ} (e : Finset (Fin n) → (Fin k ↪ Fin n))
    (T : Finset (Fin n) → Net k) (hk : 2 ≤ k) (kn : k ≤ n)
    (lt : ∀ X ∈ univ.powersetCard k, Function.Injective (T X).leaf) (M : Net n) :
    M ∈ fibre e T ↔ Realizes M e T := by
  refine ⟨fun h => (mem_filter.mp h).2,fun r => mem_filter.mpr ⟨(candidate_iff M).mpr ?_,r⟩⟩
  have d : Deck M T := fun X hx => ⟨e X,r.2.2.2 X hx⟩
  have pos : 0 < (n-2).choose (k-2) := Nat.choose_pos (by omega)
  have le := (Nat.le_div_iff_mul_le pos).mpr (deck_bound M T r.1 d hk kn r.2.1 lt)
  unfold bound
  omega

theorem property_range {n k : ℕ} (e : Finset (Fin n) → (Fin k ↪ Fin n))
    (T : Finset (Fin n) → Net k) (hk : 2 ≤ k) (kn : k ≤ n)
    (lt : ∀ X ∈ univ.powersetCard k, Function.Injective (T X).leaf)
    (f : Net n → ℕ) (v : ℕ) :
    v ∈ (fibre e T).image f ↔ ∃ M, Realizes M e T ∧ f M = v := by
  simp only [mem_image,fibre_exact e T hk kn lt]

end ArityThreshold
