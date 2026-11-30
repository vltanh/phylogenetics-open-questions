import GoodForest.StarProfiles

namespace GoodForest
open SimpleGraph

variable {V I : Type*} [DecidableEq I]

theorem reachable_map_steps {W Z : Type*} {J : SimpleGraph W} {K : SimpleGraph Z}
    (f : W → Z) (hf : ∀ ⦃u v⦄, J.Adj u v → K.Reachable (f u) (f v))
    {u v : W} (huv : J.Reachable u v) : K.Reachable (f u) (f v) := by
  obtain ⟨p⟩ := huv
  induction p with
  | nil => exact Reachable.rfl
  | cons h p ih => exact (hf h).trans ih

/-- Exact binary marked-vertex reduction, including parallel links and within-core links. -/
theorem binary_connectivity_iff (H : SimpleGraph V) (a b : I → V) (B : Finset I) :
    ((binaryDisplay H a b).induce (binaryCore B)).Connected ↔
      (linkGraph H a b B).Connected := by
  classical
  let D := (binaryDisplay H a b).induce (binaryCore B)
  let K := linkGraph H a b B
  let lift : V → binaryCore (V := V) B := fun v => ⟨Sum.inl v, by trivial⟩
  let proj : binaryCore (V := V) B → V := fun v =>
    match v.val with | .inl x => x | .inr i => a i
  have markLink : ∀ i ∈ B, K.Reachable (a i) (b i) := by
    intro i hi
    by_cases he : a i = b i
    · rw [he]; exact Reachable.rfl
    · exact (show K.Adj (a i) (b i) from Or.inr ⟨he, i, hi, Or.inl ⟨rfl, rfl⟩⟩).reachable
  have projectStep : ∀ ⦃u v⦄, D.Adj u v → K.Reachable (proj u) (proj v) := by
    rintro ⟨u, hu⟩ ⟨v, hv⟩ huv
    cases u with
    | inl x =>
      cases v with
      | inl y => exact (show K.Adj x y from Or.inl huv).reachable
      | inr i =>
        rcases huv with h | h
        · subst x; exact Reachable.rfl
        · subst x; exact (markLink i hv).symm
    | inr i =>
      cases v with
      | inl y =>
        rcases huv with h | h
        · subst y; exact Reachable.rfl
        · subst y; exact markLink i hu
      | inr j => exact False.elim huv
  have liftStep : ∀ ⦃x y⦄, K.Adj x y → D.Reachable (lift x) (lift y) := by
    intro x y hxy
    rcases hxy with hxy | ⟨_, i, hi, hxy⟩
    · exact (show D.Adj (lift x) (lift y) from hxy).reachable
    · let m : binaryCore (V := V) B := ⟨Sum.inr i, hi⟩
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (show D.Adj (lift (a i)) m from Or.inl rfl).reachable.trans
          (show D.Adj m (lift (b i)) from Or.inr rfl).reachable
      · exact (show D.Adj (lift (b i)) m from Or.inr rfl).reachable.trans
          (show D.Adj m (lift (a i)) from Or.inl rfl).reachable
  have toBase : ∀ v : binaryCore (V := V) B, D.Reachable v (lift (proj v)) := by
    rintro ⟨v, hv⟩
    cases v with
    | inl x => exact Reachable.rfl
    | inr i => exact (show D.Adj ⟨Sum.inr i, hv⟩ (lift (a i)) from Or.inl rfl).reachable
  constructor
  · intro hD
    haveI : Nonempty V := hD.nonempty.map proj
    exact ⟨fun x y => reachable_map_steps proj projectStep (hD (lift x) (lift y))⟩
  · intro hK
    haveI : Nonempty (binaryCore (V := V) B) := hK.nonempty.map lift
    refine ⟨fun u v => ?_⟩
    exact (toBase u).trans ((reachable_map_steps lift liftStep (hK (proj u) (proj v))).trans
      (toBase v).symm)

end GoodForest
