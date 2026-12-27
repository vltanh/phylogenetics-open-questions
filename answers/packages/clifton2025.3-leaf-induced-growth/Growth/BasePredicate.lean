module
public import Growth.Data
@[expose] public section
namespace LeafGrowth

/-- Three sufficient tests, ordered from inexpensive counts to the exact score. -/
def BaseCases (x y : Profile) : Prop :=
  let n := x.n + y.n
  n ≤ 9 ∨
    (49^2 * ((x.d.card+1)*(y.d.card+1)))^10 ≤ (32^2)^10 * 65^n ∨
    (49^2 * ((merge x.d y.d).card+1))^10 ≤ (32^2)^10 * 65^n ∨
    ∀ r ∈ rows, (49*score (coeff r) (merge x.d y.d))^10 ≤ (32*2080)^10 * 65^(r.exp+n)

instance (x y) : Decidable (BaseCases x y) := by unfold BaseCases; infer_instance

end LeafGrowth
