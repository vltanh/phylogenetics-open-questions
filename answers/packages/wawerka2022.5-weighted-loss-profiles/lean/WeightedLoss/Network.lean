module
public import WeightedLoss.NetworkDefs
public import WeightedLoss.Survival

@[expose] public section
namespace WeightedLoss

lemma append_access {h k j : Host} {xs ys : List Literal} (u : Access h k xs) (v : Access k j ys) :
    Access h j (ys ++ xs) := by
  induction u with
  | here => simpa using v
  | unary _ ih => exact .unary (ih v)
  | left _ ih => rw [← List.append_assoc]; exact .left (ih v)
  | right _ ih => rw [← List.append_assoc]; exact .right (ih v)

lemma origin {V : Type*} (d : Network V) (h k : Host) (e : Subhost h k)
    (v : V) (he : d.unfolding v = h) : ∃ w, d.unfolding w = k := by
  induction e generalizing v with
  | here => exact ⟨v,he⟩
  | unary _ ih =>
    rw [Network.unfolding] at he
    split at he <;> cases he
    exact ih _ rfl
  | left _ ih | right _ ih =>
    rw [Network.unfolding] at he
    split at he <;> cases he
    exact ih _ rfl

lemma incoming_path {V : Type*} (d : Network V) (v : V) (θ : Switching) :
    ∃ xs, Access (d.unfolding d.root) (d.unfolding v) xs ∧ Satisfied θ xs := by
  by_cases e : v = d.root
  · subst v; exact ⟨_,.here _,satisfied_nil _⟩
  obtain ⟨u,p⟩ := d.incoming v e θ
  have lt : d.rank v < d.rank u := by
    have ho := d.ordered u
    cases h : d.node u <;> simp only [h,Node.retains,Node.below] at p ho <;> grind
  obtain ⟨xs,pp,ss⟩ := incoming_path d u θ
  have seg : ∃ ys, Access (d.unfolding u) (d.unfolding v) ys ∧ Satisfied θ ys := by
    rw [Network.unfolding]
    cases h : d.node u with
    | leaf => simp [h,Node.retains] at p
    | unary w =>
      have hv : v = w := by simpa only [h,Node.retains] using p
      subst w; exact ⟨_,.unary (.here _),satisfied_nil _⟩
    | fork t l r =>
      rw [h,Node.retains] at p
      rcases p with ⟨rfl,q⟩|⟨rfl,q⟩
      · exact ⟨_,.left (.here _),q⟩
      · exact ⟨_,.right (.here _),q⟩
  obtain ⟨ys,yy,sy⟩ := seg
  exact ⟨_,append_access pp yy,(satisfied_append ..).mpr ⟨sy,ss⟩⟩
termination_by d.rank d.root - d.rank v
decreasing_by have hb := d.bounded u; omega

theorem network_covered {V : Type*} (d : Network V) : Covered (d.unfolding d.root) := by
  intro k e θ
  obtain ⟨v,rfl⟩ := origin d _ _ e d.root rfl
  exact incoming_path d v θ

end WeightedLoss
