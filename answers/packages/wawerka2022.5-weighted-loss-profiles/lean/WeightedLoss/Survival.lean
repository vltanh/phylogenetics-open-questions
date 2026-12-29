module
public import WeightedLoss.SearchDefs
public import WeightedLoss.Lifting

@[expose] public section
namespace WeightedLoss

lemma accessible {h k : Host} (e : Subhost h k) : ∃ xs, Access h k xs := by
  induction e with
  | here j => exact ⟨_,.here j⟩
  | unary _ ih => obtain ⟨_,p⟩ := ih; exact ⟨_,.unary p⟩
  | left _ ih => obtain ⟨_,p⟩ := ih; exact ⟨_,.left p⟩
  | right _ ih => obtain ⟨_,p⟩ := ih; exact ⟨_,.right p⟩

theorem access_survives {h k : Host} {xs : List Literal} (p : Access h k xs)
    (θ : Switching) (e : Satisfied θ xs) : Subhost (h.prune θ) (k.prune θ) := by
  induction p with
  | here => exact .here _
  | unary _ ih => exact ih e
  | @left l r k zs t _ ih =>
    obtain ⟨a,b⟩ := (satisfied_append ..).mp e
    specialize ih a
    cases t with
    | solid => exact .left ih
    | optionalLeft x =>
      rw [Host.prune,ite_eq_left (show θ x.1 = x.2 by simpa [Tag.directLeft] using b)]
      exact .left ih
    | optionalRight x =>
      rw [Host.prune]
      split
      · exact .left ih
      · exact ih
  | @right l r k zs t _ ih =>
    obtain ⟨a,b⟩ := (satisfied_append ..).mp e
    specialize ih a
    cases t with
    | solid => exact .right ih
    | optionalRight x =>
      rw [Host.prune,ite_eq_left (show θ x.1 = x.2 by simpa [Tag.directRight] using b)]
      exact .right ih
    | optionalLeft x =>
      rw [Host.prune]
      split
      · exact .right ih
      · exact ih

lemma preimage_subhost (h : Host) (θ : Switching) (k : Host) (e : Subhost (h.prune θ) k) :
    ∃ j, Subhost h j ∧ j.prune θ = k := by
  induction h with
  | leaf x =>
    simp only [Host.prune] at e
    cases e
    exact ⟨_,.here _,rfl⟩
  | unary h ih =>
    obtain ⟨j,u,v⟩ := ih e
    exact ⟨j,.unary u,v⟩
  | branch t l r ih jh =>
    have a (he : Subhost (l.prune θ) k) : ∃ j, Subhost (.branch t l r) j ∧ j.prune θ = k := by
      obtain ⟨j,u,v⟩ := ih he
      exact ⟨j,.left u,v⟩
    have b (he : Subhost (r.prune θ) k) : ∃ j, Subhost (.branch t l r) j ∧ j.prune θ = k := by
      obtain ⟨j,u,v⟩ := jh he
      exact ⟨j,.right u,v⟩
    have c (hk : (Host.branch t l r).prune θ = .branch .solid (l.prune θ) (r.prune θ)) :
        ∃ j, Subhost (.branch t l r) j ∧ j.prune θ = k := by
      rw [hk] at e
      cases e with
      | here => exact ⟨_,.here _,hk⟩
      | left e => exact a e
      | right e => exact b e
    cases t with
    | solid => exact c rfl
    | optionalLeft x =>
      by_cases h : θ x.1 = x.2
      · exact c (by simp [Host.prune,h])
      · exact b (by simpa [Host.prune,h] using e)
    | optionalRight x =>
      by_cases h : θ x.1 = x.2
      · exact c (by simp [Host.prune,h])
      · exact a (by simpa [Host.prune,h] using e)

theorem displayed_bound {g : Gene} {h : Host} {s : Score} (hs : s ∈ displayed g h) :
    ∃ q ∈ relaxed g h, SameDupLeLoss q s := by
  obtain ⟨θ,k,e,a,rfl⟩ := hs
  obtain ⟨j,u,rfl⟩ := preimage_subhost h θ k e
  obtain ⟨i,p,b,v⟩ := switching_lower_bound θ a
  exact ⟨_,⟨i,u.trans p,b,rfl⟩,v⟩

theorem supports_realized {g : Gene} {h : Host} {s : Score} {xs : List Literal}
    (a : Supports g h s xs) (θ : Switching) (e : Satisfied θ xs) :
    s ∈ relaxed g (h.prune θ) := by
  obtain ⟨k,ys,u,b,rfl,rfl⟩ := a
  obtain ⟨v,w⟩ := (satisfied_append ..).mp e
  obtain ⟨c,he⟩ := regular_at b w
  exact ⟨_,access_survives u θ v,c,he⟩

end WeightedLoss
