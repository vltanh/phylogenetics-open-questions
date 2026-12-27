module
public import WeightedLoss.Network
public import WeightedLoss.Assignment

@[expose] public section
namespace WeightedLoss

lemma preimage_assign (h : Host) (i : ℕ) (b : Bool) (k : Host) (e : Subhost (h.assign i b) k) :
    ∃ j, Subhost h j ∧ j.assign i b = k := by
  induction h with
  | leaf x =>
    simp only [Host.assign] at e
    cases e
    exact ⟨_,.here _,rfl⟩
  | unary h ih =>
    rw [Host.assign] at e
    cases e with
    | here => exact ⟨_,.here _,rfl⟩
    | unary m =>
      obtain ⟨j,u,v⟩ := ih m
      exact ⟨j,.unary u,v⟩
  | branch t l r ih jh =>
    have a (he : Subhost (l.assign i b) k) :
        ∃ j, Subhost (.branch t l r) j ∧ j.assign i b = k := by
      obtain ⟨j,u,v⟩ := ih he
      exact ⟨j,.left u,v⟩
    have d (he : Subhost (r.assign i b) k) :
        ∃ j, Subhost (.branch t l r) j ∧ j.assign i b = k := by
      obtain ⟨j,u,v⟩ := jh he
      exact ⟨j,.right u,v⟩
    have c (t' : Tag) (hk : (Host.branch t l r).assign i b =
        .branch t' (l.assign i b) (r.assign i b)) :
        ∃ j, Subhost (.branch t l r) j ∧ j.assign i b = k := by
      rw [hk] at e
      cases e with
      | here => exact ⟨_,.here _,hk⟩
      | left e => exact a e
      | right e => exact d e
    cases t with
    | solid => exact c .solid rfl
    | optionalLeft x =>
      by_cases h : x.1 = i
      · by_cases hb : b = x.2
        · exact c .solid (by simp [Host.assign,Tag.resolve,h,hb])
        · exact d (by simpa [Host.assign,Tag.resolve,h,hb] using e)
      · exact c (.optionalLeft x) (by simp [Host.assign,Tag.resolve,h])
    | optionalRight x =>
      by_cases h : x.1 = i
      · by_cases hb : b = x.2
        · exact c .solid (by simp [Host.assign,Tag.resolve,h,hb])
        · exact a (by simpa [Host.assign,Tag.resolve,h,hb] using e)
      · exact c (.optionalRight x) (by simp [Host.assign,Tag.resolve,h])

lemma assign_path {h k : Host} {xs : List Literal} (p : Access h k xs)
    (θ : Switching) (i : ℕ) (b : Bool) (e : Satisfied (Function.update θ i b) xs) :
    ∃ ys, Access (h.assign i b) (k.assign i b) ys ∧ Satisfied θ ys := by
  induction p with
  | here => exact ⟨_,.here _,satisfied_nil _⟩
  | unary _ ih =>
    obtain ⟨_,u,v⟩ := ih e
    exact ⟨_,.unary u,v⟩
  | @left l r k zs t _ ih =>
    obtain ⟨a,c⟩ := (satisfied_append ..).mp e
    obtain ⟨ys,u,v⟩ := ih a
    rw [Host.assign]
    cases t with
    | solid => exact ⟨_,.left u,by simp [Tag.directLeft,v]⟩
    | optionalLeft x =>
      by_cases he : x.1 = i
      · have hb : b = x.2 := by simpa [Tag.directLeft,he] using c
        simp only [Tag.resolve,ite_eq_left he,ite_eq_left hb]
        exact ⟨_,.left u,by simp [Tag.directLeft,v]⟩
      · simp only [Tag.resolve,ite_eq_right he]
        exact ⟨_,.left u,by simpa [Tag.directLeft,he,v] using c⟩
    | optionalRight x =>
      simp only [Tag.resolve]
      split_ifs
      · exact ⟨_,.left u,by simp [Tag.directLeft,v]⟩
      · exact ⟨_,u,v⟩
      · exact ⟨_,.left u,by simp [Tag.directLeft,v]⟩
  | @right l r k zs t _ ih =>
    obtain ⟨a,c⟩ := (satisfied_append ..).mp e
    obtain ⟨ys,u,v⟩ := ih a
    rw [Host.assign]
    cases t with
    | solid => exact ⟨_,.right u,by simp [Tag.directRight,v]⟩
    | optionalRight x =>
      by_cases he : x.1 = i
      · have hb : b = x.2 := by simpa [Tag.directRight,he] using c
        simp only [Tag.resolve,ite_eq_left he,ite_eq_left hb]
        exact ⟨_,.right u,by simp [Tag.directRight,v]⟩
      · simp only [Tag.resolve,ite_eq_right he]
        exact ⟨_,.right u,by simpa [Tag.directRight,he,v] using c⟩
    | optionalLeft x =>
      simp only [Tag.resolve]
      split_ifs
      · exact ⟨_,.right u,by simp [Tag.directRight,v]⟩
      · exact ⟨_,u,v⟩
      · exact ⟨_,.right u,by simp [Tag.directRight,v]⟩

theorem assign_covered {h : Host} (hc : Covered h) (i : ℕ) (b : Bool) :
    Covered (h.assign i b) := by
  intro k p θ
  obtain ⟨j,q,rfl⟩ := preimage_assign h i b k p
  obtain ⟨_,u,v⟩ := hc j q (Function.update θ i b)
  exact assign_path u θ i b v

end WeightedLoss
