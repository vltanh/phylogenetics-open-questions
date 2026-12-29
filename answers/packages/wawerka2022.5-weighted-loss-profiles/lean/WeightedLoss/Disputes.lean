module
public import WeightedLoss.Survival

set_option maxHeartbeats 600000
@[expose] public section
namespace WeightedLoss

theorem consistent_iff (xs : List Literal) :
    (∀ i, ¬ Dispute xs i) ↔ ∃ θ, Satisfied θ xs := by
  constructor
  · intro h
    refine ⟨fun i => decide ((i,true) ∈ xs), ?_⟩
    rintro ⟨i,b⟩ e
    cases b
    · exact decide_eq_false (fun p => h i ⟨p,e⟩)
    · exact decide_eq_true e
  · rintro ⟨θ,h⟩ i ⟨u,v⟩
    exact (by decide : true ≠ false) ((h (i,true) u).symm.trans (h (i,false) v))

lemma tag_req (t : Tag) (x : Literal)
    (h : x ∈ t.leftReq ∨ x ∈ t.rightReq ∨ x ∈ t.directLeft ∨ x ∈ t.directRight ∨ x ∈ t.keepReq) :
    x.1 ∈ t.vars := by
  cases t <;> simp [Tag.leftReq,Tag.rightReq,Tag.directLeft,Tag.directRight,Tag.keepReq,
    Tag.vars,Literal.neg] at * <;> grind

lemma occurrence {g : Gene} {h : Host} (a : At g h) (x : Literal) :
    x ∈ a.requirements → x.1 ∈ h.vars := by
  induction a using At.rec (motive_2 := fun _ k a => x ∈ a.requirements → x.1 ∈ k.vars)
  all_goals
    simp only [At.requirements,Down.requirements,List.mem_append,Host.vars,Finset.mem_union] at *
    grind [tag_req]

lemma access_vars {k h : Host} {ys : List Literal} (a : Access h k ys) (x : Literal)
    (e : x ∈ ys ∨ x.1 ∈ k.vars) : x.1 ∈ h.vars := by
  induction a with
  | here => simpa using e
  | unary _ ih => exact ih e
  | left _ ih | right _ ih =>
    simp only [Host.vars,Finset.mem_union,List.mem_append] at *
    grind [tag_req]

theorem dispute_active {g : Gene} {h : Host} {i : ℕ} (e : SplitAt g h i) : i ∈ h.vars := by
  obtain ⟨s,_,xs,⟨k,ys,a,b,_,rfl⟩,u,_⟩ := e
  apply access_vars a (i,true)
  exact (List.mem_append.mp u).imp_right (occurrence b _)

theorem pivot_exists {g : Gene} {h : Host} (e : ¬ Ready g h) : ∃ i, SplitAt g h i := by
  unfold Ready at e
  push Not at e
  obtain ⟨s,p,hp⟩ := e
  obtain ⟨k,d,b,m⟩ := p.1
  obtain ⟨ys,a⟩ := accessible d
  have hxs : Supports g h s (ys ++ b.requirements) := ⟨k,ys,a,b,m,rfl⟩
  obtain ⟨i,hi⟩ := hp _ hxs
  exact ⟨i,s,p,_,hxs,hi⟩

end WeightedLoss
