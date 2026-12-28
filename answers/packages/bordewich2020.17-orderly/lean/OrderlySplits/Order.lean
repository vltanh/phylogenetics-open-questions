module
public import OrderlySplits.Nested
@[expose] public noncomputable section
namespace OrderlySplits
open scoped Classical
open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]
  {F : System α} {A B C D S T U : Finset α} {x y z : α}

omit [DecidableEq α] in
theorem orderBy {β : Type*} [LinearOrder β] (f : α → β) (i : Function.Injective f) :
    ∃ p : α ≃ Fin (Fintype.card α), ∀ a b, p a ≤ p b ↔ f a ≤ f b := by
  let := LinearOrder.lift' f i
  let e := (Fintype.orderIsoFinOfCardEq α rfl).symm
  exact ⟨e.toEquiv,fun _ _ => e.le_iff_le⟩

theorem basis.finest (b : basis F) (a : Anchors F x y) {u v : α} (n : u ≠ v) :
    ∃ S, Sep F x y S ∧ ¬(u ∈ S ↔ v ∈ S) := by
  have f : Sep F x y {x} := ⟨a.tip,by simp,by simp [a.ne.symm]⟩
  have g := (show Sep F y x {y} from ⟨a.endTip,by simp,by simp [a.ne]⟩).flip
  by_cases h : u = x ∨ v = x
  · exact ⟨_,f,by simp only [mem_singleton];grind⟩
  by_cases w : u = y ∨ v = y
  · exact ⟨_,g,by simp only [mem_compl,mem_singleton];grind⟩
  obtain ⟨R,r,l,k⟩ := b.separate a.ne n (by grind) (by grind) (by grind)
  have m : hasSide F R := .inl r
  by_cases j : x ∈ R
  · exact ⟨_,⟨m,j,by tauto⟩,k⟩
  exact ⟨_,⟨m.other,mem_compl.mpr j,by rw [mem_compl];tauto⟩,by rw [mem_compl,mem_compl];tauto⟩

def before (F : System α) (x y u : α) :=
  (univ : System α).filter fun S => Sep F x y S ∧ u ∉ S

theorem Anchors.earlier (a : Anchors F x y) (s : Sep F x y S) {u v : α}
    (i : u ∈ S) (j : v ∉ S) : (before F x y u).card < (before F x y v).card := by
  apply card_lt_card
  rw [ssubset_def]
  constructor
  · intro T h
    obtain ⟨w,t,k⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨w,t,?_⟩
    rcases a.nested s t with g|g
    · exact (k (g i)).elim
    exact fun v => j (g v)
  intro h
  exact (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ _,s,j⟩))).2.2 i

theorem basis.prefix (b : basis F) (a : Anchors F x y) :
    ∃ p : α ≃ Fin (Fintype.card α), ∀ u v, p u ≤ p v ↔
    ∀ ⦃S⦄, Sep F x y S → v ∈ S → u ∈ S := by
  let f := fun u => (before F x y u).card
  have h : Function.Injective f := by
    intro u v e
    by_contra n
    obtain ⟨S,s,w⟩ := b.finest a n
    by_cases r : u ∈ S
    · exact (a.earlier s r (by tauto : v ∉ S)).ne e
    exact (a.earlier s (show v ∈ S by tauto) r).ne e.symm
  obtain ⟨p,c⟩ := orderBy f h
  refine ⟨p,fun u v => ?_⟩
  rw [c]
  constructor
  · intro i S s j
    by_contra n
    exact (a.earlier s j n).not_ge i
  intro i
  apply card_le_card
  intro S t
  obtain ⟨w,s,j⟩ := mem_filter.mp t
  exact mem_filter.mpr ⟨w,s,fun k => j (i s k)⟩

theorem basis.circular_of_closed (b : basis F) (o : Closed F) (l : 5 ≤ Fintype.card α) :
    circular F := by
  obtain ⟨x,y,a⟩ := b.both o l
  obtain ⟨p,h⟩ := b.prefix a
  have initial {S} (s : Sep F x y S) : intervalIn p S := fun _ _ _ k _ _ j => (h _ _).mp j s k
  have off {Z} (z : hasSide F Z) (i : x ∉ Z) (j : y ∉ Z) : intervalIn p Z := by
    intro u k w m v f g
    by_contra n
    have r : ¬p w ≤ p v := fun q => n (p.injective (le_antisymm q g) ▸ m)
    rw [h] at r
    push Not at r
    obtain ⟨S,s,t,e⟩ := r
    have d := (h _ _).mp f s t
    have q := s.subtract a.closed z i j ⟨u,mem_inter.mpr ⟨d,k⟩⟩ ⟨w,mem_sdiff.mpr ⟨m,e⟩⟩
    rcases q with q|q
    · exact (mem_sdiff.mp ((h _ _).mp f q (mem_sdiff.mpr ⟨t,n⟩))).2 k
    have := (h _ _).mp f q (mem_union_left _ (mem_sdiff.mpr ⟨t,n⟩))
    simp [d,k] at this
  refine ⟨p,?_⟩
  intro S t
  have s : hasSide F S := .inl t
  change intervalIn p S ∨ intervalIn p Sᶜ
  by_cases i : x ∈ S <;> by_cases j : y ∈ S
  · exact Or.inr (off s.other (by simp [i]) (by simp [j]))
  · exact Or.inl (initial ⟨s,i,j⟩)
  · exact Or.inr (initial ⟨s.other,mem_compl.mpr i,by simp [j]⟩)
  exact Or.inl (off s i j)

end OrderlySplits
