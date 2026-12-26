module
public import OrderlySplits.Rotate
@[expose] public noncomputable section
namespace OrderlySplits
open scoped Classical
open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]
  {F : System α} {A B C D S T U : Finset α} {x y z : α}

variable {p : Positions α} {u : α}

def arc (p : Positions α) (e : Edges α) : Finset α :=
  univ.filter fun z => min (p (fstEnd e)) (p (sndEnd e)) < p z ∧
    p z ≤ max (p (fstEnd e)) (p (sndEnd e))

theorem arc_mem (p : Positions α) (e : Edges α) (z : α) : z ∈ arc p e ↔
    (∃ x ∈ e.val, p x < p z) ∧ ∃ x ∈ e.val, p z ≤ p x := by
  rw [arc,mem_filter,ends_eq]
  simp [min_lt_iff,le_max_iff]

theorem arc_exists (m : ∀ x, p u ≤ p x) (k : u ∉ A) (n : A.Nonempty)
    (i : intervalIn p A) : ∃ e, arc p e = A := by
  obtain ⟨x,hx,a⟩ := exists_min_image A p n
  obtain ⟨y,hy,b⟩ := exists_max_image A p n
  have d : p u < p x := (m x).lt_of_ne fun e => k (p.injective e ▸ hx)
  obtain ⟨w,hw,c⟩ := exists_max_image (univ.filter fun w => p w < p x) p
    ⟨u,mem_filter.mpr ⟨mem_univ _,d⟩⟩
  have g := (mem_filter.mp hw).2
  have j := a y hy
  have ne : w ≠ y := by intro e;subst w;exact g.not_ge j
  let e : Edges α := ⟨{w,y},mem_powersetCard.mpr ⟨subset_univ _,card_pair ne⟩⟩
  refine ⟨e,?_⟩
  ext z
  rw [arc_mem,show e.val = {w,y} from rfl]
  simp
  constructor
  · intro h
    have v : p x ≤ p z := by
      by_contra! l
      have := c z (mem_filter.mpr ⟨mem_univ _,l⟩)
      omega
    exact i _ hx _ hy _ v (by omega)
  intro h
  exact ⟨Or.inl (g.trans_le (a z h)),Or.inr (b z h)⟩

theorem Frame.orient (r : Frame F u p) (a : hasSide F A) :
    ∃ S, cut A = cut S ∧ u ∉ S ∧ intervalIn p S := by
  by_cases h : u ∈ A
  · have m : u ∉ Aᶜ := by simp [h]
    exact ⟨Aᶜ,(cut_compl _).symm,m,r.2 a.other m⟩
  exact ⟨A,rfl,h,r.2 a h⟩

theorem Frame.full (r : Frame F u p) (b : basis F) (k : u ∉ A) (n : A.Nonempty)
    (i : intervalIn p A) : hasSide F A := by
  let M := F.image cut
  let N := univ.image (fun e : Edges α => cut (arc p e))
  have mn : M ⊆ N := by
    intro d v
    obtain ⟨U,g,rfl⟩ := mem_image.mp v
    obtain ⟨S,c,h,j⟩ := r.orient (A := U) (.inl g)
    have q : S.Nonempty := by
      by_contra f
      rw [not_nonempty_iff_eq_empty.mp f] at c
      rcases cut_eq_iff.mp c with w|w
      · exact (b.1 U g).1.ne_empty w
      exact (b.1 U g).2 (by simpa using w)
    obtain ⟨e,w⟩ := arc_exists r.1 h q j
    exact mem_image.mpr ⟨e,mem_univ _,by rw [w,c]⟩
  have d : N.card ≤ M.card := by
    have inj : Set.InjOn (cut (α := α)) (↑F : Set (Finset α)) := by
      intro X hx Y hy q
      exact congrArg Subtype.val (b.2.1.injective
        (show cut (⟨X,hx⟩ : F).val = cut (⟨Y,hy⟩ : F).val from q))
    unfold M
    rw [card_image_iff.mpr inj,b.2.2,← edge_count,← card_univ]
    exact card_image_le
  have eq := eq_of_subset_of_card_le mn d
  obtain ⟨e,w⟩ := arc_exists r.1 k n i
  have g : cut A ∈ M := by
    rw [eq]
    exact mem_image.mpr ⟨e,mem_univ _,by rw [w]⟩
  obtain ⟨S,h,j⟩ := mem_image.mp g
  exact column_side h j

end OrderlySplits
