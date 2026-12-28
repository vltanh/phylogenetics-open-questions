module
public import SplitFilter
@[expose] public section
namespace LevelTwo
variable {X : Type*} [Fintype X] [DecidableEq X]

def PairPass (d : Matrix X) (r : X) (p : X × X) : Prop :=
  let x := p.1
  let y := p.2
  let A := ball d r x y
  r ∉ A ∧ x ∈ A ∧ y ∈ A ∧
    (∀ i ∈ A, ∀ z ∉ A, gp d r i z = gp d r x z) ∧
    (∀ i ∈ A, ∀ j ∈ A, gp d r x y ≤ gp d r i j) ∧
    ∀ z ∉ A, ∀ w ∉ A, gp d r x z + gp d r x w - gp d r z w + 2 ≤ gp d r x y

instance (d : Matrix X) (r : X) (p : X × X) : Decidable (PairPass d r p) := by
  unfold PairPass
  infer_instance

/-- Executable, direct enumeration using at most n squared candidate balls. -/
def splitSearch (d : Matrix X) (r : X) : Finset (Finset X) :=
  (Finset.univ.filter (PairPass d r)).image (fun p => ball d r p.1 p.2)

theorem splitSearch_iff (d : Matrix X) (symm : ∀ x y, d x y = d y x) (r : X)
    (diag : d r r = 0) (A : Finset X) :
    A ∈ splitSearch d r ↔ A.Nonempty ∧ r ∉ A ∧ BridgeTest d A := by
  constructor
  · intro h
    obtain ⟨⟨x,y⟩,hp,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hr,hx,_,col,inside,outside⟩ := (Finset.mem_filter.mp hp).2
    exact ⟨⟨x,hx⟩,hr,(bridge_iff_filter d symm _ x _ hr hx).mpr
      ⟨col,gp d r x y,inside,outside⟩⟩
  · rintro ⟨⟨a,ha⟩,hr,H⟩
    obtain ⟨x,hx,y,hy,inside,outside⟩ := cluster_witness d symm diag a A hr ha H
    have eq : ball d r x y = A := by
      ext z
      simp only [ball,Finset.mem_filter,Finset.mem_univ,true_and]
      constructor
      · intro h
        by_contra no
        have h' := outside x hx z no
        omega
      · exact inside x hx z
    obtain ⟨col,m,lo,hi⟩ := (bridge_iff_filter d symm _ x _ hr hx).mp H
    apply Finset.mem_image.mpr
    refine ⟨(x,y),Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,eq⟩
    change r ∉ ball d r x y ∧ _
    simp only [eq]
    exact ⟨hr,hx,hy,col,inside,fun z hz w hw => (hi _ hz _ hw).trans (lo _ hx _ hy)⟩

theorem splitSearch_card (d : Matrix X) (r : X) :
    (splitSearch d r).card ≤ Fintype.card X ^ 2 := by
  unfold splitSearch
  calc _ ≤ _ := Finset.card_image_le
       _ ≤ _ := Finset.card_filter_le _ _
       _ = _ := by simp [pow_two]

end LevelTwo
