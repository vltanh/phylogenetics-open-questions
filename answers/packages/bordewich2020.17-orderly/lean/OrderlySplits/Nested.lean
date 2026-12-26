module
public import OrderlySplits.Star
@[expose] public noncomputable section
namespace OrderlySplits
open scoped Classical
open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]
  {F : System α} {A B C D S T U : Finset α} {x y z : α}

theorem Sep.subtract (s : Sep F x y S) (o : Closed F) (t : hasSide F T)
    (i : x ∉ T) (j : y ∉ T) (k : (S ∩ T).Nonempty) (m : (T \ S).Nonempty) :
    Sep F x y (S \ T) ∨ Sep F x y ((S \ T) ∪ (T \ S)) := by
  have a := s.left
  have b := s.right
  have h : Cross S T := by
    refine ⟨card_pos.mpr k,card_pos.mpr ⟨x,mem_inter.mpr ⟨a,mem_compl.mpr i⟩⟩,?_,
      card_pos.mpr ⟨y,mem_inter.mpr ⟨mem_compl.mpr b,mem_compl.mpr j⟩⟩⟩
    rwa [inter_comm,← sdiff_eq_inter_compl,card_pos]
  by_cases f : hasSide F (S \ T)
  · exact Or.inl ⟨f,mem_sdiff.mpr ⟨a,i⟩,by simp [b]⟩
  rw [sdiff_eq_inter_compl] at f
  have g := (h.flip.missing o s.side t.other f).1
  rw [compl_compl,inter_comm Sᶜ,← sdiff_eq_inter_compl,← sdiff_eq_inter_compl] at g
  exact Or.inr ⟨g,mem_union_left _ (mem_sdiff.mpr ⟨a,i⟩),by simp [b,j]⟩

theorem wings (a : Anchors F x y) (s : Sep F x y S) (t : Sep F x y T)
    (n : (T \ S).Nonempty) (k : ((S ∩ T).erase x).Nonempty) :
    Sep F x y (wing x S T) ∨ Sep F x y (belt x S T) := by
  have i := s.left
  have j := t.left
  have l := t.right
  have h : (T.erase x \ S) = T \ S := by
    ext;simp only [mem_sdiff,mem_erase];grind
  have e : (S ∩ T.erase x) = (S ∩ T).erase x := by
    ext;simp only [mem_inter,mem_erase];tauto
  have q : S \ T.erase x = wing x S T := by
    ext;simp only [wing,mem_erase,mem_sdiff,mem_union,mem_singleton];grind
  have v : (S ∩ T.erase x).Nonempty := by rwa [e]
  have w := s.subtract a.closed (t.project a (v.mono inter_subset_right))
    (by simp) (by simp [l]) v (by rwa [h])
  rwa [q,h,wing,union_assoc] at w

theorem force_belt (a : Anchors F x y) (s : Sep F x y S) (t : Sep F x y T)
    (m : (S \ T).Nonempty) (n : (T \ S).Nonempty) (k : ((S ∩ T).erase x).Nonempty) :
    Sep F x y (belt x S T) := by
  rcases wings a s t n k with f|f
  · rcases wings a t s m (by rwa [inter_comm]) with g|g
    · exact (no_wings a s t m k f g).elim
    simpa only [belt,union_comm (T \ S)] using g
  exact f

theorem cannot_exchange (a : Anchors F x y) (s : Sep F x y S) (t : Sep F y x T)
    (m : (S.erase x).Nonempty) (n : (Sᶜ.erase y).Nonempty)
    (e : T = {y} ∪ S.erase x) : False :=
  a.rigid (s.partition m n)
    ⟨a.edge,by rw [s.restore];exact s.side,by rw [← e];exact t.side⟩

theorem no_overlap (a : Anchors F x y) (s : Sep F x y S) (t : Sep F x y T)
    (m : (S \ T).Nonempty) (n : (T \ S).Nonempty) (k : ((S ∩ T).erase x).Nonempty) : False := by
  have p := force_belt a s t m n k
  by_cases l : ((Sᶜ ∩ Tᶜ).erase y).Nonempty
  · have q := force_belt a.rev s.flip t.flip
      (by rwa [show Sᶜ \ Tᶜ = T \ S by ext;simp only [mem_sdiff,mem_compl];tauto])
      (by rwa [show Tᶜ \ Sᶜ = S \ T by ext;simp only [mem_sdiff,mem_compl];tauto]) l
    have := s.left
    have := t.left
    have := s.right
    have := t.right
    apply cannot_exchange a p q
    · obtain ⟨z,hz⟩ := m
      refine ⟨z,?_⟩
      simp only [belt,mem_erase,mem_union,mem_sdiff,mem_singleton] at hz ⊢;grind
    · obtain ⟨z,hz⟩ := k
      refine ⟨z,?_⟩
      simp only [belt,mem_erase,mem_union,mem_sdiff,mem_singleton,mem_compl,mem_inter] at hz ⊢
      grind
    ext;simp only [belt,mem_erase,mem_union,mem_sdiff,mem_singleton,mem_compl];grind
  apply no_cover a s t m n _ p
  intro z i j
  by_contra ne
  exact l ⟨z,mem_erase.mpr ⟨ne,mem_inter.mpr ⟨mem_compl.mpr i,mem_compl.mpr j⟩⟩⟩

theorem Anchors.nested (a : Anchors F x y) (s : Sep F x y S) (t : Sep F x y T) :
    S ⊆ T ∨ T ⊆ S := by
  by_contra! k
  have m := sdiff_nonempty.mpr k.1
  have n := sdiff_nonempty.mpr k.2
  have i := no_overlap a s t m n
  have j := no_overlap a.rev s.flip t.flip
    (by rwa [show Sᶜ \ Tᶜ = T \ S by ext;simp only [mem_sdiff,mem_compl];tauto])
    (by rwa [show Tᶜ \ Sᶜ = S \ T by ext;simp only [mem_sdiff,mem_compl];tauto])
  have := s.left
  have := t.left
  have := s.right
  have := t.right
  apply cannot_exchange a s t.flip
  · obtain ⟨z,h⟩ := m
    refine ⟨z,?_⟩;simp only [mem_sdiff,mem_erase] at h ⊢;grind
  · obtain ⟨z,h⟩ := n
    refine ⟨z,?_⟩;simp only [mem_sdiff,mem_erase,mem_compl] at h ⊢;grind
  ext z
  have g : z ∉ (S ∩ T).erase x := fun h => i ⟨z,h⟩
  have f : z ∉ (Sᶜ ∩ Tᶜ).erase y := fun h => j ⟨z,h⟩
  simp only [mem_erase,mem_compl,mem_inter,mem_union,mem_singleton] at g f ⊢
  grind

end OrderlySplits
