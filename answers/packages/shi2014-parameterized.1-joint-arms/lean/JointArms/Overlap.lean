module
public import JointArms.Symmetry
import Mathlib.Tactic
@[expose] public noncomputable section
namespace JointArms
open Finset
open scoped Classical

variable {X I C G H : Type}

theorem meet {c : X → C} (f : X → I → G) :
    Refines c f ↔ ∀ i, Refines c (fun x => f x i) := by
  exact ⟨fun h i x y e => congrFun (h x y e) i,fun h x y e => funext fun i => h i x y e⟩

theorem monotone {c : X → C} {f : X → G} (s : Finset X) (h : Refines c f) :
    order s f ≤ order s c := by
  have ex (j : ↥(s.image c)) : ∃ x ∈ s, c x = j.val := mem_image.mp j.property
  choose g a b using ex
  let r := fun j => f (g j)
  have sub : s.image f ⊆ (s.image c).attach.image r := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    let j : ↥(s.image c) := ⟨_,mem_image_of_mem c hx⟩
    exact mem_image.mpr ⟨j,mem_attach _ _,h _ _ (b j)⟩
  exact (card_le_card sub).trans (card_image_le.trans card_attach.le)

theorem overlap {T : Profile X I} {c : X → C} {f : X → G}
    (v : Valid T c) (h : Refines c f) (e : X → Bool) (j k : G) (ne : j ≠ k)
    (i : I) (cut : ∀ x y z w, e x ≠ e y → e z ≠ e w → ¬T.q i x y z w) :
    Refines c (separate f j e) ∨ Refines c (separate f k e) := by
  have bad (l : G) (no : ¬Refines c (separate f l e)) :
      ∃ x y, c x = c y ∧ f x = l ∧ e x ≠ e y := by
    unfold Refines at no
    push Not at no
    obtain ⟨x,y,t,u⟩ := no
    have eq := h x y t
    simp only [separate,← eq] at u
    by_cases fl : f x = l
    · exact ⟨x,y,t,fl,by simpa [fl] using u⟩
    simp [fl] at u
  by_contra! no
  obtain ⟨x,y,u,r,d⟩ := bad j no.1
  obtain ⟨z,w,t,s,g⟩ := bad k no.2
  exact cut x y z w d g ((v.1 x y z w (ne_of_apply_ne e d) (ne_of_apply_ne e g)
    u t).2 (fun eq => ne (r.symm.trans ((h x z eq).trans s))) i)

theorem pay [Fintype X] {f : X → G} {j : G} {e : X → Bool}
    (hit : Crosses f j e) : order univ (separate f j e) = order univ f + 1 := by
  obtain ⟨x,y,hx,hy,d⟩ := hit
  let g (w : G) := (w, if w = j then e x else false)
  have inj : Function.Injective g := fun _ _ eq => congrArg Prod.fst eq
  have eq : @Finset.image X (G × Bool) (Classical.typeDecidableEq _) (separate f j e) univ = insert (j,e y) ((univ.image f).image g) := by
    ext z
    simp only [mem_insert,mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨t,rfl⟩
      by_cases b : f t = j
      · by_cases c : e t = e y
        · exact Or.inl (by simp [separate,b,c])
        have k : e t = e x := by
          generalize e x = u at d ⊢
          generalize e t = v at c ⊢
          generalize e y = w at d c
          cases u <;> cases v <;> cases w <;> simp_all
        exact Or.inr ⟨_,⟨t,rfl⟩,by simp [g,separate,b,k]⟩
      exact Or.inr ⟨_,⟨t,rfl⟩,by simp [g,separate,b]⟩
    rintro (rfl|⟨_,⟨t,rfl⟩,rfl⟩)
    · exact ⟨y,by simp [separate,hy]⟩
    by_cases b : f t = j
    · exact ⟨x,by simp [separate,g,hx,b]⟩
    exact ⟨t,by simp [g,separate,b]⟩
  have out : (j,e y) ∉ (univ.image f).image g := by
    intro h
    obtain ⟨a,_,ha⟩ := mem_image.mp h
    have aa : a = j := congrArg Prod.fst ha
    simp [aa,g,d] at ha
  apply (congrArg Finset.card eq).trans
  rw [card_insert_of_notMem out,card_image_of_injective _ inj]
  rfl

theorem groups [Fintype X] {a b : X} (f : X → G) (j : G) :
    order univ (keep a b f j) =
    (insert j ((univ.filter (Away a b)).image f)).card := by
  unfold order
  congr 1
  ext g
  simp only [mem_insert,mem_image,mem_univ,true_and,mem_filter]
  constructor
  · rintro ⟨x,rfl⟩
    by_cases h : x = a ∨ x = b
    · exact Or.inl (by simp [keep,h])
    exact Or.inr ⟨x,not_or.mp h,by simp [keep,h]⟩
  rintro (rfl|⟨x,h,rfl⟩)
  · exact ⟨a,by simp [keep]⟩
  exact ⟨x,by simp [keep,h.1,h.2]⟩

end JointArms
