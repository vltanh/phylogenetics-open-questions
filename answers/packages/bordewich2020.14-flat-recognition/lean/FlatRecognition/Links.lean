module
public import FlatRecognition.Bridge
@[expose] public noncomputable section
namespace FlatRecognition
open List
variable {ι α : Type}

def precedes (r : List ι) (w : List α) : Node ι α → Prop
  | .inl (i,j) => [i,j] <+ r
  | .inr (x,y) => [x,y] <+ w

theorem consistent_link {M : Matrix ι α} {r : List ι} {w : List α}
    (hr : isOrder r) (hw : isOrder w) (h : Lined M r w)
    (p q : Node ι α) (e : link M p q) :
    precedes r w p ↔ precedes r w q := by
  rcases p with ⟨i,j⟩|p <;> rcases q with q|⟨x,y⟩ <;> try exact False.elim e
  obtain ⟨a,b,c,d⟩ := e
  have ne : x ≠ y := fun u => by subst y; simp_all
  have n : i ≠ j := fun u => by subst j; simp_all
  constructor
  · intro s
    apply (both (hw.2 x) (hw.2 y) ne).resolve_right
    intro t
    exact front_iff.mp (pairwise_iff_forall_sublist.mp h s) t ⟨b,c⟩ ⟨a,d⟩
  intro t
  apply (both (hr.2 i) (hr.2 j) n).resolve_right
  intro s
  exact front_iff.mp (pairwise_iff_forall_sublist.mp h s) t ⟨a,d⟩ ⟨b,c⟩

theorem exclude_reverse {p : List α} {x y : α} (hp : isOrder p)
    (e : x ≠ y) (h : [x,y] <+ p ↔ [y,x] <+ p) : False := by
  rcases both (hp.2 x) (hp.2 y) e with t|t
  · exact oneWay hp.1 t (h.mp t)
  exact oneWay hp.1 t (h.mpr t)

theorem slash_obstruction (M : Matrix ι α) (h : SlashFree M) : unobstructed M := by
  obtain ⟨r,w,hr,hw,g⟩ := h
  have k {p q} (e : Relation.EqvGen (link M) p q) :
      precedes r w p ↔ precedes r w q := by
    induction e with
    | rel a b e => exact consistent_link hr hw g a b e
    | refl => exact Iff.rfl
    | symm _ _ _ t => exact t.symm
    | trans _ _ _ _ _ t u => exact t.trans u
  intro p ne e
  have a := k e
  rcases p with ⟨i,j⟩|⟨x,y⟩
  · exact exclude_reverse (x:=i) (y:=j) hr (by rintro rfl; exact ne rfl) a
  exact exclude_reverse (x:=x) (y:=y) hw (by rintro rfl; exact ne rfl) a

theorem linked_test [Fintype ι] [Fintype α] [Nonempty α]
    (M : Matrix ι α) (h : proper M)
    (hh : ∀ N : Matrix ι α, unobstructed N → SlashFree N) :
    Flat M ↔ ∃ a, unobstructed (atTaxon M a) := by
  rw [polynomial_reduction M h]
  exact exists_congr fun _ => ⟨slash_obstruction _,hh _⟩
end FlatRecognition
