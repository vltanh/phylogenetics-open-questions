module

public import BlockCover.Costs

set_option autoImplicit false

@[expose] public section

namespace BlockCover
open Finset Relation

noncomputable section
open scoped Classical
open Network

abbrev Row (N : Network) := {S // MinimalReduction N S}

def tasks (N : Network) (s : Bool) : Requests (Row N) :=
  {f | ∃ T, N.TreeDisplay T ∧ f = fun w => Reduced N T w.val s}

structure Supply (N : Network) (n : ℕ) : Prop where
  binary : N.Binary
  pos : 0 < n
  plan : Plan N true (Fin n)

structure Exact (N : Network) (n : ℕ) (p : Prop) : Prop extends Supply N n where
  lower : (tasks N true).Bound n p

variable {N : Network} {n : ℕ} {p : Prop} {s : Bool} {A : Type}

lemma supply_of [Fintype A] (h : N.Binary) (pos : 0 < n)
    (u : Plan N true A) (e : Fintype.card A = n) : Supply N n :=
  ⟨h,pos,u.reindex (Fintype.equivFinOfCardEq e)⟩

lemma min_of [Fintype A] (h : N.Binary) (u : Plan N s A) (e : Fintype.card A = n)
    (low : (tasks N s).Cost n) : Optimal N s false n := by
  have small (G) (d : Cover N G s false) : n ≤ G.card := by
    let r : G → Row N := fun x => ⟨x.val,(d.1 _ x.property).1⟩
    have z : n ≤ (univ.image r).card := by
      apply low
      rintro _ ⟨T,t,rfl⟩
      obtain ⟨S,v,b⟩ := d.2 T (t.displays h)
      exact ⟨r ⟨S,v⟩,mem_image_of_mem r (mem_univ (⟨S,v⟩ : G)),b⟩
    simpa using z.trans card_image_le
  obtain ⟨G,d,z⟩ := u.upper h
  exact ⟨⟨_,d,(z.trans e.le).antisymm (small _ d)⟩,small⟩

lemma Exact.optimal (u : Exact N n p) : Optimal N true false n :=
  min_of u.binary u.plan (by simp) u.lower.cost

lemma Exact.family (u : Exact N n p) (k : p) :
    ∃ F : Finset Network, IncompatibleFamily N F ∧ F.card = n := by
  obtain ⟨f,g,d⟩ := u.lower.sep k
  choose T t e using fun i => (show ∃ T, N.TreeDisplay T ∧
    f i = fun w => Reduced N T w.val true from g i)
  obtain ⟨r,m,h⟩ := u.plan
  have inj : Function.Injective T := by
    intro i j eq
    obtain ⟨a,z⟩ := h _ (t i)
    apply d ⟨r a,m a⟩ <;> rw [e]
    · exact z
    rw [← eq]
    exact z
  refine ⟨univ.image T,⟨?_,?_⟩,by simp [card_image_of_injective _ inj]⟩
  · intro M v
    obtain ⟨i,_,rfl⟩ := mem_image.mp v
    exact (t i).displays u.binary
  intro S a U b V c x y
  obtain ⟨i,_,rfl⟩ := mem_image.mp b
  obtain ⟨j,_,rfl⟩ := mem_image.mp c
  exact congrArg T (d ⟨S,a⟩ i j (by rw [e];exact x) (by rw [e];exact y))

lemma tiny (x : ℕ) : Exact (tip x) 1 True := by
  have a := tip_port x
  refine ⟨⟨a.binary,a.pos,a.plan⟩,Requests.Separate.bound ?_⟩
  exact ⟨fun _ w => Reduced _ (tip x) w.val true,fun _ =>
    ⟨_,a.binary.tip_display (by simp),rfl⟩,fun _ _ _ _ _ => Subsingleton.elim _ _⟩

lemma Requests.gates {Ω : Type} {a b : Requests Ω} {r s : Ω → Prop}
    (k : ∀ w, r w → s w → False) : (a.gate r).Apart (b.gate s) := by
  rintro _ ⟨f,e,rfl⟩ _ ⟨g,u,rfl⟩ w i j
  exact k _ i.1 j.1

lemma Requests.join {Ω : Type} {a b c : Requests Ω} (d : c.Refines a)
    (e : c.Refines b) : c.Refines (a ∪ b) := by
  rintro f (g|g)
  · exact d _ g
  exact e _ g

end
end BlockCover
