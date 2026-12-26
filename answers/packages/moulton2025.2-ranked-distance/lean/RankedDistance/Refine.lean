module
public import RankedDistance.Fan
@[expose] public noncomputable section
namespace RankedDistance
open scoped Classical
open Finset
variable {n : ℕ} {X Y : Chain n} {C D P Q : Cover n} {A B H : Cluster n} {a b c : Fin n}

def finer (C D : Cover n) := ∀ U, uniform D U → uniform C U
def separates (C : Cover n) (a b : Fin n) : Prop :=
  ∃ U, uniform C U ∧ ¬(a ∈ U ↔ b ∈ U)

theorem finer.refl (C : Cover n) : finer C C := fun _ => id
theorem finer.trans (p : finer C D) (q : finer D P) : finer C P := fun _ h => p _ (q _ h)

theorem separates.down (u : finer C D) (e : separates D a b) : separates C a b := by
  obtain ⟨H,h,m⟩ := e
  exact ⟨H,u _ h,m⟩

theorem members_iff (r : uniform C H) (p : A ∈ C) (x : a ∈ A) (y : b ∈ A) :
    a ∈ H ↔ b ∈ H := ⟨r _ p a x b y,r _ p b y a x⟩

theorem separates_iff (h : partition C) (p : A ∈ C) (q : B ∈ C) (x : a ∈ A) (y : b ∈ B) :
    separates C a b ↔ A ≠ B := by
  constructor
  · rintro ⟨U,r,i⟩ e
    subst B
    exact i (members_iff r p x y)
  intro e
  exact ⟨A,h.uniform p,fun m => e (h.eq p q (m.mp x) y)⟩

theorem packed.small (h : packed D) (v : proper C) (w : ∀ U ∈ D, uniform C U) :
    D.card ≤ C.card := by
  have ex : ∀ U ∈ D, ∃ A ∈ C, A ⊆ U := by
    intro U u
    obtain ⟨x,i⟩ := h.2 _ u
    obtain ⟨A,a,j⟩ := v.2 x
    exact ⟨A,a,(w U u).sub a j i⟩
  choose! f a b using ex
  apply card_le_card_of_injOn f a
  intro U u V t e
  obtain ⟨x,i⟩ := v.1.2 _ (a _ u)
  exact h.1.eq u t (b _ u i) (b _ t (e ▸ i))

theorem start_uniform (U : Cluster n) : uniform (start n) U := by
  intro A a x i y j m
  obtain ⟨b,_,rfl⟩ := mem_image.mp a
  have t := (mem_singleton.mp i).trans (mem_singleton.mp j).symm
  exact t ▸ m

theorem packed.le (h : packed C) : C.card ≤ n :=
  (h.small (start_proper n) (fun U _ => start_uniform U)).trans (start_card n).le

theorem finer.card (r : finer C D) (p : proper C) (q : proper D) : D.card ≤ C.card :=
  q.1.small p (fun _ i => r _ (q.1.1.uniform i))

theorem proper.eq (p : proper C) (q : proper D) (h : finer C D) (k : finer D C) : C = D := by
  have f {C D : Cover n} (p : proper C) (q : proper D) (h : finer C D) (k : finer D C) :
      C ⊆ D := by
    intro A i
    obtain ⟨a,x⟩ := p.1.2 _ i
    obtain ⟨B,j,y⟩ := q.2 a
    have e := Subset.antisymm ((h _ (q.1.1.uniform j)).sub i x y)
      ((k _ (p.1.1.uniform i)).sub j y x)
    exact e.symm ▸ j
  exact Subset.antisymm (f p q h k) (f q p k h)

def adds (C D : Cover n) (a b : Fin n) :=
  separates C a b ∧ ∀ U, uniform D U ↔ uniform C U ∧ (a ∈ U ↔ b ∈ U)

theorem adds.finer (e : adds C D a b) : RankedDistance.finer C D :=
  fun _ h => ((e.2 _).mp h).1

theorem proper.join (p : proper C) (e : separates C a b) :
    ∃ D, proper D ∧ Step C D ∧ adds C D a b ∧ D.card+1 = C.card := by
  obtain ⟨A,i,x⟩ := p.2 a
  obtain ⟨B,j,y⟩ := p.2 b
  have ne := (separates_iff p.1.1 i j x y).mp e
  exact ⟨_,p.merge i j,.inl ⟨A,i,B,j,ne,rfl⟩,⟨e,fun _ => uniform_merge i j x y⟩,
    merge_card p.1 i j ne⟩

theorem Step.add (s : Step C D) (p : proper C) (q : partition D) :
    ∃ a b, adds C D a b := by
  rcases s with ⟨A,i,B,j,k,rfl⟩|⟨A,i,B,j,H,l,u,v,w,rfl⟩
  · obtain ⟨a,x⟩ := p.1.2 _ i
    obtain ⟨b,y⟩ := p.1.2 _ j
    exact ⟨a,b,(separates_iff p.1.1 i j x y).mpr k,fun _ => uniform_merge i j x y⟩
  obtain ⟨x,m⟩ := p.1.2 _ j
  have e : A ∪ B = B ∪ H := q.eq (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _))
    (mem_union_right _ m) (mem_union_left _ m)
  obtain ⟨a,r⟩ := p.1.2 _ i
  have t : a ∈ B ∪ H := e ▸ (show a ∈ A ∪ B from mem_union_left _ r)
  exact ((mem_union.mp t).elim (fun z => u (p.1.1.eq i j r z)) (fun z => w (p.1.1.eq i l r z))).elim

theorem finer.strict (r : finer C D) (p : proper C) (q : proper D) (ne : C ≠ D) :
    ∃ Q, proper Q ∧ Step C Q ∧ finer Q D ∧ Q.card+1 = C.card := by
  have f : ¬ finer D C := fun t => ne (p.eq q r t)
  unfold finer uniform at f
  push Not at f
  obtain ⟨U,h,A,i,a,x,b,y,j,k⟩ := f
  obtain ⟨Q,u,w,e,g⟩ := p.join (show separates C a b from ⟨U,h,fun t => k (t.mp j)⟩)
  exact ⟨Q,u,w,fun V t => (e.2 V).mpr ⟨r _ t,members_iff t i x y⟩,g⟩

theorem finer.eq (r : finer C D) (p : proper C) (q : proper D) (s : C.card ≤ D.card) :
    C = D := by
  by_contra ne
  obtain ⟨Q,u,_,v,l⟩ := r.strict p q ne
  have := v.card u q
  omega

theorem finer.step (r : finer C D) (p : proper C) (q : proper D) (s : D.card+1 = C.card) :
    Step C D := by
  obtain ⟨Q,u,v,w,l⟩ := r.strict p q (by intro e;rw [e] at s;omega)
  exact w.eq u q (by omega) ▸ v

end RankedDistance
