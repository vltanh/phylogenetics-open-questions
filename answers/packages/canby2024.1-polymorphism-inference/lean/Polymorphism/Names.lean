module
public import Polymorphism.Simulation
@[expose] public noncomputable section
namespace Polymorphism
open Finset Filter Topology

variable {B C k : ℕ}

structure Window (B k : ℕ) where
  seg : Fin 3
  start : ℕ
  fits : start ≤ B
  sep : k ≤ seg.val * B + start

def boundary (w : Window B k) := w.seg.val * B + w.start

def usable (w : Window B k) (n : Fin (B+1)) (a : Label B) :=
  a.val ≤ k ∨ (boundary w < a.val ∧ a.val ≤ w.seg.val * B + n.val)

def valid (w : Window B k) (A : Finset (Label B)) (n : Fin (B+1)) :=
  w.start ≤ n.val ∧ ∀ a ∈ A, usable w n a

def nameAt (w : Window B k) (a : Label B) :=
  if a.val ≤ k then a.val else k + (a.val - boundary w)

def sync (w : Window B k) (v : Window C k) (x : State B) (y : State C) : Prop :=
  x = killed ∨ ∃ A n D d, x = .inl (A,n) ∧ y = .inl (D,d) ∧
    valid w A n ∧ valid v D d ∧ n.val - w.start = d.val - v.start ∧
    A.image (nameAt w) = D.image (nameAt v)

lemma usable_inj (w : Window B k) (A : Finset (Label B)) (n : Fin (B+1))
    (h : valid w A n) : Set.InjOn (nameAt w) A := by
  intro a ha b hb eq
  have x := h.2 a ha
  have y := h.2 b hb
  unfold usable at x y
  apply Fin.ext
  unfold nameAt at eq
  split_ifs at eq <;> omega

lemma eraseValid (w : Window B k) (A : Finset (Label B)) (n : Fin (B+1))
    (h : valid w A n) (a : Label B) : valid w (A.erase a) n :=
  ⟨h.1,fun x hx => h.2 x (mem_erase.mp hx).2⟩

lemma eraseImage {X : Type} [DecidableEq X] (p : X → ℕ) (A : Finset X)
    (ip : Set.InjOn p A) (a : X) (ha : a ∈ A) :
    (A.erase a).image p = (A.image p).erase (p a) := by
  ext z
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    obtain ⟨ne,m⟩ := mem_erase.mp hy
    exact mem_erase.mpr ⟨fun e => ne (ip m ha e),mem_image_of_mem _ m⟩
  intro h
  obtain ⟨ne,m⟩ := mem_erase.mp h
  obtain ⟨y,hy,rfl⟩ := mem_image.mp m
  exact mem_image_of_mem _ (mem_erase.mpr ⟨fun e => ne (congrArg p e),hy⟩)

lemma born (w : Window B k) (A : Finset (Label B)) (n : Fin (B+1))
    (h : valid w A n) (lt : n.val < B) :
    valid w (insert (freshLabel w.seg n.val lt) A) ⟨n.val+1,by omega⟩ ∧
    nameAt w (freshLabel w.seg n.val lt) = k + (n.val - w.start + 1) := by
  have sep := w.sep
  have ini := h.1
  constructor
  · refine ⟨by simp; omega,?_⟩
    intro a ha
    rcases mem_insert.mp ha with rfl|m
    · apply Or.inr
      simp only [boundary, freshLabel]
      omega
    have old := h.2 _ m
    simp only [usable] at old ⊢
    omega
  have hi : ¬ (freshLabel w.seg n.val lt).val ≤ k := by simp only [freshLabel]; omega
  unfold nameAt
  rw [ite_eq_right hi]
  simp only [freshLabel, boundary]
  omega

lemma syncLaw (w : Window B k) (v : Window C k)
    (budget : B - w.start ≤ C - v.start) : Simulation w.seg v.seg (sync w v) := by
  refine ⟨fun _ => .inl rfl,?_⟩
  intro A n y pair
  rcases pair with h|⟨A',n',D,d,e,rfl,h,g,count,eq⟩
  · cases h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inl.inj e)
  have iw := usable_inj w _ _ h
  have iv := usable_inj v _ _ g
  have card : A.card = D.card := by
    rw [← card_image_iff.mpr iw,eq,card_image_iff.mpr iv]
  refine ⟨D,d,rfl,card,?_,nameAt w,nameAt v,iw,iv,eq,?_⟩
  · by_cases hn : n.val < B
    · have hw := h.1
      have hv := g.1
      have hd : d.val < C := by omega
      obtain ⟨hw',ew⟩ := born w _ _ h hn
      obtain ⟨hv',ev⟩ := born v _ _ g hd
      simp only [birthTarget,hn,hd,↓reduceDIte]
      refine .inr ⟨_,_,_,_,rfl,rfl,hw',hv',by simp; omega,?_⟩
      rw [image_insert,image_insert,ew,ev,eq,count]
    exact .inl (by simp [birthTarget,hn])
  intro a ha z hz az
  refine .inr ⟨_,_,_,_,rfl,rfl,eraseValid w _ _ h a,eraseValid v _ _ g z,count,?_⟩
  rw [eraseImage _ _ iw _ ha,eraseImage _ _ iv _ hz,eq,az]

end Polymorphism
