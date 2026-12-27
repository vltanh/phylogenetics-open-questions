module

public import QuartetBlob.Dual

set_option autoImplicit false

@[expose] public section

namespace QuartetBlobProof

open QuartetBlob

variable {n : ℕ}

variable {cap a b k : ℕ} {P : Drawing}

lemma above_self (h : Region cap a b P k) (e : Side P) :
    ¬ under e (parentOf P e) := by
  have le := parent_spec h e
  cases g : parentOf P e with
  | none => exact id
  | some x =>
    rw [g] at le
    obtain ⟨⟨ne,l⟩,_⟩ := le
    intro p
    exact ne (Prod.ext (le_antisymm l.1 p.1) (le_antisymm p.2 l.2))

lemma has_path (h : Region cap a b P k) (v : Vertex P) :
    Relation.ReflTransGen (linked P) none v := by
  cases v with
  | none => exact .refl
  | some e =>
    have good := (split_descendants h e _).mpr (above_self h e)
    have g : ∀ x, rootSide P e x → Relation.ReflTransGen (linked P) none x := by
      intro x hat
      induction hat with
      | refl => exact .refl
      | tail _ u ih =>
        obtain ⟨d,_,f⟩ := u
        exact .tail ih ⟨d,f⟩
    exact .tail (g _ good) ⟨e,Or.inr ⟨rfl,rfl⟩⟩

lemma crossing_edge (h : Region cap a b P k) (e : Side P) (x y : Vertex P)
    (p : edgeOf P e x y) : ¬ (under e x ↔ under e y) := by
  have v : under e (some e) := ⟨le_rfl,le_rfl⟩
  rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact fun u => above_self h e (u.mp v)
  exact fun u => above_self h e (u.mpr v)

theorem dual_is_tree (p : Polygon n P k) :
    (∀ v, ¬linked P v v) ∧ (∀ x y, linked P x y → linked P y x) ∧
    (∀ v, Relation.ReflTransGen (linked P) none v) ∧
    (∀ e x y, afterCut P e x y ↔ linked P x y ∧ ¬edgeOf P e x y) ∧
    ∀ e, ¬Relation.ReflTransGen (afterCut P e) (some e) (parentOf P e) := by
  obtain ⟨cap,hcap,h⟩ := p
  refine ⟨?_,?_,has_path h,?_,?_⟩
  · rintro v ⟨d,w⟩
    exact crossing_edge h d v v w Iff.rfl
  · rintro x y ⟨d,o⟩
    exact ⟨d,o.symm⟩
  · intro e x y
    constructor
    · rintro ⟨d,t,w⟩
      exact ⟨⟨d,w⟩,fun z => crossing_edge h e x y z (branch_step h _ _ _ ⟨d,t,w⟩)⟩
    rintro ⟨⟨d,w⟩,z⟩
    exact ⟨d,by rintro rfl; exact z w,w⟩
  intro e g
  have u : ∀ v, Relation.ReflTransGen (afterCut P e) (some e) v → under e v := by
    intro x s
    induction s with
    | refl => exact ⟨le_rfl,le_rfl⟩
    | tail _ v ih => exact (branch_step h _ _ _ v).mp ih
  exact above_self h _ (u _ g)

lemma token_border {t : ℕ} (h : Region cap a b P k) (lo : a ≤ t) (hi : t < b) :
    ∃ d ∈ P, Border d.1 d.2 ∧ d.1 ≤ t ∧ t < d.2 := by
  induction h with
  | border g => exact ⟨_,Finset.mem_singleton_self _,g,lo,hi⟩
  | @join u v mid L R i j l r ok hl hr =>
    by_cases t1 : t < mid
    · obtain ⟨d,m,p⟩ := hl lo t1
      exact ⟨d,Finset.mem_insert_of_mem (Finset.mem_union_left _ m),p⟩
    obtain ⟨d,m,p⟩ := hr (by omega) hi
    exact ⟨d,Finset.mem_insert_of_mem (Finset.mem_union_right _ m),p⟩

lemma distinct_tokens {x y : Gap n} (p : Polygon n P k) (w : Switch) (lt : x.val < y.val) :
    leafAt P w x ≠ leafAt P w y := by
  obtain ⟨cap,g,r⟩ := p
  unfold FullRange at g
  have low : copyAt w x < cap := by
    unfold copyAt
    split <;> omega
  obtain ⟨d,hd,bord,a,b⟩ := token_border r (Nat.zero_le _) low
  let e : Side P := ⟨d,hd⟩
  intro eq
  have q : under e (leafAt P w x) := (under_leaf r _ _ _).mpr ⟨a,b⟩
  rw [eq] at q
  have f : coversCopy w d y := (under_leaf r _ _ _).mp q
  unfold coversCopy at f
  unfold Border at bord
  unfold copyAt at *
  split_ifs at * <;> omega

theorem distinct_labels (p : Polygon n P k) (w : Switch) :
    Function.Injective (fun x : Gap n => leafAt P w x) := by
  intro x y h
  rcases lt_trichotomy x.val y.val with u|u|u
  · exact (distinct_tokens p w u h).elim
  · exact Fin.ext u
  exact (distinct_tokens p w u h.symm).elim

end QuartetBlobProof
