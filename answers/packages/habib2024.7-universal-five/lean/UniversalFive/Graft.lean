module
public import UniversalFive.Metric
@[expose] public noncomputable section
namespace UniversalFive
open scoped Classical
open Finset

variable {n : ℕ} {T S : Profile n} {A B X : Finset (Fin n)}

def Match (T S : Profile n) (A : Finset (Fin n)) : Prop :=
  ∀ ⦃a b c d⦄, a ∈ A → b ∈ A → c ∈ A → d ∈ A → T a b c d → S a b c d

theorem Match.sub (h : Match T S A) (le : B ⊆ A) : Match T S B :=
  fun _ _ _ _ a b c d => h (le a) (le b) (le c) (le d)

theorem Match.reverse (h : Match T S A) (ht : binary T) (hs : binary S) : Match S T A := by
  intro a b c d ha hb hc hd q
  rcases ht.resolve (hs.dist q) with u|u|u
  · exact u
  · exact (hs.thin q (h ha hc hb hd u)).elim
  · exact (hs.thin (hs.right q) (h ha hd hb hc u)).elim

def Avoid (T : Profile n) (X : Finset (Fin n)) (k : ℕ) : Prop :=
  ∃ D : Dendro n, ∀ A ⊆ X, Match T D.tree A → A.card ≤ k

theorem Avoid.mono {j k : ℕ} (h : Avoid T X j) (ha : A ⊆ X) (hk : j ≤ k) :
    Avoid T A k := by
  obtain ⟨D,h⟩ := h
  exact ⟨D,fun Y ys m => (h Y (ys.trans ha) m).trans hk⟩

theorem cheap {k : ℕ} (h : X.card ≤ k) : Avoid T X k :=
  ⟨Dendro.comb n,fun _ s _ => (card_le_card s).trans h⟩

namespace Dendro
variable (f : Fin n → Fin n) (D : Dendro n) (U : Fin n → Dendro n)

def high (U : Fin n → Dendro n) :=
  (univ.sup fun i => univ.sup fun a => univ.sup fun b => (U i).d a b) + 1

theorem below (i a b : Fin n) : (U i).d a b < high U := by
  unfold high
  exact Nat.lt_succ_of_le (le_sup_of_le (mem_univ i)
    (le_sup_of_le (mem_univ a) (le_sup (f := fun b => (U i).d a b) (mem_univ b))))

def graft : Dendro n where
  d a b := if f a = f b then (U (f a)).d a b else high U + D.d (f a) (f b)
  sym a b := by
    by_cases e : f a = f b
    · simp only [e,↓reduceIte]
      exact (U _).sym _ _
    rw [ite_eq_right e,ite_eq_right (Ne.symm e), D.sym]
  tri := by
    intro a b c ab ac bc
    by_cases i : f a = f b
    · by_cases j : f b = f c
      · simp only [i,j,↓reduceIte]; exact (U _).tri ab ac bc
      · simp only [i,↓reduceIte,ite_eq_right j]
        exact Or.inl ⟨lt_of_lt_of_le (below U _ _ _) (Nat.le_add_right _ _),rfl⟩
    by_cases j : f a = f c
    · have k := Ne.symm i
      simp only [← j,ite_eq_right i,ite_eq_right k,↓reduceIte]
      exact Or.inr (Or.inl ⟨lt_of_lt_of_le (below U _ _ _) (Nat.le_add_right _ _),
        congrArg _ (D.sym _ _)⟩)
    by_cases k : f b = f c
    · simp only [← k,ite_eq_right i,↓reduceIte]
      exact Or.inr (Or.inr ⟨lt_of_lt_of_le (below U _ _ _) (Nat.le_add_right _ _),rfl⟩)
    rw [ite_eq_right i,ite_eq_right j,ite_eq_right k]
    have v := D.tri i j k
    unfold Tri at v ⊢
    omega

theorem inner {a b c e i : Fin n} (ha : f a = i) (hb : f b = i)
    (hc : f c = i) (he : f e = i) :
    (graft f D U).tree a b c e ↔ (U i).tree a b c e := by
  simp only [tree,near,graft,ha,hb,hc,he,↓reduceIte]

theorem outer {a b c e : Fin n} (q : distinct (f a) (f b) (f c) (f e)) :
    (graft f D U).tree a b c e → D.tree (f a) (f b) (f c) (f e) := by
  rintro ⟨_,h⟩
  refine ⟨q,?_⟩
  obtain ⟨ab,ac,ae,bc,_,ce⟩ := q
  simpa only [near,graft,ite_eq_right ab,ite_eq_right ac,ite_eq_right ae,ite_eq_right ce,ite_eq_right ac.symm,
    ite_eq_right bc.symm,add_lt_add_iff_left] using h

end Dendro

def Slice (X : Finset (Fin n)) (f : Fin n → Fin n) (i : Fin n) :=
  X.filter fun x => f x = i

def Apart (f : Fin n → Fin n) (A : Finset (Fin n)) :=
  ∀ ⦃x y⦄, x ∈ A → y ∈ A → f x = f y → x = y

theorem transversal (f : Fin n → Fin n) (A : Finset (Fin n)) :
    ∃ B ⊆ A, Apart f B ∧ (A.image f).card ≤ B.card := by
  have choose (i : Fin n) : ∃ x, i ∈ A.image f → x ∈ A ∧ f x = i := by
    by_cases e : i ∈ A.image f
    · obtain ⟨x,hx,h⟩ := mem_image.mp e
      exact ⟨x,fun _ => ⟨hx,h⟩⟩
    exact ⟨i,fun u => (e u).elim⟩
  choose g hg using choose
  refine ⟨(A.image f).image g,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact (hg i hi).1
  · intro x y hx hy e
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    rw [(hg i hi).2,(hg j hj).2] at e
    rw [e]
  · apply card_le_card_of_injOn g
    · exact fun i hi => mem_image_of_mem _ hi
    intro i hi j hj ij
    exact (hg i hi).2.symm.trans ((congrArg f ij).trans (hg j hj).2)

theorem group_bound {a b : ℕ} (f : Fin n → Fin n) (D : Dendro n)
    (top : ∀ A ⊆ X, Apart f A →
      (∀ ⦃i j k l⦄, i ∈ A → j ∈ A → k ∈ A → l ∈ A →
        T i j k l → D.tree (f i) (f j) (f k) (f l)) → A.card ≤ a)
    (parts : ∀ i, Avoid T (Slice X f i) b) (ht : binary T) : Avoid T X (a*b) := by
  unfold Avoid at parts
  choose U hu using parts
  refine ⟨Dendro.graft f D U,?_⟩
  intro A sub hm
  obtain ⟨B,ba,sep,le⟩ := transversal f A
  have hb : B.card ≤ a := by
    apply top B (ba.trans sub) sep
    intro i j k l hi hj hk hl q
    obtain ⟨ij,ik,il,jk,jl,kl⟩ := ht.dist q
    apply Dendro.outer f D U _ (hm (ba hi) (ba hj) (ba hk) (ba hl) q)
    exact ⟨fun e => ij (sep hi hj e),fun e => ik (sep hi hk e),fun e => il (sep hi hl e),
      fun e => jk (sep hj hk e),fun e => jl (sep hj hl e),fun e => kl (sep hk hl e)⟩
  have hk (i : Fin n) : (Slice A f i).card ≤ b := by
    apply hu i
    · exact filter_subset_filter _ sub
    intro j k l m hj hh hl hv q
    exact (Dendro.inner f D U (mem_filter.mp hj).2 (mem_filter.mp hh).2
      (mem_filter.mp hl).2 (mem_filter.mp hv).2).mp
      (hm (mem_filter.mp hj).1 (mem_filter.mp hh).1 (mem_filter.mp hl).1 (mem_filter.mp hv).1 q)
  calc
    A.card = ∑ i ∈ A.image f, (Slice A f i).card :=
      card_eq_sum_card_fiberwise (f := f) (fun _ e => mem_image_of_mem f e)
    _ ≤ ∑ _i ∈ A.image f, b := sum_le_sum fun i _ => hk i
    _ = (A.image f).card * b := by simp
    _ ≤ a*b := Nat.mul_le_mul_right b (le.trans hb)

end UniversalFive
