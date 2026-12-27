module
public import GeodesicSharing.Bits
@[expose] public noncomputable section
namespace GeodesicSharing
open scoped NNReal ENNReal Classical
open Finset

variable {D : SplitData} {v c : V} {t a b i j k l : ℕ}

def Seen (D : SplitData) (v c : V) (t : ℕ) (p : Prop) (A : V) : Prop :=
  ∃ x ∈ D.X, (t ∈ delta x v ↔ p) ∧ delta x v ∩ c = A

def Sparse (F : V → Prop) (A B C D : V) :=
  (F A → F B → False) ∧ (F A → F C → False) ∧ (F A → F D → False) ∧
  (F B → F C → False) ∧ (F B → F D → False) ∧ (F C → F D → False)

def CrossRule (F J : V → Prop) (A B C D E G : V) :=
  F A → F B → Sparse J C D E G

theorem flip_shows {x y z w A B C E : V} (m : i ∈ c)
    (a : delta x v ∩ c = A) (b : delta y v ∩ c = B)
    (h : delta z v ∩ c = C) (k : delta w v ∩ c = E)
    (q : shows i A B C E) : shows i x y z w := by
  rw [← a,← b,← h,← k] at q
  simp only [shows,mem_inter,m,mem_delta,and_true] at *
  tauto

theorem reject {p q : Prop} (s : c ⊆ D.coords) (mt : t ∈ D.coords) (ne : ¬(p ↔ q))
    {A B C E : V} (u : Seen D v c t p A) (w : Seen D v c t p B)
    (ra : a ∈ c) (rb : b ∈ c) (sa : shows a A C B E) (sb : shows b A E B C)
    (r : Seen D v c t q C) (z : Seen D v c t q E) : False := by
  obtain ⟨x,hx,tx,ax⟩ := u
  obtain ⟨y,hy,ty,by'⟩ := w
  obtain ⟨k,hk,tk,ck⟩ := r
  obtain ⟨l,hl,tl,el⟩ := z
  apply D.weak x hx y hy k hk l hl
  refine ⟨⟨t,mt,?_⟩,⟨a,s ra,flip_shows ra ax ck by' el sa⟩,⟨b,s rb,flip_shows rb ax el by' ck sb⟩⟩
  simp only [shows,mem_delta] at *
  grind

theorem rule {p q : Prop} (s : c ⊆ D.coords) (mt : t ∈ D.coords) (ne : ¬(p ↔ q))
    (mi : i ∈ c) (mj : j ∈ c) (mk : k ∈ c) (ml : l ∈ c)
    (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) :
    CrossRule (Seen D v c t p) (Seen D v c t q)
      {i,j} {k,l} {i,k} {i,l} {j,k} {j,l} := by
  intro u w
  refine ⟨reject s mt ne u w ml mk ?_ ?_,reject s mt ne u w mi mj ?_ ?_,
    reject s mt ne u w mi mj ?_ ?_,reject s mt ne u w mi mj ?_ ?_,
    reject s mt ne u w mi mj ?_ ?_,reject s mt ne u w ml mk ?_ ?_⟩ <;>
    simp only [shows,mem_insert,mem_singleton] <;> grind

theorem gate_cases {A : V} (e : c = {i,j,k,l})
    (m : A ⊆ c) (h : A.card = 2) :
    A = {i,j} ∨ A = {k,l} ∨ A = {i,k} ∨ A = {j,l} ∨ A = {i,l} ∨ A = {j,k} := by
  obtain ⟨a,b,n,rfl⟩ := card_eq_two.mp h
  have x := m (mem_insert_self ..)
  have y := m (mem_insert_of_mem (mem_singleton_self b))
  simp only [e,mem_insert,mem_singleton] at x y
  have eq : ({a,b} : V) = {b,a} := by ext;simp [or_comm]
  rcases x with rfl|rfl|rfl|rfl <;> rcases y with rfl|rfl|rfl|rfl <;>
    first | contradiction | solve | simp | simp [eq]

theorem Oct.present (o : Oct D v c) (t : ℕ) (i' : i ∈ c) (j' : j ∈ c) (n : i ≠ j) :
    Seen D v c t False {i,j} ∨ Seen D v c t True {i,j} := by
  obtain ⟨x,m,h⟩ := o.gate (insert_subset i' (singleton_subset_iff.mpr j')) (card_pair n)
  by_cases k : t ∈ delta x v
  · exact .inr ⟨x,m,iff_true_intro k,h⟩
  exact .inl ⟨x,m,iff_false_intro k,h⟩

theorem different (D : SplitData) (v : V) (mt : t ∈ D.coords) (mi : i ∈ D.coords) (n : t ≠ i) :
    ∃ x ∈ D.X, ¬(t ∈ delta x v ↔ i ∈ delta x v) := by
  obtain ⟨⟨x,h,a⟩,⟨y,k,b⟩⟩ := D.distinctCuts t mt i mi n
  by_contra! m
  have c := m x h
  have e := m y k
  simp only [mem_delta] at *
  tauto

end GeodesicSharing
