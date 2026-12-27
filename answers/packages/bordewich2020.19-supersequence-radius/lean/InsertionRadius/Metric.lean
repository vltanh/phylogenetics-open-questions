module
public import InsertionRadius.Defs
@[expose] public noncomputable section
namespace InsertionRadius
open Finset

variable {l m : ℕ} {a : Pairs} {x y : Text} {p : ℕ × ℕ}

theorem optimal (l m) (x y) : ∃ a, aligned l m a ∧ edit l m x y = expense l m x y a := by
  classical
  obtain ⟨u,h,e⟩ := mem_image.mp (min'_mem (costs l m x y) (costs_ne ..))
  exact ⟨u,(mem_filter.mp h).2,e.symm⟩

theorem edit_le (h : aligned l m a) (x y) : edit l m x y ≤ expense l m x y a := by
  classical
  apply min'_le
  exact mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_powerset.mpr h.1,h⟩,rfl⟩

theorem aligned.bounds (h : aligned l m a) (hp : p ∈ a) : p.1 < l ∧ p.2 < m :=
  ⟨mem_range.mp (mem_product.mp (h.1 hp)).1,mem_range.mp (mem_product.mp (h.1 hp)).2⟩

theorem aligned.left (h : aligned l m a) : Set.InjOn Prod.fst (↑a : Set (ℕ × ℕ)) := by
  intro u hu v hv e
  have := h.2 u hu v hv
  have := h.2 v hv u hu
  exact Prod.ext e (by omega)

theorem aligned.right (h : aligned l m a) : Set.InjOn Prod.snd (↑a : Set (ℕ × ℕ)) := by
  intro u hu v hv e
  have := h.2 u hu v hv
  have := h.2 v hv u hu
  exact Prod.ext (by omega) e

theorem count_by {α : Type} {s : Finset α} {n : ℕ} (f : α → ℕ)
    (bound : ∀ x ∈ s, f x < n) (inj : Set.InjOn f (↑s : Set α)) : s.card ≤ n := by
  simpa using card_le_card_of_injOn (t:=range n) f
    (fun u hu => mem_range.mpr (bound u hu)) inj

theorem aligned.size (h : aligned l m a) : a.card ≤ l ∧ a.card ≤ m :=
  ⟨count_by Prod.fst (fun _ z => (h.bounds z).1) h.left,
   count_by Prod.snd (fun _ z => (h.bounds z).2) h.right⟩

theorem aligned.straight (h : aligned m m a) (full : a.card = m) (hp : p ∈ a) :
    p.1 = p.2 := by
  have inj1 {b} (hb : b ⊆ a) : Set.InjOn Prod.fst (↑b : Set (ℕ × ℕ)) :=
    fun _ u _ v => h.left (hb u) (hb v)
  have inj2 {b} (hb : b ⊆ a) : Set.InjOn Prod.snd (↑b : Set (ℕ × ℕ)) :=
    fun _ u _ v => h.right (hb u) (hb v)
  let B := a.filter fun z => z.1 < p.1
  let D := a.filter fun z => ¬ z.1 < p.1
  have bc : B.card + D.card = m := (card_filter_add_card_filter_not ..).trans full
  have b1 : B.card ≤ p.1 := count_by Prod.fst (fun _ u => (mem_filter.mp u).2)
    (inj1 (filter_subset ..))
  have b2 : B.card ≤ p.2 := count_by Prod.snd (fun z u =>
    (h.2 z (mem_filter.mp u).1 p hp).mp (mem_filter.mp u).2) (inj2 (filter_subset ..))
  have lo (z) (u : z ∈ D) : p.1 ≤ z.1 ∧ p.2 ≤ z.2 := by
    obtain ⟨v,n⟩ := mem_filter.mp u
    exact ⟨le_of_not_gt n,le_of_not_gt (mt (h.2 _ v _ hp).mpr n)⟩
  have d1 : D.card ≤ m-p.1 := by
    apply count_by (fun z => z.1-p.1)
    · intro z u
      have := lo z u
      have := h.bounds (mem_filter.mp u).1
      omega
    intro u hu v hv eq
    have := lo u hu
    have := lo v hv
    exact inj1 (b:=D) (filter_subset ..) hu hv (by dsimp at eq; omega)
  have d2 : D.card ≤ m-p.2 := by
    apply count_by (fun z => z.2-p.2)
    · intro z u
      have := lo z u
      have := h.bounds (mem_filter.mp u).1
      omega
    intro u hu v hv eq
    have := lo u hu
    have := lo v hv
    exact inj2 (b:=D) (filter_subset ..) hu hv (by dsimp at eq; omega)
  have := h.bounds hp
  omega

theorem accounting (h : aligned l m a) (x y) :
    expense l m x y a + a.card + (exactPairs x y a).card = l + m := by
  have := h.size
  have sub : (exactPairs x y a).card ≤ a.card := card_filter_le ..
  unfold expense;omega

def along (d t : ℕ) := (range t).image fun i => (i,i+d)

theorem along_mem {i d t : ℕ} (h : i < t) : (i,i+d) ∈ along d t :=
  mem_image.mpr ⟨i,mem_range.mpr h,rfl⟩

theorem along_card (d t : ℕ) : (along d t).card = t := by
  unfold along
  rw [card_image_of_injective _ (by intro i j e;exact congrArg Prod.fst e),card_range]

theorem along_ok (d t : ℕ) (h : t+d ≤ m) : aligned m m (along d t) := by
  constructor
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    simp at hi ⊢
    omega
  intro p hp q hq
  obtain ⟨i,_,rfl⟩ := mem_image.mp hp
  obtain ⟨j,_,rfl⟩ := mem_image.mp hq
  simp

theorem diagonal (m : ℕ) (x y : Text) : edit m m x y ≤ m := by
  have h := along_ok 0 m (m:=m) le_rfl
  have := edit_le h x y
  have := accounting h x y
  have := along_card 0 m
  omega

theorem hit {i : ℕ} (hi : i < m) (eq : x i = y i) : edit m m x y + 1 ≤ m := by
  have h := along_ok 0 m (m:=m) le_rfl
  have nz : 0 < (exactPairs x y (along 0 m)).card := card_pos.mpr
    ⟨(i,i),mem_filter.mpr ⟨along_mem (d:=0) hi,eq⟩⟩
  have := edit_le h x y
  have := accounting h x y
  have := along_card 0 m
  omega

end InsertionRadius
