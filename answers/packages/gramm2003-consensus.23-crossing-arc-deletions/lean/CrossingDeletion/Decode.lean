module
public import CrossingDeletion.Band
@[expose] public noncomputable section
namespace CrossingDeletion
open scoped Classical
open Finset
variable {s t : Word} {ka kb K i j u v : ℕ} {ps : List Pair} {p q : Pair}

variable {E : Finset Pair} {a b : List ℕ} {D U : Finset ℕ}

variable {f g : ℕ → Option ℕ} {X Y : Finset ℕ}


theorem Side.order (h : Side s t K ka f X) (hs : Valid s) (ht : Valid t)
    (hi : i ∈ s.pos) (hj : j ∈ s.pos) (hu : f i = some u) (hv : f j = some v) :
    i < j ↔ u < v := by
  by_cases he : near (2*K) (s.pos.idxOf i) (s.pos.idxOf j)
  · exact ((h.edges i hi j hj (.inl he) _ _ hu hv).1 he).1
  obtain ⟨ha,_,a⟩ := h.labels i hi u hu
  obtain ⟨hb,_,b⟩ := h.labels j hj v hv
  rw [← rank_lt hs.1 hi hj,← rank_lt ht.1 ha hb]
  unfold near at *
  omega

theorem Side.edge (h : Side s t K ka f X) (hi : i ∈ s.pos) (hj : j ∈ s.pos)
    (hu : f i = some u) (hv : f j = some v) (he : s.arc i j) : t.arc u v :=
  (h.edges i hi j hj (.inr (.inl he)) _ _ hu hv).2.1 he

def matched (s t : Word) (f g : ℕ → Option ℕ) :=
  (s.pos.toFinset ×ˢ t.pos.toFinset).filter fun p => f p.1 = some p.2 ∧ g p.2 = some p.1

theorem mem_matched :
    p ∈ matched s t f g ↔ p.1 ∈ s.pos ∧ p.2 ∈ t.pos ∧ f p.1 = some p.2 ∧ g p.2 = some p.1 := by
  simp [matched,and_assoc]

theorem account (hs : Valid s) (z : Pair → ℕ) (h : (gaps s f).card ≤ ka)
    (sub : ∀ i ∈ s.pos, ∀ j, f i = some j → i ∈ E.image z) :
    s.pos.length ≤ E.card + ka := by
  have a : s.pos.toFinset ⊆ E.image z ∪ gaps s f := by
    intro i hi
    cases he : f i with
    | none => exact mem_union_right _ (mem_filter.mpr ⟨hi,he⟩)
    | some j => exact mem_union_left _ (sub i (List.mem_toFinset.mp hi) j he)
  rw [← List.toFinset_card_of_nodup hs.nd]
  exact (card_le_card a).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le h))

theorem Banded.decode (h : Banded s t ka kb f g X Y) (hs : Valid s) (ht : Valid t) :
    Realizes s t (matched s t f g) ka kb := by
  refine ⟨fun p hp => ⟨(mem_matched.mp hp).1,(mem_matched.mp hp).2.1⟩,?_,?_,?_,?_,?_⟩
  · intro p hp q hq
    obtain ⟨a,_,b,_⟩ := mem_matched.mp hp
    obtain ⟨c,_,d,_⟩ := mem_matched.mp hq
    exact h.left.order hs ht a c b d
  · apply account hs Prod.fst h.left.budget
    intro i hi j he
    obtain ⟨hj,_,hij⟩ := h.left.labels i hi j he
    exact mem_image.mpr ⟨(i,j),mem_matched.mpr ⟨hi,hj,he,(h.across _ hi _ hj hij).1.mp he⟩,rfl⟩
  · apply account ht Prod.snd h.right.budget
    intro j hj i he
    obtain ⟨hi,_,hij⟩ := h.right.labels j hj i he
    exact mem_image.mpr ⟨(i,j),mem_matched.mpr ⟨hi,hj,(h.across _ hi _ hj hij.symm).1.mpr he,he⟩,rfl⟩
  · intro p hp
    obtain ⟨a,_,b,_⟩ := mem_matched.mp hp
    exact (h.left.labels _ a _ b).2.1
  intro p hp q hq
  obtain ⟨a,b,c,d⟩ := mem_matched.mp hp
  obtain ⟨w,x,y,z⟩ := mem_matched.mp hq
  exact ⟨h.left.edge a w c y,h.right.edge b x d z⟩

theorem band_criterion (s t : Word) (ka kb : ℕ) (hs : Valid s) (ht : Valid t) :
    Feasible s t ka kb ↔ instanceOK s t ka kb := by
  constructor
  · rintro ⟨ps,h⟩
    exact (h.rel hs ht).encode hs ht
  rintro ⟨_,_,_,_,h⟩
  exact (h.decode hs ht).feasible hs ht

end CrossingDeletion
