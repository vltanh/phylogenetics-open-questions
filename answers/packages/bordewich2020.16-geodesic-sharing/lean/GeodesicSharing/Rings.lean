module
public import GeodesicSharing.Incidence
@[expose] public noncomputable section
namespace GeodesicSharing
open scoped NNReal ENNReal Classical
open Finset

variable {D : SplitData} {v x y z t : V} {i j : ℕ} {p q : Pair}

def ringAt (D : SplitData) (v : V) (i : ℕ) := D.X.filter fun x => i ∈ delta x v
def swaps (D : SplitData) (v : V) := D.coords.biUnion fun i => pairs (ringAt D v i)

theorem Oct.row (o : Oct D v D.coords) (s : v ⊆ D.coords) (a : x ∈ D.X) :
    (delta x v).card = 2 := by
  have h := o.2.2.1 x a
  rwa [inter_eq_left.mpr (delta_sub (D.contained _ a) s)] at h

theorem Oct.entry (o : Oct D v D.coords) (s : v ⊆ D.coords)
    (a : i ∈ D.coords) (b : j ∈ D.coords) (n : i ≠ j) :
    ∃ x ∈ D.X, delta x v = {i,j} := by
  obtain ⟨x,m,h⟩ := o.gate (insert_subset a (singleton_subset_iff.mpr b)) (card_pair n)
  rw [inter_eq_left.mpr (delta_sub (D.contained _ m) s)] at h
  exact ⟨x,m,h⟩

theorem row_eq (a : delta x v = delta y v) : x = y := by
  ext i
  have m : i ∈ delta x v ↔ i ∈ delta y v := by rw [a]
  simp only [mem_delta] at m
  tauto

theorem Oct.unique_row (o : Oct D v D.coords) (s : v ⊆ D.coords)
    (a : x ∈ D.X) (b : i ∈ delta x v) (c : j ∈ delta x v) (n : i ≠ j) : delta x v = {i,j} :=
  (eq_of_subset_of_card_le (insert_subset b (singleton_subset_iff.mpr c))
    (by rw [o.row s a,card_pair n])).symm

theorem Oct.ring_size (o : Oct D v D.coords) (s : v ⊆ D.coords) (m : i ∈ D.coords) :
    (ringAt D v i).card = 3 := by
  have eq : (ringAt D v i).image (fun x => delta x v) =
      (D.coords.erase i).image (fun j => ({i,j} : V)) := by
    ext A
    constructor
    · intro a
      obtain ⟨x,b,rfl⟩ := mem_image.mp a
      obtain ⟨x',l⟩ := mem_filter.mp b
      have c : ((delta x v).erase i).card = 1 := by rw [card_erase_of_mem l,o.row s x']
      obtain ⟨j,r⟩ := card_eq_one.mp c
      obtain ⟨n,g⟩ := mem_erase.mp (show j ∈ (delta x v).erase i by rw [r];simp)
      exact mem_image.mpr ⟨j,mem_erase.mpr ⟨n,delta_sub (D.contained _ x') s g⟩,
        (o.unique_row s x' l g (Ne.symm n)).symm⟩
    intro a
    obtain ⟨j,b,rfl⟩ := mem_image.mp a
    obtain ⟨n,l⟩ := mem_erase.mp b
    obtain ⟨x,g,e⟩ := o.entry s m l (Ne.symm n)
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨g,by simp [e]⟩,e⟩
  have h := congrArg Finset.card eq
  rw [card_image_of_injective _ (fun _ _ h => row_eq h),card_image_of_injOn,
    card_erase_of_mem m,o.2.1] at h
  · exact h
  intro j a k _ eq
  change ({i,j} : V) = {i,k} at eq
  have u := (mem_erase.mp a).1
  have p : j ∈ ({i,k} : V) := by rw [← eq];simp
  simpa [u] using p

theorem swap_ends (m : p ∈ pairs (ringAt D v i)) :
    p ∈ pairs D.X ∧ i ∈ delta p.1 v ∧ i ∈ delta p.2 v := by
  obtain ⟨a,b,c⟩ := mem_pairs.mp m
  obtain ⟨h,k⟩ := mem_filter.mp a
  obtain ⟨j,u⟩ := mem_filter.mp b
  exact ⟨mem_pairs.mpr ⟨h,j,c⟩,k,u⟩

theorem swaps_sub : swaps D v ⊆ pairs D.X := by
  intro p a
  obtain ⟨_,_,i⟩ := mem_biUnion.mp a
  exact (swap_ends i).1

theorem Oct.tiling (o : Oct D v D.coords) (s : v ⊆ D.coords) :
    tiled D.X (swaps D v) := by
  refine ⟨D.coords.image (ringAt D v),?_,?_,?_⟩
  · intro t h
    obtain ⟨i,m,rfl⟩ := mem_image.mp h
    exact ⟨filter_subset ..,o.ring_size s m⟩
  · intro a h b k ne
    obtain ⟨i,m,rfl⟩ := mem_image.mp h
    obtain ⟨j,n,rfl⟩ := mem_image.mp k
    have ij : i ≠ j := fun e => ne (congrArg _ e)
    apply disjoint_left.mpr
    intro p u w
    obtain ⟨l,f,g⟩ := swap_ends u
    obtain ⟨_,a,b⟩ := swap_ends w
    obtain ⟨x,y,_⟩ := mem_pairs.mp l
    exact pair_ne l (row_eq ((o.unique_row s x f a ij).trans (o.unique_row s y g b ij).symm))
  ext p
  simp [swaps]

theorem meet_of_small {Y : Finset V} (s : Y.card = 3) (a : p ∈ pairs Y) (b : q ∈ pairs Y) :
    meets p q := by
  obtain ⟨i,j,_⟩ := mem_pairs.mp a
  obtain ⟨k,l,_⟩ := mem_pairs.mp b
  by_contra n
  have m : ({p.1,p.2,q.1,q.2} : Finset V).card = 4 :=
    card_eq_four.mpr ⟨_,_,_,_,pair_ne a,(not_or.mp n).1,(not_or.mp (not_or.mp n).2).1,
      (not_or.mp (not_or.mp (not_or.mp n).2).2).1,
      (not_or.mp (not_or.mp (not_or.mp n).2).2).2,pair_ne b,rfl⟩
  have w := card_le_card (insert_subset i (insert_subset j (insert_subset k (singleton_subset_iff.mpr l))))
  omega

theorem Oct.meet (o : Oct D v D.coords) (s : v ⊆ D.coords)
    (a : p ∈ swaps D v) (b : q ∈ swaps D v) (h : interacts (hamming D.w) p q) : meets p q := by
  obtain ⟨i,m,u⟩ := mem_biUnion.mp a
  obtain ⟨j,n,w⟩ := mem_biUnion.mp b
  by_cases ne : i = j
  · subst j;exact meet_of_small (o.ring_size s m) u w
  obtain ⟨l,ia,ib⟩ := swap_ends u
  obtain ⟨r,jc,jd⟩ := swap_ends w
  obtain ⟨x,y,_⟩ := mem_pairs.mp l
  obtain ⟨z,t,_⟩ := mem_pairs.mp r
  have no := no_separation x y z t h.2.1
  have left : j ∈ delta p.1 v ∨ j ∈ delta p.2 v := by
    by_contra! k
    apply no
    refine ⟨j,n,?_⟩
    simp only [mem_delta,shows] at jc jd k ⊢
    tauto
  have right : i ∈ delta q.1 v ∨ i ∈ delta q.2 v := by
    by_contra! k
    apply no
    refine ⟨i,m,?_⟩
    simp only [mem_delta,shows] at ia ib k ⊢
    tauto
  rcases left with g|g <;> rcases right with f|f
  · exact .inl (row_eq ((o.unique_row s x ia g ne).trans (o.unique_row s z f jc ne).symm))
  · exact .inr (.inl (row_eq ((o.unique_row s x ia g ne).trans (o.unique_row s t f jd ne).symm)))
  · exact .inr (.inr (.inl (row_eq ((o.unique_row s y ib g ne).trans (o.unique_row s z f jc ne).symm))))
  exact .inr (.inr (.inr (row_eq ((o.unique_row s y ib g ne).trans (o.unique_row s t f jd ne).symm))))

end GeodesicSharing
