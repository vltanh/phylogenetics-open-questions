module
public import GeodesicSharing.Rings
@[expose] public noncomputable section
namespace GeodesicSharing
open scoped NNReal ENNReal Classical
open Finset

variable {D : SplitData} {v x y z : V} {i : ℕ} {p : Pair}

theorem ends.same_index (m : p ∈ swaps D v) (k : ends p x y) :
    ∃ j ∈ delta x v, j ∈ delta y v := by
  obtain ⟨j,_,a⟩ := mem_biUnion.mp m
  obtain ⟨_,c,d⟩ := swap_ends a
  rcases k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨j,c,d⟩
  exact ⟨j,d,c⟩

theorem Oct.neighbors (o : Oct D v D.coords) (s : v ⊆ D.coords)
    (h : x ∈ D.X) (i : ℕ) : ∃ B : Finset V, B.card ≤ 2 ∧
      ∀ p ∈ swaps D v, ∀ y, ends p x y → i ∈ delta x y → y ∈ B := by
  by_cases m : i ∈ delta x v
  · have card : ((delta x v).erase i).card = 1 := by rw [card_erase_of_mem m,o.row s h]
    obtain ⟨j,k⟩ := card_eq_one.mp card
    have a := (mem_erase.mp (show j ∈ (delta x v).erase i by simp [k])).2
    have n := delta_sub (D.contained _ h) s a
    have b : x ∈ ringAt D v j := mem_filter.mpr ⟨h,a⟩
    refine ⟨(ringAt D v j).erase x,by rw [card_erase_of_mem b,o.ring_size s n],?_⟩
    intro p l y w t
    obtain ⟨_,hy,d⟩ := w.mem (swaps_sub l)
    obtain ⟨r,g,u⟩ := w.same_index l
    have ne : r ≠ i := by rintro rfl;simp only [mem_delta] at m u t;tauto
    have eq := mem_erase.mpr ⟨ne,g⟩
    rw [k,mem_singleton] at eq
    exact mem_erase.mpr ⟨d.symm,mem_filter.mpr ⟨hy,eq ▸ u⟩⟩
  refine ⟨(delta x v).image fun j => delta {i,j} v,card_image_le.trans (o.row s h).le,?_⟩
  intro p l y w t
  obtain ⟨_,hy,_⟩ := w.mem (swaps_sub l)
  obtain ⟨j,g,u⟩ := w.same_index l
  have a : i ∈ delta y v := by simp only [mem_delta] at m t ⊢;tauto
  have n : i ≠ j := fun e => m (e.symm ▸ g)
  refine mem_image.mpr ⟨j,g,?_⟩
  rw [← o.unique_row s hy a u n]
  ext b;simp only [mem_delta];tauto

theorem Oct.double (o : Oct D v D.coords) (s : v ⊆ D.coords) :
    doubleLoad (hamming D.w) (swaps D v) := by
  intro p a q b r c ab ac bc F i j k
  obtain ⟨x,y,z,w,u,t,l⟩ := cut_star (o.meet s a b ab) (o.meet s a c ac) (o.meet s b c bc) i j k
  have p1 := swaps_sub a
  have q1 := swaps_sub b
  have r1 := swaps_sub c
  obtain ⟨hx,hy,_⟩ := u.mem p1
  have hz := (t.mem q1).2.1
  have hw := (l.mem r1).2.1
  obtain ⟨m,e,f,g⟩ := shared_bit hx hy hz hw (u.shared t ab) (u.shared l ac) (t.shared l bc)
  obtain ⟨B,n,d⟩ := o.neighbors s hx m
  apply n.not_gt
  exact two_lt_card.mpr ⟨y,d p a _ u e,z,d q b _ t f,w,d r c _ l g,
    u.distinct t p1 q1 ab.1,u.distinct l p1 r1 ac.1,t.distinct l q1 r1 bc.1⟩

theorem Oct.underlying (o : Oct D v D.coords) (s : v ⊆ D.coords) :
    GeodesicSharing.underlying D.X (hamming D.w) ⊆ swaps D v := by
  rintro ⟨x,y⟩ a
  obtain ⟨m,l⟩ := mem_filter.mp a
  obtain ⟨i,j,h⟩ := mem_pairs.mp m
  change x ∈ D.X at i
  change y ∈ D.X at j
  by_cases k : (delta x v ∩ delta y v).Nonempty
  · obtain ⟨e,t⟩ := k
    obtain ⟨u,w⟩ := mem_inter.mp t
    exact mem_biUnion.mpr ⟨e,delta_sub (D.contained _ i) s u,mem_pairs.mpr
      ⟨mem_filter.mpr ⟨i,u⟩,mem_filter.mpr ⟨j,w⟩,h⟩⟩
  have dis : ∀ e ∈ delta x v, e ∉ delta y v :=
    fun e b t => k ⟨e,mem_inter.mpr ⟨b,t⟩⟩
  obtain ⟨r,p⟩ := card_pos.mp (show 0 < (delta x v).card by rw [o.row s i];norm_num)
  obtain ⟨t,q⟩ := card_pos.mp (show 0 < (delta y v).card by rw [o.row s j];norm_num)
  have ne : r ≠ t := fun e => dis r p (e.symm ▸ q)
  obtain ⟨z,b,eq⟩ := o.entry s (delta_sub (D.contained _ i) s p) (delta_sub (D.contained _ j) s q) ne
  have left : z ≠ x := by
    rintro rfl
    exact dis t (by simp [eq]) q
  have right : z ≠ y := by
    rintro rfl
    exact dis r p (by simp [eq])
  have sub : delta x z ⊆ delta x y := by
    intro e u
    have f : e ∈ delta z v ↔ e = r ∨ e = t := by rw [eq,mem_insert,mem_singleton]
    have no := dis e
    simp only [mem_delta] at u f no p q ⊢
    grind
  exact False.elim ((l z b left right).ne (ham_add D.w sub).symm)

theorem octahedron (D : SplitData) (v : V) (s : v ⊆ D.coords) (o : Oct D v D.coords) :
    let d := hamming D.w
    ∃ G ⊆ skeleton D, realizes d (pairs D.X) G ∧ len G = opt d (pairs D.X) ∧
      len G = ↑(total d (swaps D v) / 2) := by
  obtain ⟨a,b⟩ := triangle_optimum D _ (o.tiling s) (o.double s)
  obtain ⟨G,i,h,m⟩ := host_exists ((skeleton_realizes D).sub (swaps_sub (v := v)))
  have r := restrict (skeleton_realizes D) (Subset.rfl : pairs D.X ⊆ pairs D.X) i
    (all_walks D.metric fun _ l => realized_walk h (o.underlying s l))
  refine ⟨G,i,r,le_antisymm ?_ (opt_le r),m.trans (a.trans b)⟩
  rw [m,a]
  apply le_sInf
  rintro _ ⟨H,u,rfl⟩
  exact opt_le (u.sub swaps_sub)

end GeodesicSharing
