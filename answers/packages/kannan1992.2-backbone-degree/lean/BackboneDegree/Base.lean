module
public import BackboneDegree.Compatible
@[expose] public noncomputable section
namespace BackboneDegree
open Finset
open scoped Classical
variable {n k r : ℕ} {C : Fin k → Fin n → Fin r} {c : Fin n → Fin r} {s u : Finset (Fin n)}

open Shape
variable {t l b : Shape (Fin n)} {O : Finset (Fin r)} {f : List Bool → Fin r}

variable {o : Fin n} {H D E : Finset (Finset (Fin n))} {v : Finset (Fin n)}


theorem away_mem (C : Fin k → Fin n → Fin r) (o : Fin n) :
    univ.erase o ∈ backbone C o := mem_insert_self _ _

theorem sub_away (h : s ∈ backbone C o) : s ⊆ univ.erase o := by
  rcases mem_insert.mp h with he|h
  · exact he ▸ Subset.refl _
  rcases mem_union.mp h with h|h
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact singleton_subset_iff.mpr hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp h
  exact fun x hx => mem_erase.mpr
    ⟨fun eq => (mem_filter.mp hx).2 (congrArg (C j) eq),mem_univ _⟩

theorem taxon_mem {x : Fin n} (h : x ∈ s) (hs : s ∈ backbone C o) : {x} ∈ backbone C o :=
  mem_insert_of_mem (mem_union_left _ (mem_image.mpr ⟨x,sub_away hs h,rfl⟩))

theorem base_ne (hn : 3 ≤ n) (hs : s ∈ backbone C o) : s.Nonempty := by
  rcases mem_insert.mp hs with rfl|h
  · apply card_pos.mp
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    omega
  rcases mem_union.mp h with h|h
  · obtain ⟨x,_,rfl⟩ := mem_image.mp h
    exact singleton_nonempty _
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h
  have hc := (mem_filter.mp hj).2
  by_contra ht
  have sub : (univ.image (C j)) ⊆ {C j o} := by
    intro y hy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    exact mem_singleton.mpr (by
      by_contra he
      exact ht ⟨x,mem_filter.mpr ⟨mem_univ _,he⟩⟩)
  have := card_le_card sub
  rw [card_singleton,hc] at this
  omega

theorem binary_split (o : Fin n) (hn : o ∉ s)
    (hc : (univ.image c).card = 2) (h : (crosses c s).card ≤ 1) :
    nested (univ.filter fun x => c x ≠ c o) s := by
  let U := univ.filter fun x => c x ≠ c o
  by_cases hu : U ⊆ s
  · exact .inl hu
  by_cases hs : s ⊆ U
  · exact .inr (.inl hs)
  obtain ⟨x,hx,hx'⟩ := not_subset.mp hu
  obtain ⟨y,hy,hy'⟩ := not_subset.mp hs
  have eq : c y = c o := by simpa [U] using hy'
  have ho : c o ∈ crosses c s := mem_cross.mpr ⟨y,hy,o,hn,eq,rfl⟩
  refine .inr (.inr (disjoint_left.mpr ?_))
  intro z hz hzs
  have le : ((univ.image c).erase (c o)).card ≤ 1 := by
    rw [card_erase_of_mem (mem_image_of_mem _ (mem_univ _)),hc]
  have he : c z = c x := card_le_one.mp le _
    (mem_erase.mpr ⟨(mem_filter.mp hz).2,mem_image_of_mem _ (mem_univ _)⟩) _
    (mem_erase.mpr ⟨(mem_filter.mp hx).2,mem_image_of_mem _ (mem_univ _)⟩)
  have hc' : c x ∈ crosses c s := mem_cross.mpr ⟨z,hzs,x,hx',he,rfl⟩
  exact (mem_filter.mp hx).2 (card_le_one.mp h _ hc' _ ho)

theorem base_nested (h : s ⊆ univ.erase o) (ha : Allowed C s)
    (hu : u ∈ backbone C o) : nested u s := by
  rcases mem_insert.mp hu with rfl|hu
  · exact .inr (.inl h)
  rcases mem_union.mp hu with hu|hu
  · obtain ⟨_,_,rfl⟩ := mem_image.mp hu
    exact singleton_nested
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
  exact binary_split o (fun hm => (mem_erase.mp (h hm)).1 rfl) (mem_filter.mp hj).2 (ha j)

theorem base_clade (hn : 3 ≤ n) (ht : Topology Fin.val (univ.erase o) t)
    (hc : ∀ j, Convex (C j) o t) (hs : s ∈ backbone C o) : s ∈ t.clades := by
  have he : taxa t = univ.erase o := ht.2.1
  apply displayed (base_ne hn hs) (he.symm ▸ sub_away hs)
  intro a ha
  exact base_nested (by rw [← he]; exact clade_sub ha) ((all_edges ht).mp hc a ha) hs

theorem reject_crossing {n k r : Nat} (hn : 3 ≤ n) (C : Fin k → Fin n → Fin r) (o : Fin n)
    (h : ¬Laminar (backbone C o) ∨ ∃ a ∈ backbone C o, ¬Allowed C a) :
    globalCount C o = 0 := by
  let T := {t : Shape (Fin n) // Topology Fin.val (univ.erase o) t ∧ ∀ j, Convex (C j) o t}
  have : IsEmpty T := by
    constructor
    rintro ⟨t,ht,hc⟩
    have h1 := fun {s} (hs : s ∈ backbone C o) => base_clade hn ht hc hs
    rcases h with nl|⟨s,hs,na⟩
    · exact nl (fun _ hs _ hu => clade_pair ht.1 (h1 hs) (h1 hu))
    exact na ((all_edges ht).mp hc _ (h1 hs))
  change Nat.card T = 0
  simp

def refines (C : Fin k → Fin n → Fin r) (H : Finset (Finset (Fin n))) (s : Finset (Fin n)) :=
  Allowed C s ∧ ∀ u ∈ H, nested u s

theorem global_refines (C : Fin k → Fin n → Fin r) (o : Fin n) :
    globalCount C o = countShapes Fin.val (univ.erase o) (refines C (backbone C o)) := by
  unfold globalCount countShapes
  congr 2
  funext t
  refine propext ⟨fun ⟨ht,hc⟩ => ⟨ht,fun a ha => ?_⟩,
    fun ⟨ht,h⟩ => ⟨ht,(all_edges ht).mpr fun a ha => (h a ha).1⟩⟩
  have he : taxa t = univ.erase o := ht.2.1
  have h := (all_edges ht).mp hc a ha
  exact ⟨h,fun u hu => base_nested (by rw [← he]; exact clade_sub ha) h hu⟩

end BackboneDegree
