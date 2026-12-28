module

public import BlobAmplification.ScanDefs
public import BlobAmplification.Closure

@[expose] public section

namespace BlobAmplification

variable {α : Type*} [DecidableEq α]

open Finset

variable {U C q : Finset α} {T : Table α}
    {seeds blocks B : Finset (Finset α)} {x y z : α}

/-- `lem:word` Each bit of the packed result tests the exact rule and output condition. -/
theorem word_iff {w : ℕ} (i : Fin w) {u v t : α}
    (h : q.erase x = {u,v,t})
    (live : BitVec w) (row cut : α → BitVec w)
    (hlive : live.getLsbD i.val = true ↔ y ∈ C \ q)
    (hrow : ∀ a, (row a).getLsbD i.val = true ↔ swapRow q a y ∈ B)
    (hcut : ∀ a, (cut a).getLsbD i.val = true ↔
      ({x,y} : Finset α) ∉ T (swapRow q a y)) :
    (word live (row x) (row u) (row v) (row t) (cut u) (cut v) (cut t)).getLsbD i.val = true ↔
      y ∈ emit T B C q x u := by
  simp only [word, BitVec.getLsbD_and, BitVec.getLsbD_or,BitVec.getLsbD_not,
    Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    ← Bool.not_eq_true, hlive, hrow, hcut, i.isLt, true_and, emit, mem_filter, h,
    exists_mem_insert,mem_singleton,exists_eq_left]
  simp only [and_assoc,or_assoc]

theorem fresh_iff {p : Finset α} :
    p ∈ fresh T B blocks q ↔ ∃ C ∈ blocks, ∃ x ∈ q, ∃ z ∈ q.erase x,
      ∃ y ∈ emit T B C q x z, swapRow q z y = p := by
  simp only [fresh,mem_biUnion,mem_image]

/-- `lem:scan` A scan reports only missing rows. -/
theorem fresh_unseen {p : Finset α} (h : p ∈ fresh T B blocks q) : p ∉ B := by
  obtain ⟨_,_,_,_,_,_,_,hy,rfl⟩ := fresh_iff.mp h
  exact (mem_filter.mp hy).2.2.2

/-- `lem:scan` Every reported row is forced in any closed extension. -/
theorem fresh_sound (hc : Closed U T seeds) (hs : B ⊆ seeds)
    (hb : blocks.biUnion id ⊆ U) (hq : q ∈ quartets U) (hk : q ∈ B) :
    fresh T B blocks q ⊆ seeds := by
  intro p hp
  obtain ⟨C,hC,x,hx,z,hz,y,he,rfl⟩ := fresh_iff.mp hp
  obtain ⟨hy,hB,⟨v,hv,hw⟩,_⟩ := mem_filter.mp he
  obtain ⟨hyC,hyq⟩ := mem_sdiff.mp hy
  obtain ⟨_,hzq⟩ := mem_erase.mp hz
  obtain ⟨hvx,hvq⟩ := mem_erase.mp hv
  obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hq
  have hyU := hb (mem_biUnion.mpr ⟨C,hC,hyC⟩)
  have hF : (insert y q).card = 5 := by rw [card_insert_of_notMem hyq,hcard]
  have ne (i) (hi : i ∈ q) : y ≠ i := fun h => hyq (h.symm ▸ hi)
  apply hc (insert y q) (insert_subset hyU hsub) hF x
    (mem_insert_of_mem hx) y (mem_insert_self _ _) (ne x hx).symm
  · rw [erase_insert_of_ne (ne x hx)]
    exact hs hB
  · rw [erase_insert hyq]
    exact hs hk
  · refine ⟨v,mem_insert_of_mem hvq,hvx,(ne v hvq).symm,?_⟩
    rw [erase_insert_of_ne (ne v hvq)]
    exact hw.imp_left (fun h => hs h)
  · unfold swapRow
    refine mem_powersetCard.mpr ⟨insert_subset_insert y (erase_subset z q),?_⟩
    rw [card_insert_of_notMem (fun h => hyq (mem_of_mem_erase h)),
      card_erase_of_mem hzq,hcard]
theorem row_erase {r F : Finset α} (hf : F.card = 5) (hr : r ∈ quartets F) :
    ∃ z ∈ F, r = F.erase z := by
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hr
  have h : ¬F ⊆ r := by intro he; have := card_le_card he; omega
  obtain ⟨z,hz,hz'⟩ := not_subset.mp h
  refine ⟨z,hz,eq_of_subset_of_card_le ?_ ?_⟩
  · exact fun _ hq => mem_erase.mpr ⟨by rintro rfl; exact hz' hq,hs hq⟩
  rw [card_erase_of_mem hz,hf,hc]

theorem swap_erase {F : Finset α} (hy : y ∈ F) (hne : x ≠ y) :
    swapRow (F.erase y) x y = F.erase x := by
  unfold swapRow
  rw [erase_right_comm,insert_erase (mem_erase.mpr ⟨hne.symm,hy⟩)]

/-- `lem:scan` The last processed premise covers the entire five-set. -/
theorem advance_complete {F : Finset α} {r : Scan α}
    (hb : r.known ⊆ quartets (blocks.biUnion id)) (hf : F.card = 5)
    (hy : y ∈ F) (hx : x ∈ F) (hne : x ≠ y)
    (hQ : F.erase y ∈ r.known) (hR : F.erase x ∈ r.known)
    (hw : ∃ v ∈ F, v ≠ x ∧ v ≠ y ∧
      (F.erase v ∈ r.known ∨ ({x,y} : Finset α) ∉ T (F.erase v))) :
    quartets F ⊆ (advance T blocks r (F.erase y)).known := by
  intro p hp
  change p ∈ r.known ∪ fresh T r.known blocks (F.erase y)
  by_cases hk : p ∈ r.known
  · exact mem_union_left _ hk
  obtain ⟨z,hz,rfl⟩ := row_erase hf hp
  have hzx : z ≠ x := by rintro rfl; exact hk hR
  have hzy : z ≠ y := by rintro rfl; exact hk hQ
  have hya := (mem_powersetCard.mp (hb hR)).1 (mem_erase.mpr ⟨hne.symm,hy⟩)
  obtain ⟨C,hC,hyC⟩ := mem_biUnion.mp hya
  apply mem_union_right
  apply fresh_iff.mpr
  refine ⟨C,hC,x,mem_erase.mpr ⟨hne,hx⟩,z,
    mem_erase.mpr ⟨hzx,mem_erase.mpr ⟨hzy,hz⟩⟩,y,?_,swap_erase hy hzy⟩
  obtain ⟨v,hv,hvx,hvy,hc⟩ := hw
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hyC,notMem_erase _ _⟩,?_,?_,?_⟩
  · rwa [swap_erase hy hne]
  · exact ⟨v,mem_erase.mpr ⟨hvx,mem_erase.mpr ⟨hvy,hv⟩⟩,by rwa [swap_erase hy hvy]⟩
  rwa [swap_erase hy hzy]

end BlobAmplification
