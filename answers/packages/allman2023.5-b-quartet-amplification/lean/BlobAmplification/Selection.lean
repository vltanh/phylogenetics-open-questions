module

public import BlobAmplification.Sharp
public import BlobAmplification.RootDefs

@[expose] public section

namespace BlobAmplification

variable {α : Type*} [DecidableEq α]

open Finset

variable {U X : Finset α} {T : Table α} {B : Finset (Finset α)} {a c d y b v : α}

omit [DecidableEq α] in
theorem quartets_mono (h : X ⊆ U) : quartets X ⊆ quartets U := by
  intro q hq
  obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hq
  exact mem_powersetCard.mpr ⟨hsub.trans h, hcard⟩

theorem Closed.restrict (h : Closed U T B) (hs : X ⊆ U) : Closed X T B :=
  fun S hS => h S (hS.trans hs)

theorem Matching.restrict (h : Matching U T) (hs : X ⊆ U) : Matching X T :=
  fun q hq => h q (quartets_mono hs hq)

theorem cross_row (ha : a ∈ X) (hy : y ∉ X) (hb : b ∈ X.erase a)
    (hv : v ∈ X.erase a) (hne : b ≠ v) :
    ({y,a,b,v} : Finset α) ∈ quartets (insert y X) := by
  obtain ⟨hba,hb⟩ := mem_erase.mp hb
  obtain ⟨hva,hv⟩ := mem_erase.mp hv
  have hs : ({a,b,v} : Finset α) ⊆ X := insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hv))
  have hy' : y ∉ ({a,b,v} : Finset α) := fun h => hy (hs h)
  refine mem_powersetCard.mpr ⟨insert_subset_insert y hs, ?_⟩
  rw [card_insert_of_notMem hy', card_triple_eq_three_iff.mpr ⟨hba.symm,hva.symm,hne⟩]

/-- `lem:pick` The selected taxon is among the candidates. -/
theorem champion_mem (T : Table α) (a y : α) (c : α) (l : List α) :
    champion T y a c l = c ∨ champion T y a c l ∈ l := by
  induction l generalizing c with
  | nil => simp [champion]
  | cons b l ih =>
    rw [champion, List.mem_cons]
    split
    · specialize ih b
      tauto
    · specialize ih c
      tauto

/-- `lem:pick` A property propagating along the comparison arcs follows from its value at the selected taxon. -/
theorem champion_forces (hT : Matching (insert y X) T) (ha : a ∈ X) (hy : y ∉ X)
    (P : α → Prop)
    (hstep : ∀ b ∈ X.erase a, ∀ v ∈ X.erase a, b ≠ v →
      ({y,v} : Finset α) ∉ T {a,y,b,v} → P b → P v)
    (hc : c ∈ X.erase a) (l : List α) (hl : ∀ b ∈ l, b ∈ X.erase a)
    (hh : P (champion T y a c l)) : P c ∧ ∀ b ∈ l, P b := by
  induction l generalizing c with
  | nil => exact ⟨hh, by simp⟩
  | cons b l ih =>
    have hb := hl b (by simp)
    have ht : ∀ v ∈ l, v ∈ X.erase a := fun v hv => hl v (List.mem_cons_of_mem _ hv)
    rw [champion] at hh
    by_cases hcb : c = b
    · subst b
      simp only [ite_self] at hh
      obtain ⟨h₁,h₂⟩ := ih hc ht hh
      exact ⟨h₁,List.forall_mem_cons.mpr ⟨h₁,h₂⟩⟩
    split at hh
    · rename_i h
      obtain ⟨h₁,h₂⟩ := ih hb ht hh
      have hq : ({a,y,c,b} : Finset α) ∈ quartets (insert y X) := by
        rw [insert_comm]
        exact cross_row ha hy hc hb hcb
      have hn := hT _ hq y (by simp) b (by simp) c (by simp) (Ne.symm hcb) h
      have hs : ({a,y,b,c} : Finset α) = {a,y,c,b} := by
        ext
        simp [or_comm]
      refine ⟨hstep b hb c hc (Ne.symm hcb) ?_ h₁,?_⟩
      · simpa [hs] using hn
      · exact List.forall_mem_cons.mpr ⟨h₁,h₂⟩
    · rename_i h
      obtain ⟨h₁,h₂⟩ := ih hc ht hh
      have h₃ := hstep _ hc _ hb hcb h h₁
      exact ⟨h₁, List.forall_mem_cons.mpr ⟨h₃,h₂⟩⟩
theorem attached_step (ha : a ∈ X) (hy : y ∉ X)
    (hc : c ∈ X.erase a)
    (hC : Closed (insert y X) T B) (hold : quartets X ⊆ B)
    (hz : ∃ z ∈ X.erase a, c ≠ z ∧ ({y,a,c,z} : Finset α) ∈ B)
    (hb : b ∈ X.erase a) (hv : v ∈ X.erase a) (hne : b ≠ v)
    (he : ({y,v} : Finset α) ∉ T {a,y,b,v})
    (h : b = c ∨ ({y,a,c,b} : Finset α) ∈ B) :
    v = c ∨ ({y,a,c,v} : Finset α) ∈ B := by
  by_cases hvc : v = c
  · exact Or.inl hvc
  by_cases done : ({y,a,c,v} : Finset α) ∈ B
  · exact Or.inr done
  right
  have hk : ∃ k ∈ X.erase a, k ≠ b ∧ k ≠ v ∧
      ({y,a,k,b} : Finset α) ∈ B ∧ (k = c ∨ b = c) := by
    by_cases hbc : b = c
    · subst b
      obtain ⟨z,hz,hcz,hr⟩ := hz
      have hzv : z ≠ v := by rintro rfl; exact done hr
      refine ⟨z,hz,hcz.symm,hzv,?_,Or.inr rfl⟩
      convert hr using 1
      ext x
      simp only [mem_insert, mem_singleton,or_comm,or_left_comm]
    have h := h.resolve_left hbc
    exact ⟨c,hc,Ne.symm hbc,Ne.symm hvc,h,Or.inl rfl⟩
  obtain ⟨k,hk,hkb,hkv,hq,heq⟩ := hk
  obtain ⟨hka,hk⟩ := mem_erase.mp hk
  obtain ⟨hba,hb⟩ := mem_erase.mp hb
  obtain ⟨hva,hv'⟩ := mem_erase.mp hv
  have hA : ({a,k,b} : Finset α) ⊆ X :=
    insert_subset ha (insert_subset hk (singleton_subset_iff.mpr hb))
  have hya : y ∉ ({a,k,b} : Finset α) := fun h => hy (hA h)
  have hva' : v ∉ ({a,k,b} : Finset α) := by simp [hva, hkv.symm, hne.symm]
  have hvq : ({v,a,k,b} : Finset α) ∈ B := by
    apply hold
    refine mem_powersetCard.mpr ⟨insert_subset hv' hA, ?_⟩
    rw [card_insert_of_notMem hva',
      card_triple_eq_three_iff.mpr ⟨hka.symm,hba.symm,hkb⟩]
  have hsub := fan_two (a := a) (b := k) (c := b)
    ⟨hka.symm,hba.symm,hkb⟩ (hA.trans (subset_insert y X)) hC
    (mem_insert_self y X) (mem_insert_of_mem hv') hya hva'
    (show y ≠ v from fun h => hy (h.symm ▸ hv')) hq hvq
    (Or.inr (by rw [insert_comm b y]; exact he))
  apply hsub
  refine mem_powersetCard.mpr ⟨?_,(mem_powersetCard.mp (cross_row ha hy hc hv (Ne.symm hvc))).2⟩
  rcases heq with rfl | rfl <;>
    simp [Finset.insert_subset_iff, singleton_subset_iff]
theorem seedRow_spec (ha : a ∈ X) (hy : y ∉ X)
    (hc : c ∈ X.erase a) (hd : d ∈ X.erase a) (hcd : c ≠ d)
    {old : List α} (ht : ∀ b ∈ old, b ∈ X.erase a) :
    ∃ z ∈ X.erase a, c ≠ z ∧ seedRow T y a c d old = {y,a,c,z} ∧
      seedRow T y a c d old ∈ quartets (insert y X) ∧
      (champion T y a c (d::old) = c ∨ champion T y a c (d::old) = z) := by
  let u := champion T y a c (d::old)
  have hu : u ∈ X.erase a := by
    rcases champion_mem T a y c (d::old) with he | he
    · exact (show u = c from he).symm ▸ hc
    · exact List.forall_mem_cons.mpr ⟨hd,ht⟩ u he
  unfold seedRow
  change ∃ z ∈ X.erase a, c ≠ z ∧
    ({y,a,c,if u = c then d else u} : Finset α) = {y,a,c,z} ∧
    ({y,a,c,if u = c then d else u} : Finset α) ∈ quartets (insert y X) ∧ (u = c ∨ u = z)
  by_cases h : u = c
  · rw [ite_eq_left h]
    exact ⟨d,hd,hcd,rfl,cross_row ha hy hc hd hcd,Or.inl h⟩
  rw [ite_eq_right h]
  exact ⟨u,hu,Ne.symm h,rfl,cross_row ha hy hc hu (Ne.symm h),Or.inr rfl⟩

/-- `lem:attach` One chosen seed joins a new taxon to a full family. -/
theorem one_step (hT : Matching (insert y X) T) (ha : a ∈ X) (hy : y ∉ X)
    (hc : c ∈ X.erase a) (hd : d ∈ X.erase a) (hcd : c ≠ d)
    {old : List α} (ht : ∀ b, b ∈ X.erase a ↔ b = c ∨ b = d ∨ b ∈ old)
    (hC : Closed (insert y X) T B) (hold : quartets X ⊆ B)
    (hseed : seedRow T y a c d old ∈ B) :
    quartets (insert y X) ⊆ B := by
  have htl : ∀ b ∈ old, b ∈ X.erase a := fun b h => (ht b).mpr (Or.inr (Or.inr h))
  obtain ⟨z,hz,hcz,he,_,hu⟩ := seedRow_spec (T := T) ha hy hc hd hcd htl
  rw [he] at hseed
  let P := fun b => b = c ∨ ({y,a,c,b} : Finset α) ∈ B
  have hf : P (champion T y a c (d :: old)) := by
    rcases hu with e | e
    · exact Or.inl e
    · exact Or.inr (e.symm ▸ hseed)
  have hz' : ∃ z ∈ X.erase a, c ≠ z ∧ ({y,a,c,z} : Finset α) ∈ B := ⟨z,hz,hcz,hseed⟩
  obtain ⟨hp,hq⟩ := champion_forces hT ha hy P
    (fun _ hb _ hv => attached_step ha hy hc hC hold hz' hb hv) hc
    (d::old) (List.forall_mem_cons.mpr ⟨hd,htl⟩) hf
  obtain ⟨hca,hcX⟩ := mem_erase.mp hc
  have hay : a ≠ y := fun h => hy (h ▸ ha)
  have hcy : c ≠ y := fun h => hy (h ▸ hcX)
  have hA : ({a,y,c} : Finset α) ⊆ insert y X := by simp [insert_subset_iff,ha,hcX]
  have outside (v : α) (h : v ∈ insert y X \ ({a,y,c} : Finset α)) :
      v ∈ X.erase a ∧ v ≠ c := by
    obtain ⟨hv,hv'⟩ := mem_sdiff.mp h
    simp only [mem_insert, mem_singleton] at hv hv'
    rw [mem_erase]
    tauto
  apply fan_forces ⟨hay,hca.symm,hcy.symm⟩ hA hC
  · intro q hq'
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hq'
    obtain ⟨hv,hvc⟩ := outside v hv
    have h' := ((ht v).mp hv).resolve_left hvc
    have h := (hq v (List.mem_cons.mpr h')).resolve_left hvc
    convert h using 1
    ext x
    simp only [mem_insert,mem_singleton,or_comm,or_left_comm]
  intro v hv w hw hvw
  left
  obtain ⟨hv,hvc⟩ := outside v hv
  obtain ⟨hw,hwc⟩ := outside w hw
  have hv' := (mem_erase.mp hv).2
  have hw' := (mem_erase.mp hw).2
  have hav := (mem_erase.mp hv).1.symm
  have haw := (mem_erase.mp hw).1.symm
  apply hold
  refine mem_powersetCard.mpr ⟨by simp [insert_subset_iff,ha,hcX,hv',hw'], ?_⟩
  rw [card_insert_of_notMem (by simp [Ne.symm hca,hav,haw]),
    card_triple_eq_three_iff.mpr ⟨hvc.symm,hwc.symm,hvw⟩]

end BlobAmplification
