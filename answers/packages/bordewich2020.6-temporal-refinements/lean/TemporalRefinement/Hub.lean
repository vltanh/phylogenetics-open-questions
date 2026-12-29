module

public import TemporalRefinement.Clusters
public import TemporalRefinement.Star

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace TemporalRefinement

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}


def Hub (P : Profile) (z : ℕ) : Prop :=
  z ∈ P.taxa ∧ ∀ a ∈ P.taxa.erase z, {{a,z}} ∈ P.rows

theorem star_good {m : ℕ} (hm : 2 ≤ m) : good (starProfile m) := by
  have ht : m ∈ range (m+1) := mem_range.mpr (by omega)
  refine ⟨⟨m,ht⟩,(show (range m).Nonempty from ⟨0,mem_range.mpr (by omega)⟩).image _,?_⟩
  intro t ht'
  obtain ⟨a,ha,rfl⟩ := mem_image.mp ht'
  have hlt := mem_range.mp ha
  constructor
  · intro C hc
    have he : C = {a,m} := mem_singleton.mp hc
    have hcard : ({a,m} : Finset ℕ).card = 2 := card_eq_two.mpr ⟨a,m,ne_of_lt hlt,rfl⟩
    rw [he]
    refine ⟨insert_subset (mem_range.mpr (by omega)) (singleton_subset_iff.mpr ht),
      hcard.ge,?_⟩
    intro hn
    have heq : ({a,m} : Finset ℕ) = range (m+1) := hn
    rw [heq,card_range] at hcard
    omega
  intro C hc D hd
  rw [show C = {a,m} from mem_singleton.mp hc,show D = {a,m} from mem_singleton.mp hd]
  exact Or.inr (Or.inl Subset.rfl)

theorem star_hub (m : ℕ) : Hub (starProfile m) m := by
  refine ⟨mem_range.mpr (by omega),?_⟩
  intro y hy
  obtain ⟨hne,hm⟩ := mem_erase.mp hy
  have hh : y < m+1 := mem_range.mp hm
  exact mem_image.mpr ⟨y,mem_range.mpr (by omega),rfl⟩

theorem Hub.center (h : Hub P z) (u : Move m P z D) : P.taxa.erase z ⊆ D := by
  intro a ha
  obtain ⟨b,hb,hs⟩ := u.cover _ (h.2 a ha)
  have hbz := (mem_erase.mp (u.inside hb)).1
  have he := (hs {a,z} (mem_singleton_self _)).mp (mem_insert_of_mem (mem_singleton_self _))
  have hba := (mem_insert.mp he).resolve_right (fun hh => hbz (mem_singleton.mp hh))
  exact hba ▸ hb

theorem Hub.off (h : Hub P z) (u : Move m P x D) (hne : x ≠ z) :
    z ∈ D ∧ ∀ a ∈ P.taxa.erase z, a ≠ x → ∃ b ∈ D, b ≠ a ∧ b ≠ z := by
  constructor
  · obtain ⟨b,hb,hs⟩ := u.cover _ (h.2 x (mem_erase.mpr ⟨hne,u.live⟩))
    have he := (hs {x,z} (mem_singleton_self _)).mp (mem_insert_self _ _)
    exact mem_singleton.mp ((mem_insert.mp he).resolve_left
      (mem_erase.mp (u.inside hb)).1) ▸ hb
  intro a ha hn
  obtain ⟨b,hb,hs⟩ := u.cover _ (h.2 a ha)
  have he : b ∉ ({a,z} : Finset ℕ) := by
    intro hh
    have hh' := (hs {a,z} (mem_singleton_self _)).mpr hh
    exact hne (mem_singleton.mp ((mem_insert.mp hh').resolve_left hn.symm))
  exact ⟨b,hb,fun hba => he (mem_insert.mpr (Or.inl hba)),
    fun hbz => he (mem_insert_of_mem (mem_singleton.mpr hbz))⟩

theorem Hub.rim_charge (h : Hub P z) (u : Move m P x D) (hne : x ≠ z)
    (hn : 3 ≤ P.taxa.card) : 3 ≤ D.card := by
  have hzx := h.1
  have hsz : 0 < ((P.taxa.erase z).erase x).card := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hne,u.live⟩),card_erase_of_mem hzx]
    omega
  obtain ⟨a,ha⟩ := card_pos.mp hsz
  obtain ⟨hax,haz⟩ := mem_erase.mp ha
  obtain ⟨hz,ho⟩ := h.off u hne
  obtain ⟨b,hb,_,hbz⟩ := ho a haz hax
  obtain ⟨hbx,hbp⟩ := mem_erase.mp (u.inside hb)
  obtain ⟨c,hc,hcb,hcz⟩ := ho b (mem_erase.mpr ⟨hbz,hbp⟩) hbx
  have hsub : ({c,b,z} : Finset ℕ) ⊆ D := insert_subset hc
    (insert_subset hb (singleton_subset_iff.mpr hz))
  have hle := card_le_card hsub
  rw [card_insert_of_notMem (by simp [hcb,hcz]),card_eq_two.mpr ⟨_,_,hbz,rfl⟩] at hle
  exact hle

theorem Hub.preserve (h : Hub P z) (hne : x ≠ z) (hn : 4 ≤ P.taxa.card) :
    Hub (restrict P x) z := by
  refine ⟨mem_erase.mpr ⟨hne.symm,h.1⟩,?_⟩
  intro a ha
  obtain ⟨haz,hax⟩ := mem_erase.mp ha
  obtain ⟨hne',ha'⟩ := mem_erase.mp hax
  have hc : ({a,z} : Finset ℕ).card = 2 := card_eq_two.mpr ⟨_,_,haz,rfl⟩
  have hd : ({a,z} : Finset ℕ) ≠ P.taxa.erase x := by
    intro he
    by_cases hhx : x ∈ P.taxa
    · rw [he,card_erase_of_mem hhx] at hc
      omega
    rw [he,erase_eq_of_notMem hhx] at hc
    omega
  refine restrict_mem.mpr ⟨_,h.2 a (mem_erase.mpr ⟨haz,ha'⟩),?_⟩
  have he : x ∉ ({a,z} : Finset ℕ) := by simp [hne'.symm,hne]
  simp [prune,erase_eq_of_notMem he,hc,hd]

theorem hub_lower (h : Hub P z) (hs : Plays m P k) : P.taxa.card - 2 ≤ k := by
  induction hs with
  | done he => omega
  | @pick P x j k D hm ht hb ih =>
    by_cases hn : P.taxa.card ≤ 2
    · omega
    by_cases he : x = z
    · subst x
      have hc := card_le_card (h.center hm)
      rw [card_erase_of_mem h.1] at hc
      omega
    have hc := h.rim_charge hm he (by omega)
    by_cases hg : P.taxa.card ≤ 3
    · omega
    have hh := ih (h.preserve he (by omega))
    rw [restrict_taxa,card_erase_of_mem hm.live] at hh
    omega

theorem star_optimum {m : ℕ} (hm : 2 ≤ m) :
    Feasible false (starProfile m) (m-1) ∧ ∀ k, Feasible false (starProfile m) k → m-1 ≤ k := by
  have hp := star_good hm
  have hh := star_hub m
  have hc : (starProfile m).taxa.card = m+1 := card_range _
  constructor
  · let P := starProfile m
    let D := P.taxa.erase m
    have hs : D.card = m := by unfold D P;rw [card_erase_of_mem hh.1,hc];omega
    have hu : D.Nonempty := card_pos.mp (by omega)
    have hmove : Move false P m D := by
      refine ⟨hh.1,Subset.rfl,hu,by simp,?_⟩
      intro t ht
      obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
      have hlt := mem_range.mp ha
      refine ⟨a,mem_erase.mpr ⟨ne_of_lt hlt,mem_range.mpr (by omega)⟩,?_⟩
      intro C hc
      rw [show C = {a,m} from mem_singleton.mp hc]
      simp
    refine picks_to_network hp (.pick hmove (j := 0) ?_ (by omega))
    have hq := hmove.good hp
    have he : (restrict P m).rows = {∅} := by
      apply eq_singleton_iff_unique_mem.mpr
      have em (u : Row) (hu : u ∈ (restrict P m).rows) : u = ∅ := by
        obtain ⟨t,ht,rfl⟩ := restrict_mem.mp hu
        obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
        have hn := ne_of_lt (mem_range.mp ha)
        simp [prune,hn,hn.symm]
      obtain ⟨u,hu⟩ := hq.2.1
      exact ⟨em u hu ▸ hu,em⟩
    have eq : restrict P m = ⟨D,{∅}⟩ := by
      rw [← he]
      rfl
    rw [eq]
    exact one_row_plays (by simp [RowOk]) hu _
  intro k hk
  have hle := hub_lower hh (network_to_picks hp hk)
  omega

theorem star_binary_obstruction {m : ℕ} (hm : 3 ≤ m) (k : ℕ) :
    ¬ Feasible true (starProfile m) k := by
  intro h
  have hp : 2 ≤ m := by omega
  have hc : (starProfile m).taxa.card = m+1 := card_range _
  have hh := star_hub m
  cases network_to_picks (star_good hp) h with
  | done hn => omega
  | @pick _ x j _ D u _ _ =>
    have hle := u.binary rfl
    by_cases he : x = m
    · subst x
      have hge := card_le_card (hh.center u)
      rw [card_erase_of_mem hh.1] at hge
      omega
    have hge := hh.rim_charge u he (by omega)
    omega

end TemporalRefinement
