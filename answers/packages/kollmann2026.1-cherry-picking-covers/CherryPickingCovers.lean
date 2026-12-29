import Mathlib.Tactic

namespace CherryPickingCovers
open Finset
abbrev Taxa := Finset ℕ
abbrev Hierarchy := Finset Taxa
abbrev Step := ℕ×ℕ

/-- The two retained leaves share a parent in the induced phylogeny:
every clade separating them contains just its one retained member on that side. -/
def Cherry (H : Hierarchy) (D : Taxa) (x y : ℕ) : Prop :=
  x∈D ∧ y∈D ∧ x≠y ∧ ∀ C∈H, ¬(x∈C ↔ y∈C) → (C∩D).card≤1
instance (H : Hierarchy) (D : Taxa) (x y : ℕ) : Decidable (Cherry H D x y) := by
  unfold Cherry;infer_instance

theorem cherry_hereditary {H D A x y} (h:Cherry H D x y) (sub:A⊆D) (a:x∈A) (b:y∈A) : Cherry H A x y :=
  ⟨a,b,h.2.2.1,fun C cm sep=>(card_le_card (inter_subset_inter_left sub)).trans (h.2.2.2 C cm sep)⟩

/-- A shortest cherry-picking sequence of the full tree. Each effective
operation deletes its first taxon and the only terminal state is a singleton. -/
inductive Valid (H : Hierarchy) : Taxa → List Step → Prop
  | stop {D} (one : D.card=1) : Valid H D []
  | pick {D s x y} (cherry : Cherry H D x y) (tail : Valid H (D.erase x) s) : Valid H D ((x,y)::s)

def run (H : Hierarchy) : List Step → Taxa → Taxa
  | [],A => A
  | (x,y)::s,A => run H s (if Cherry H A x y then A.erase x else A)

def within (s : List Step) (A : Taxa) := s.countP fun e=>e.1∈A ∧ e.2∈A

theorem valid_length {H D s} (ok:Valid H D s) : s.length+1=D.card := by
  induction ok with
  | stop one => simpa using one.symm
  | pick h _ ih => rw [card_erase_of_mem h.1] at ih; have := card_pos.mpr (show Finset.Nonempty _ from ⟨_,h.1⟩);simp only [List.length_cons];omega

theorem valid_endpoints {H D s} (ok:Valid H D s) {e} (m:e∈s) : e.1∈D ∧ e.2∈D := by
  induction ok with
  | stop => simp at m
  | pick h _ ih =>
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨h.1,h.2.1⟩
    · exact ⟨mem_of_mem_erase (ih m).1,mem_of_mem_erase (ih m).2⟩

private theorem within_erase {H : Hierarchy} {D : Taxa} {s : List Step} {x : ℕ} (ok:Valid H (D.erase x) s) (A : Taxa) :
    within s (A.erase x)=within s A := by
  unfold within
  apply List.countP_congr
  intro e em
  obtain ⟨l,r⟩:=valid_endpoints ok em
  simp [mem_erase,(mem_erase.mp l).1,(mem_erase.mp r).1]

theorem within_mono (s : List Step) {A B : Taxa} (sub:A⊆B) : within s A ≤ within s B := by
  induction s with
  | nil => simp [within]
  | cons e s ih =>
    obtain ⟨x,y⟩:=e
    by_cases ax:x∈A <;> by_cases ay:y∈A <;> by_cases bx:x∈B <;> by_cases by':y∈B <;>
      simp_all [within,List.countP_cons] <;> first | omega | exact False.elim (bx (sub ax)) | exact False.elim (by' (sub ay))

theorem within_forest {H D s} (ok:Valid H D s) (A : Taxa) (ne:A.Nonempty) :
    within s A+1≤A.card := by
  induction ok generalizing A with
  | stop => simpa [within] using card_pos.mpr ne
  | @pick D s x y ch tail ih =>
    by_cases a:x∈A
    · by_cases b:y∈A
      · have remaining : y∈A.erase x := mem_erase.mpr ⟨ch.2.2.1.symm,b⟩
        have q:=ih _ ⟨_,remaining⟩
        rw [within_erase tail,card_erase_of_mem a] at q
        simpa [within,List.countP_cons,a,b] using (show within s A+1+1≤A.card by omega)
      · simpa [within,List.countP_cons,b] using ih A ne
    · simpa [within,List.countP_cons,a] using ih A ne

theorem run_sub (H : Hierarchy) (s : List Step) (A : Taxa) : run H s A⊆A := by
  induction s generalizing A with
  | nil => exact Subset.rfl
  | cons e s ih =>
    obtain ⟨x,y⟩:=e;rw [run]
    split
    · exact (ih _).trans (erase_subset ..)
    · exact ih _

theorem run_nonempty (H : Hierarchy) (s : List Step) {A : Taxa} (ne:A.Nonempty) : (run H s A).Nonempty := by
  induction s generalizing A with
  | nil => exact ne
  | cons e s ih =>
    obtain ⟨x,y⟩:=e;rw [run];apply ih
    split_ifs with h
    · exact ⟨y,mem_erase.mpr ⟨h.2.2.1.symm,h.2.1⟩⟩
    · exact ne

theorem few_deletions (H : Hierarchy) (s : List Step) (A : Taxa) :
    A.card ≤ (run H s A).card + within s A := by
  induction s generalizing A with
  | nil => simp [run,within]
  | cons e s ih =>
    obtain ⟨x,y⟩:=e
    rw [run];by_cases h:Cherry H A x y
    · rw [if_pos h]
      have l:=ih (A.erase x)
      rw [card_erase_of_mem h.1] at l
      have u:=within_mono s (erase_subset x A)
      have pos:=card_pos.mpr (show A.Nonempty from ⟨_,h.1⟩)
      have q:within ((x,y)::s) A=within s A+1 := by simp [within,List.countP_cons,h.1,h.2.1]
      omega
    · rw [if_neg h]
      have l:=ih A
      have q:within s A≤within ((x,y)::s) A := by simp [within,List.countP_cons]
      omega

/-- Operational version of Kollmann--Murakami--Suzuki, Lemma 3.3. The
cardinality test on internal pairs also applies on any nonempty restriction. -/
theorem reduces_iff {H D s} (ok:Valid H D s) (A : Taxa) (ne:A.Nonempty) (sub:A⊆D) :
    (run H s A).card=1 ↔ within s A+1=A.card := by
  constructor
  · intro one
    have lo:=few_deletions H s A;have hi:=within_forest ok A ne;omega
  · induction ok generalizing A with
    | stop => simp [run,within,eq_comm]
    | @pick D s x y ch tail ih =>
      intro eq
      by_cases a:x∈A
      · by_cases b:y∈A
        · have good:=cherry_hereditary ch sub a b
          rw [run,if_pos good]
          apply ih _ ⟨y,mem_erase.mpr ⟨ch.2.2.1.symm,b⟩⟩ (erase_subset_erase x sub)
          rw [within_erase tail,card_erase_of_mem a]
          have q : within ((x,y)::s) A=within s A+1 := by simp [within,List.countP_cons,a,b]
          omega
        · have copies : within ((x,y)::s) A=within s (A.erase x) := by
            rw [within_erase tail];simp [within,List.countP_cons,b]
          rw [copies] at eq
          by_cases nn:(A.erase x).Nonempty
          · have f:=within_forest tail _ nn
            rw [card_erase_of_mem a] at f;omega
          · have le:=run_sub H ((x,y)::s) A
            have n:=card_pos.mpr (run_nonempty H ((x,y)::s) ne)
            have zero:=card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp nn)
            rw [card_erase_of_mem a] at zero
            have q:=card_le_card le;omega
      · have ng : ¬Cherry H A x y := fun h=>a h.1
        rw [run,if_neg ng];apply ih A ne (fun i hi=>mem_erase.mpr ⟨fun eq=>a (eq ▸ hi),sub hi⟩)
        simpa [within,List.countP_cons,a] using eq

end CherryPickingCovers
