import QuartetApplication
namespace QuartetSoundness.Cyclic
open Finset
set_option autoImplicit false

theorem fourOf_inj {n : ℕ} {e f : Fin 4 ↪o Fin n} (h : fourOf e=fourOf f) : e=f := by
  apply RelEmbedding.ext
  intro i
  fin_cases i
  · exact congrArg Four.a h
  · exact congrArg Four.b h
  · exact congrArg Four.c h
  · exact congrArg Four.d h

theorem delete_injective {n k : ℕ} (e : Fin (k+1) ↪o Fin n) : Function.Injective (deleteAt e) := by
  intro i j he
  have hh := congrArg taxa he
  rw [taxa_omit,taxa_omit] at hh
  exact e.injective ((erase_inj (taxa e) ((mem_taxa _ _).mpr ⟨i,rfl⟩)).mp hh)

theorem contained_iff_delete {n : ℕ} (e : Fin 5 ↪o Fin n) (v : Fin 4 ↪o Fin n) :
    taxa v ⊆ taxa e ↔ ∃ i, deleteAt e i = v := by
  constructor
  · intro hs
    have hc : (taxa e \ taxa v).card=1 := by rw [card_sdiff hs,taxa_card,taxa_card]
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (taxa e \ taxa v).card by omega)
    obtain ⟨i,hi⟩ := (mem_taxa e y).mp (mem_sdiff.mp hy).1
    refine ⟨i,taxa_inj (Finset.eq_of_subset_of_card_le ?_ ?_).symm⟩
    · rw [taxa_omit,hi]
      intro x hx
      exact mem_erase.mpr ⟨fun he => (mem_sdiff.mp hy).2 (he ▸ hx),hs hx⟩
    · simp
  · rintro ⟨i,rfl⟩
    rw [taxa_omit]
    exact erase_subset _ _

def oneEdit {n : ℕ} (v : Fin 4 ↪o Fin n) : System n := fun q => if q=fourOf v then 1 else 0

theorem oneEdit_bad_iff {n : ℕ} (v : Fin 4 ↪o Fin n) (e : Fin 5 ↪o Fin n) :
    restriction (oneEdit v) (fiveOf e) ∉ words ↔ taxa v ⊆ taxa e := by
  classical
  rw [contained_iff_delete]
  by_cases h : ∃ i, deleteAt e i=v
  · obtain ⟨i,rfl⟩ := h
    have hw : restriction (oneEdit (deleteAt e i)) (fiveOf e) =
        pack (fun j => if j=i then 1 else 0) := by
      rw [← pack_digit (restriction _ _)]
      apply congrArg pack
      funext j
      rw [row_digit]
      simp only [oneEdit]
      congr 1
      exact propext ⟨fun hh => delete_injective e (fourOf_inj hh),fun hh => by rw [hh]⟩
    have hu (i : Fin 5) : pack (fun j => if j=i then 1 else 0) ∉ words := by decide +revert
    rw [hw]
    exact iff_of_true (hu i) ⟨i,rfl⟩
  · have hw : restriction (oneEdit v) (fiveOf e) = (0,0,0,0,0) := by
      rw [← pack_digit (restriction _ _)]
      change pack _ = pack (fun _ => 0)
      apply congrArg pack
      funext j
      rw [row_digit]
      exact if_neg (fun he => h ⟨j,fourOf_inj he⟩)
    rw [hw]
    exact iff_of_false (fun hh => hh (by decide)) h

theorem oneEdit_bad_count {n : ℕ} (v : Fin 4 ↪o Fin n) :
    (badSet (oneEdit v)).card = n-4 := by
  classical
  have hh : badSet (oneEdit v) = ((univ : Finset (Fin n)).powersetCard 5).filter (taxa v ⊆ ·) := by
    ext s
    rw [badSet_mem,mem_filter]
    constructor
    · rintro ⟨e,rfl,he⟩
      exact ⟨mem_powersetCard.mpr ⟨subset_univ _,taxa_card e⟩,(oneEdit_bad_iff v e).mp he⟩
    · rintro ⟨h5,hsub⟩
      let e := s.orderEmbOfFin (mem_powersetCard.mp h5).2
      have hse : taxa e=s := taxa_order s _
      exact ⟨e,hse,(oneEdit_bad_iff v e).mpr (hse ▸ hsub)⟩
  rw [hh,supersets_card _ _ (subset_univ _) _ (by simp)]
  simp

theorem oneEdit_error_count {n : ℕ} (v : Fin 4 ↪o Fin n) :
    (errorSet (oneEdit v) (ordered n)).card = 1 := by
  classical
  apply card_eq_one.mpr
  refine ⟨taxa v,?_⟩
  ext s
  rw [errorSet_mem,mem_singleton]
  constructor
  · rintro ⟨e,rfl,h⟩
    by_contra hh
    have hne : fourOf e ≠ fourOf v := fun he => hh (congrArg taxa (fourOf_inj he))
    simp [oneEdit,ordered,hne] at h
  · rintro rfl
    exact ⟨v,rfl,by simp [oneEdit,ordered]⟩

theorem oneEdit_sharp {n : ℕ} (hn : 5 ≤ n) (v : Fin 4 ↪o Fin n) :
    (badSet (oneEdit v)).card = n-4 ∧ (errorSet (oneEdit v) (ordered n)).card = 1 ∧
    ∀ R : System n, TreeLike R → 1 ≤ (errorSet (oneEdit v) R).card := by
  refine ⟨oneEdit_bad_count _,oneEdit_error_count _,fun R hR => ?_⟩
  have hs := quartet_upper (oneEdit v) R hR
  rw [oneEdit_bad_count] at hs
  by_contra! hh
  rw [show (errorSet (oneEdit v) R).card = 0 by omega] at hs
  have hp : 0 < (n-4)*n.choose 4 := Nat.mul_pos (by omega) (Nat.choose_pos (by omega))
  omega

end QuartetSoundness.Cyclic
