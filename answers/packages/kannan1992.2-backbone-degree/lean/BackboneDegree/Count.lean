module
public import BackboneDegree.Forks
@[expose] public noncomputable section
namespace BackboneDegree
open Finset Shape
open scoped Classical
variable {α : Type} [DecidableEq α] {s u v : Finset α} {x y : α}
  {key : α → ℕ} {P : Finset α → Prop} {t l b : Shape α}


theorem diff_smaller (h : u ∈ halves s x) : s \ u ⊂ s :=
  (ssubset_iff_of_subset sdiff_subset).mpr ⟨x,
    (ssubset_def.mp (half_iff.mp h).1).1 (half_iff.mp h).2,
    fun hm => (mem_sdiff.mp hm).2 (half_iff.mp h).2⟩

theorem finite_trees (P : Finset α → Prop) (hk : Set.InjOn key (↑s : Set α)) :
    Finite (Trees key s P) := by
  induction sz : s.card using Nat.strong_induction_on generalizing s with
  | ind d ih =>
    subst d
    by_cases he : Nonempty (Trees key s P)
    · obtain ⟨t,ht⟩ := he
      have hm := taxa_ne t
      rw [ht.leaves] at hm
      obtain ⟨x,hx⟩ := hm
      by_cases hn : 1 < s.card
      · obtain ⟨e⟩ := fork_equiv hx hn hk ht.root
        have children' (u : ↥(halves s x)) :
            Finite (Trees key u.val P × Trees key (s \ u.val) P) := by
          have sub := (half_iff.mp u.2).1
          have left := ih _ (card_lt_card sub) (hk.mono (ssubset_def.mp sub).1) rfl
          have right := ih _ (card_lt_card (diff_smaller u.2)) (hk.mono sdiff_subset) rfl
          infer_instance
        let family (u : ↥(halves s x)) :
            Fintype (Trees key u.val P × Trees key (s \ u.val) P) := Fintype.ofFinite _
        let : Fintype (Choices key s P x) := by unfold Choices; infer_instance
        exact Finite.of_equiv _ e
      have hs := eq_singleton_iff_unique_mem.mpr
        ⟨hx,fun y hy => card_le_one.mp (Nat.le_of_not_gt hn) y hy x hx⟩
      subst s
      have : Subsingleton (Trees key {x} P) :=
        ⟨fun l b => Subtype.ext ((one_tip l.2).trans (one_tip b.2).symm)⟩
      infer_instance
    have : IsEmpty (Trees key s P) := ⟨fun z => he ⟨z⟩⟩
    infer_instance

theorem count_forks {α : Type} [DecidableEq α] (key : α → Nat) (s : Finset α)
    (P : Finset α → Prop) (a : α) (ha : a ∈ s) (hn : 1 < s.card)
    (hk : Set.InjOn key (s : Set α)) (hp : P s) :
    countShapes key s P = ∑ u ∈ s.powerset.filter (fun u => a ∈ u ∧ u ≠ s),
      countShapes key u P * countShapes key (s \ u) P := by
  obtain ⟨e⟩ := fork_equiv ha hn hk hp
  have child (u : ↥(halves s a)) :
      Finite (Trees key u.val P × Trees key (s \ u.val) P) := by
    have l := finite_trees P (hk.mono (ssubset_def.mp (half_iff.mp u.2).1).1)
    have b := finite_trees P (s := s \ u.val) (hk.mono sdiff_subset)
    infer_instance
  change Nat.card (Trees key s P) = ∑ u ∈ halves s a, _
  rw [← Nat.card_congr e,Nat.card_sigma,sum_subtype (halves s a) (fun _ => Iff.rfl)]
  exact sum_congr rfl (fun i _ => Nat.card_prod _ _)

theorem count_zero (key : α → ℕ) (h : ¬P s) : countShapes key s P = 0 := by
  have : IsEmpty (Trees key s P) := ⟨fun z => h z.2.root⟩
  change Nat.card (Trees key s P) = _
  simp

theorem fans_detect_cut {α : Type} [DecidableEq α] (side p q : Finset α) (a b : α)
    (ha : a ∈ p) (hb : b ∈ q) :
    Divides side p ∧ Divides side q ↔
      ∃ e ∈ fan a p, ∃ f ∈ fan b q, Divides side e ∧ Divides side f := by
  have detect (s : Finset α) (x : α) (hx : x ∈ s) :
      Divides side s ↔ ∃ e ∈ fan x s, Divides side e := by
    constructor
    · rintro ⟨⟨i,hi⟩,j,hj⟩
      obtain ⟨si,pi⟩ := mem_inter.mp hi
      obtain ⟨pj,sj⟩ := mem_sdiff.mp hj
      by_cases h : x ∈ side
      · have ne : j ≠ x := fun eq => sj (eq.symm ▸ h)
        exact ⟨{x,j},mem_image.mpr ⟨j,mem_erase.mpr ⟨ne,pj⟩,rfl⟩,
          ⟨x,mem_inter.mpr ⟨h,by simp⟩⟩,j,mem_sdiff.mpr ⟨by simp,sj⟩⟩
      have ne : i ≠ x := fun eq => h (eq ▸ si)
      exact ⟨{x,i},mem_image.mpr ⟨i,mem_erase.mpr ⟨ne,pi⟩,rfl⟩,
        ⟨i,mem_inter.mpr ⟨si,by simp⟩⟩,x,mem_sdiff.mpr ⟨by simp,h⟩⟩
    · rintro ⟨e,he,⟨i,hi⟩,j,hj⟩
      obtain ⟨y,hy,rfl⟩ := mem_image.mp he
      have sub : ({x,y} : Finset _) ⊆ s :=
        insert_subset hx (singleton_subset_iff.mpr (mem_erase.mp hy).2)
      exact ⟨⟨i,mem_inter.mpr ⟨(mem_inter.mp hi).1,sub (mem_inter.mp hi).2⟩⟩,
        j,mem_sdiff.mpr ⟨sub (mem_sdiff.mp hj).1,(mem_sdiff.mp hj).2⟩⟩
  rw [detect p a ha,detect q b hb]
  grind

end BackboneDegree
