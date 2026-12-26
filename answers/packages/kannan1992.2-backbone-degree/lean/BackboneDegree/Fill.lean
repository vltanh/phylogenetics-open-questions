module
public import BackboneDegree.Score
@[expose] public noncomputable section
namespace BackboneDegree
open Finset
open scoped Classical
variable {n k r : ℕ} {C : Fin k → Fin n → Fin r} {c : Fin n → Fin r} {s u : Finset (Fin n)}

open Shape
variable {t l b : Shape (Fin n)} {O : Finset (Fin r)} {f : List Bool → Fin r}


theorem choose_label {A B : Finset (Fin r)} {x y : Fin r} (hx : x ∈ A) (_hy : y ∈ B)
    (ha : A ∩ (B ∪ O) ⊆ {x}) (hb : B ∩ (A ∪ O) ⊆ {y})
    (hc : ((A ∪ B) ∩ O).card ≤ 1) :
    ∃ z ∈ A ∪ B, (A ∪ B) ∩ O ⊆ {z} ∧ A ∩ B ⊆ {z} ∧
      (z ∈ A → x = z) ∧ (z ∈ B → y = z) := by
  by_cases h : (A ∩ B).Nonempty
  · obtain ⟨z,hz⟩ := h
    obtain ⟨za,zb⟩ := mem_inter.mp hz
    have ez := mem_singleton.mp (ha (mem_inter.mpr ⟨za,mem_union_left _ zb⟩))
    have ez' := mem_singleton.mp (hb (mem_inter.mpr ⟨zb,mem_union_left _ za⟩))
    refine ⟨z,mem_union_left _ za,?_,?_,fun _ => ez.symm,fun _ => ez'.symm⟩
    · intro w hw
      obtain ⟨hw,ho⟩ := mem_inter.mp hw
      rcases mem_union.mp hw with a|b
      · rw [ez]
        exact ha (mem_inter.mpr ⟨a,mem_union_right _ ho⟩)
      rw [ez']
      exact hb (mem_inter.mpr ⟨b,mem_union_right _ ho⟩)
    · intro w hw
      rw [ez]
      exact ha (mem_inter.mpr ⟨(mem_inter.mp hw).1,mem_union_left _ (mem_inter.mp hw).2⟩)
  rw [not_nonempty_iff_eq_empty.mp h]
  by_cases hn : ((A ∪ B) ∩ O).Nonempty
  · obtain ⟨z,hz⟩ := hn
    obtain ⟨hm,ho⟩ := mem_inter.mp hz
    exact ⟨z,hm,fun w hw => mem_singleton.mpr (card_le_one.mp hc w hw _ hz),
      empty_subset _,fun hz' => (mem_singleton.mp
        (ha (mem_inter.mpr ⟨hz',mem_union_right _ ho⟩))).symm,
      fun hz' => (mem_singleton.mp (hb (mem_inter.mpr ⟨hz',mem_union_right _ ho⟩))).symm⟩
  rw [not_nonempty_iff_eq_empty.mp hn]
  exact ⟨x,mem_union_left _ hx,empty_subset _,empty_subset _,fun _ => rfl,
    fun hz => (h ⟨x,mem_inter.mpr ⟨hx,hz⟩⟩).elim⟩

theorem extend_count {A : Finset (Fin r)} {x z : Fin r}
    (hx : x ∈ A) (hz : z ∈ A → x = z) :
    (insert z A).card = A.card + gap z x := by
  by_cases hm : z ∈ A
  · simp [insert_eq_of_mem hm,gap,hz hm]
  · have ne : z ≠ x := fun e => hm (e.symm ▸ hx)
    simp [card_insert_of_notMem hm,gap,ne]

def label {σ : Type} (z : σ) (a b : List Bool → σ) : List Bool → σ
  | [] => z
  | false :: p => a p
  | true :: p => b p

theorem score_upper (h : critical c t O) :
    ∃ f, agrees c t f ∧ changes t f + 1 = (states c t).card ∧
      f [] ∈ states c t ∧ states c t ∩ O ⊆ {f []} := by
  induction t generalizing O with
  | tip a =>
    exact ⟨fun _ => c a,rfl,by simp [changes],by simp,by rw [state_tip]; exact inter_subset_left⟩
  | fork l b il ib =>
    rw [critical] at h
    obtain ⟨f,af,hf,x,hx⟩ := il h.2.1
    obtain ⟨g,ag,hg,y,hy⟩ := ib h.2.2
    obtain ⟨z,hz,ho,hi,zl,zb⟩ := choose_label x y hx hy h.1
    have eq := (insert_bound z _ _).2.mpr hi
    rw [insert_eq_of_mem hz,extend_count x zl,extend_count y zb] at eq
    rw [state_fork]
    refine ⟨label z f g,⟨af,ag⟩,?_,hz,ho⟩
    change gap z (f []) + gap z (g []) + changes l f + changes b g + 1 = _
    omega

end BackboneDegree
