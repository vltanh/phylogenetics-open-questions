module
public import PhaseObstructions.Sample
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
@[expose] public noncomputable section
namespace PhaseObstructions
open Finset
open scoped Classical
variable {R : Type} {m : ℕ} {A : Matrix R m} {U V : Finset R} {P Q : Phase R m} {r : R} {i j : Fin m} {rooted : Bool}

def exterior (U B : Finset R) : Finset (Ticket R) := (U.filter fun r => r ∉ B) ×ˢ univ

def blockFit (rooted : Bool) (A : Matrix R m) (U B : Finset R) (Q : Phase R m) : Prop :=
  ∀ r ∈ B, ∀ i j, i < j → A r i = none → A r j = none →
    ∃ g, ¬ inevitable rooted A U i j g ∧ ∀ s ∈ B, ¬observed A Q s i j g

variable {c : R → R} {a : R} {B : Finset R} {h : ℕ}

theorem double (ne : i ≠ j) (hi : A r i = none) (hj : A r j = none) :
    2 ≤ (heterozygous A r).card := by
  have h : ({i,j} : Finset _) ⊆ heterozygous A r :=
    insert_subset (mem_het.mpr hi) (singleton_subset_iff.mpr (mem_het.mpr hj))
  rw [← card_pair ne]
  exact card_le_card h

theorem outside (hs : separated A U c) (hr : r ∈ bucket A U c a) :
    projects A (heterozygous A r) (exterior U (bucket A U c a)) := by
  intro x hx i hi j hj ne P
  obtain ⟨hu,hn⟩ := mem_filter.mp (mem_product.mp hx).1
  obtain ⟨hv,he,_⟩ := mem_filter.mp hr
  have side : A x.1 i ≠ none ∨ A x.1 j ≠ none := by
    by_contra! t
    have eq := hs r hv _ hu i j ne (mem_het.mp hi) (mem_het.mp hj) t.1 t.2
    exact hn (mem_filter.mpr ⟨hu,eq.symm.trans he,double ne t.1 t.2⟩)
  exact static_obs (P := fun _ _ => false) side ⟨x.2,rfl⟩

theorem gather (hl : localFit rooted A U (max 4 (3*h)))
    (hd : B ⊆ U) (hb : B.card ≤ h) {T : Finset (Ticket R)}
    (ht : ∀ x ∈ T, x.1 ∈ U) (he : ∀ r ∈ B, projects A (heterozygous A r) T) :
    ∃ V ⊆ U, B ⊆ V ∧ fits rooted A V ∧
    ∀ r ∈ B, ∃ S ⊆ T, (∀ x ∈ S, x.1 ∈ V) ∧ covers A (heterozygous A r) T S := by
  have h4 : localFit rooted A U 4 := fun Z hZ h4 => hl Z hZ (h4.trans (le_max_left _ _))
  choose! f hf using fun r (hr : r ∈ B) => sampling h4 (hd hr) ht (he r hr)
  let w (r : R) := insert r ((f r).image Prod.fst)
  let V := B.biUnion w
  have hv : V ⊆ U := by
    intro u hu
    obtain ⟨r,hr,hu⟩ := mem_biUnion.mp hu
    rcases mem_insert.mp hu with rfl|hh
    · exact hd hr
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hh
    exact ht _ ((hf _ hr).1 hx)
  have hk : V.card ≤ 3*h := by
    calc
      V.card ≤ ∑ r ∈ B, (w r).card := card_biUnion_le
      _ ≤ ∑ _r ∈ B, 3 := by
        refine sum_le_sum fun r hr => (card_insert_le _ _).trans ?_
        exact Nat.succ_le_succ (card_image_le.trans (hf r hr).2.1)
      _ ≤ 3*h := by simp [Nat.mul_comm]; omega
  refine ⟨V,hv,?_,hl V hv (hk.trans (le_max_right _ _)),?_⟩
  · exact fun r hr => mem_biUnion.mpr ⟨_,hr,mem_insert_self _ _⟩
  intro r hr
  exact ⟨f r,(hf _ hr).1,fun x hx => mem_biUnion.mpr
    ⟨_,hr,mem_insert_of_mem (mem_image_of_mem _ hx)⟩,(hf _ hr).2.2⟩

end PhaseObstructions
