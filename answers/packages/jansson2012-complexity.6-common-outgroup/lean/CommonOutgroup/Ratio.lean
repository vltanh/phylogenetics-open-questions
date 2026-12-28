module

public import CommonOutgroup.Charge

@[expose] public section
namespace CommonOutgroup

noncomputable section

open Finset

variable {V : Type*} [Fintype V] {R : Finset (Triple V)}
    {x y z : Taxon V} {H B : Hierarchy V}

theorem swap_shown (h : (x,y,z) ∈ shown H) : (y,x,z) ∈ shown H := by
  obtain ⟨hne,hd⟩ := mem_shown.mp h
  exact mem_shown.mpr ⟨hne.symm,displays_symm hd⟩

variable [DecidableEq V]

theorem loss_gain (hb : AhoTree R B) (hh : IsTree H) (hf : R ⊆ shown H) :
    2 * (shown B \ shown H).card ≤
      (Fintype.card (Taxon V) - 3) * (shown H \ shown B).card := by
  let L := shown B \ shown H
  let G := shown H \ shown B
  let Y (t : Triple V) : Finset (Taxon V) := univ \ {t.1, t.2.1, t.2.2}
  let D := G.sigma (α := fun _ => Taxon V) Y
  let F : (Σ _ : Triple V, Taxon V) → Triple V × Bool := fun p =>
    let (x,z,_) := p.1
    let y := p.2
    if (x,y,z) ∈ shown B then ((x,y,z),false) else ((z,y,x),true)
  have hd : D.card = (Fintype.card (Taxon V) - 3) * G.card := by
    rw [show D = _ from rfl, card_sigma]
    have he : ∀ t ∈ G, (Y t).card = Fintype.card (Taxon V) - 3 := by
      rintro ⟨x,z,w⟩ ht
      have hn : x ≠ z ∧ x ≠ w ∧ z ≠ w := proper_shown H _ (mem_sdiff.mp ht).1
      rw [show Y (x,z,w) = univ \ {x,z,w} from rfl, card_sdiff_of_subset (subset_univ _),
        card_univ, card_insert_of_notMem (by simp [hn.1,hn.2.1]),
        card_insert_of_notMem (by simp [hn.2.2]),card_singleton]
    rw [sum_congr rfl he, sum_const, smul_eq_mul, mul_comm]
  have hl : (L ×ˢ (univ : Finset Bool)).card = 2 * L.card := by
    simp [mul_comm]
  rw [← hd, ← hl]
  apply card_le_card_of_surjOn F
  rintro ⟨⟨x,y,z⟩,b⟩ ht
  obtain ⟨hB,hH⟩ := mem_sdiff.mp (mem_product.mp ht).1
  obtain ⟨w,hw,hw',hyw⟩ := loss_witness hb hh hf hB hH
  have hne : x ≠ y ∧ x ≠ z ∧ y ≠ z := proper_shown B _ hB
  have hyr : y ≠ x := hne.1.symm
  cases b
  · refine ⟨⟨(x,z,w),y⟩,mem_sigma.mpr ⟨mem_sdiff.mpr ⟨hw,hw'⟩,?_⟩,?_⟩
    · simp [Y,hyr,hne.2.2,hyw]
    · simp [F,hB]
  · have hs : (z,y,x) ∉ shown B := fun h =>
      different_split hb.1 (mem_shown.mp hB).2 (mem_shown.mp h).2
    refine ⟨⟨(z,x,w),y⟩,mem_sigma.mpr ⟨mem_sdiff.mpr
      ⟨swap_shown hw,fun h => hw' (swap_shown h)⟩,?_⟩,?_⟩
    · simp [Y,hyr,hne.2.2,hyw]
    · simp [F,hs]

omit [Fintype V] in
theorem compare_sets {A D P : Finset (Triple V)}
    (hA : P ⊆ A) (hD : P ⊆ D) (b : ℕ)
    (h : 2 * (A \ D).card ≤ b * (D \ A).card) :
    2 * (A \ P).card ≤ max 2 b * (D \ P).card := by
  have hsub : P ⊆ A ∩ D := subset_inter hA hD
  have hp := card_sdiff_add_card_eq_card hsub
  have ha := card_sdiff_add_card_inter A D
  have hd := card_sdiff_add_card_inter D A
  rw [inter_comm D A] at hd
  have e : (A \ P).card = (A \ D).card + ((A ∩ D) \ P).card := by
    have := card_sdiff_add_card_eq_card hA
    omega
  have f : (D \ P).card = (D \ A).card + ((A ∩ D) \ P).card := by
    have := card_sdiff_add_card_eq_card hD
    omega
  rw [e, f, Nat.mul_add, Nat.mul_add]
  exact Nat.add_le_add (h.trans (Nat.mul_le_mul_right _ (le_max_right _ _)))
    (Nat.mul_le_mul_right _ (le_max_left _ _))

theorem aho_bound (hb : AhoTree R B) (hh : IsTree H) (hf : R ⊆ shown H)
    {P : Finset (Triple V)} (hp : P ⊆ R) :
    2 * (shown B \ P).card ≤
      max 2 (Fintype.card (Taxon V) - 3) * (shown H \ P).card := by
  have hr : Proper R := fun _ ht => proper_shown H _ (hf ht)
  exact compare_sets (hp.trans (aho_fits hb hr)) (hp.trans hf) _ (loss_gain hb hh hf)

theorem run_bound (hh : IsTree H) (hf : R ⊆ shown H) :
    IsTree (runBUILD R) ∧ R ⊆ shown (runBUILD R) ∧
    2 * (shown (runBUILD R) \ R).card ≤
      max 2 (Fintype.card (Taxon V) - 3) * (shown H \ R).card ∧
    2 * (shown (runBUILD R)).card ≤
      max 2 (Fintype.card (Taxon V) - 3) * (shown H).card := by
  have hb := run_aho hh hf
  exact ⟨hb.1,run_fits hh hf,aho_bound hb hh hf (Subset.refl _),
    by simpa using aho_bound hb hh hf (empty_subset _)⟩

end

end CommonOutgroup
