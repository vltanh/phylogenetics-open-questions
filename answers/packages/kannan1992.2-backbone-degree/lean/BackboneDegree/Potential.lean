module
public import BackboneDegree.States
public import Mathlib.Algebra.BigOperators.Ring.Finset
@[expose] public noncomputable section
namespace BackboneDegree
open Finset
open scoped Classical
variable {n k r : ℕ} {C : Fin k → Fin n → Fin r} {c : Fin n → Fin r} {s u : Finset (Fin n)}

variable {L : Finset (Finset (Fin n))} {D : Finset (Fin n)}

theorem sum_potential {d : ℕ} (p : Fin r → ℕ) (hr : r < d)
    (hp : ∀ a, p a < d) (hs : (∑ a, (p a - r)) ≤ d - r) :
    (∑ a, potential r (p a)) < potential r d := by
  let B := univ.filter fun a => r < p a
  have sub : ∑ a ∈ B, (p a - r) ≤ d - r :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)).trans hs
  have he : ∑ a, potential r (p a) = ∑ a ∈ B, potential r (p a) := by
    apply (sum_subset (subset_univ _) _).symm
    intro a ha hn
    simp [B] at hn
    simp [potential,Nat.sub_eq_zero_of_le hn]
  rw [he]
  by_cases h : B.card ≤ 1
  · by_cases hn : B.Nonempty
    · obtain ⟨a,ha⟩ := hn
      have hb : B = {a} := eq_singleton_iff_unique_mem.mpr
        ⟨ha,fun b hb => card_le_one.mp h _ hb _ ha⟩
      rw [hb,sum_singleton]
      have := hp a
      unfold potential
      omega
    rw [not_nonempty_iff_eq_empty.mp hn,sum_empty]
    unfold potential
    omega
  have heq : ∑ a ∈ B, potential r (p a) = 2 * (∑ a ∈ B, (p a - r)) - B.card := by
    unfold potential
    have ha (a) (hm : a ∈ B) : 1 ≤ 2 * (p a - r) := by
      have := (mem_filter.mp hm).2
      omega
    rw [sum_tsub_distrib B ha,← mul_sum,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]
  rw [heq]
  unfold potential
  omega

theorem budget_parts (hd : spans L D) (hs : s ∈ L) (hc : 1 < (crosses c s).card)
    (hr : r < D.card) :
    ∃ E : Fin r → Finset (Fin n),
      (∀ a, (E a).card < D.card ∧ spans (part L c a) (E a)) ∧
      (∑ a, potential r (E a).card) < potential r D.card := by
  obtain ⟨F,hf,hfr,cover⟩ := anchors c hr.le
  let M (a : Fin r) := (D \ F).filter fun x => c x = a
  have aux (a : Fin r) : ∃ Z : Finset (Fin n), Z.card < D.card ∧ spans (part L c a) Z ∧
      Z.card ≤ r + (M a).card := by
    by_cases hb : r + (M a).card < D.card
    · have hk : (F ∪ M a).card ≤ r + (M a).card := by
        simpa only [hfr] using card_union_le F (M a)
      refine ⟨F ∪ M a,lt_of_le_of_lt hk hb,?_,hk⟩
      intro x
      obtain ⟨y,hy,he⟩ := hd x
      by_cases h : y ∈ F ∪ M a
      · exact ⟨y,h,fun t ht => he t (mem_filter.mp ht).1⟩
      have hn : c y ≠ a := fun e => h (mem_union.mpr (.inr
        (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hy,fun q => h (mem_union_left _ q)⟩,e⟩)))
      obtain ⟨z,hz,eq⟩ := cover y hy
      exact ⟨z,mem_union_left _ hz,fun t ht =>
        (he t (mem_filter.mp ht).1).trans (same_side ht eq hn)⟩
    obtain ⟨Z,_,hz,hz'⟩ := drop_one hd hs hc a
    exact ⟨Z,hz,hz',by omega⟩
  choose E hE using aux
  refine ⟨E,fun a => ⟨(hE a).1,(hE a).2.1⟩,sum_potential
    (fun a => (E a).card) hr (fun a => (hE a).1) ?_⟩
  calc
    _ ≤ ∑ a, (M a).card := sum_le_sum fun a _ => by
      have := (hE a).2.2
      omega
    _ = _ := by
      unfold M
      rw [sum_card_fiberwise_eq_card_filter]
      simp [card_sdiff_of_subset hf,hfr]

end BackboneDegree
