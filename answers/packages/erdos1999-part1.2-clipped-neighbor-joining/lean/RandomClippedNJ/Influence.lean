module
public import RandomClippedNJ.Clip
public import RandomClippedNJ.Smooth
public import RandomClippedNJ.Product
public import RandomClippedNJ.Permute
import Mathlib.Tactic
@[expose] public noncomputable section
namespace RandomClippedNJ
open Finset Filter
open scoped Classical

private lemma mixed_majority {L : ℕ} (ρ R : ℝ) (F : ℕ → ℝ)
    (z : Fin L → Bool) (i : Fin L) (hρ : 0 ≤ ρ) (hh : ρ ≤ 1/2)
    (hR : 0 ≤ R) (hf : ∀ n, |F n| ≤ R)
    (hm : L ≤ 2 * (univ.filter (fun j => z j = z i)).card) :
    |bitMean (mixedBits ρ (Function.update z i (!z i))) (fun x => F (bitCount x)) -
      bitMean (mixedBits ρ z) (fun x => F (bitCount x))| ≤
      4 * R * ρ / Real.sqrt L := by
  let P := mixedBits ρ z
  let q := mixedBits ρ (Function.update z i (!z i)) i
  have eq : mixedBits ρ (Function.update z i (!z i)) = Function.update P i q := by
    ext j
    by_cases hj : j = i
    · subst j
      rw [Function.update_self]
    · simp [mixedBits, hj, P]
  have pb (j : Fin L) : 1/4 ≤ P j ∧ P j ≤ 3/4 := by
    unfold P mixedBits
    split <;> constructor <;> linarith
  have db : |q - P i| ≤ ρ := by
    unfold P q mixedBits
    rw [Function.update_self]
    cases z i <;> simp <;> rw [abs_le] <;> constructor <;> linarith
  have law := bitLaw P fun j => ⟨by linarith [(pb j).1], by linarith [(pb j).2]⟩
  let J := univ.filter (fun j => z j = z i)
  let e (j : Fin J.card) := (J.equivFin.symm j).val
  have same (j : Fin J.card) : P (e j) = P i := by
    have he : z (e j) = z i := (mem_filter.mp (J.equivFin.symm j).property).2
    simp only [P, mixedBits, he]
  have inj : Function.Injective e := Subtype.val_injective.comp J.equivFin.symm.injective
  rw [eq]
  refine smoothingBound (bitMass P) (fun x => F (bitCount x)) L J.card R ρ (P i) q _
    (Fin.pos i) hm law.1 (by convert law.2 using 3) hR (fun _ => hf _) db (pb i).1 (pb i).2
    (fun j => centered P (e j)) ?_ ?_
  · intro j k
    rw [orthogonal, same]
    simp only [inj.eq_iff]
  · intro j
    rw [bitSwap P i (e j) q F (same j).symm]
    simpa only [same] using bitShift P (e j) q (fun x => F (bitCount x))

theorem terminalInfluence {L : ℕ} (ρ R : ℝ) (F : ℕ → ℝ)
    (z : Fin L → Bool) (i : Fin L) (hρ : 0 ≤ ρ) (hh : ρ ≤ 1/2)
    (hR : 0 ≤ R) (hf : ∀ n, |F n| ≤ R) :
    |bitMean (mixedBits ρ (Function.update z i (!z i))) (fun x => F (bitCount x)) -
      bitMean (mixedBits ρ z) (fun x => F (bitCount x))| ≤
      4 * R * ρ / Real.sqrt L := by
  rcases majorityEndpoint z i with h | h
  · rw [Fintype.card_fin] at h
    exact mixed_majority ρ R F z i hρ hh hR hf h
  · rw [Fintype.card_fin] at h
    have h' := mixed_majority ρ R F (Function.update z i (!z i)) i hρ hh hR hf
      (by simpa only [Function.update_self] using h)
    rw [abs_sub_comm]
    simpa only [Function.update_self, Bool.not_not, Function.update_idem, Function.update_eq_self]
      using h'

theorem clippedInfluence {L : ℕ} (ρ a : ℝ) (z : Fin L → Bool) (i : Fin L)
    (hρ : 0 ≤ ρ) (hh : ρ ≤ 1/2) (ha : 0 < a) :
    let f := fun x : Fin L → Bool => clipped a L ((bitCount x : ℝ)/L)
    |bitMean (mixedBits ρ (Function.update z i (!z i))) f -
      bitMean (mixedBits ρ z) f| ≤ 4 * (a * Real.log L) * ρ / Real.sqrt L := by
  have hl := Fin.pos i
  refine terminalInfluence ρ _ (fun n => clipped a L ((n : ℝ)/L)) z i hρ hh
    (mul_nonneg ha.le (Real.log_natCast_nonneg _)) fun n => ?_
  obtain ⟨h₁,h₂⟩ := clipped_bounds a L ((n:ℝ)/L) ha hl (by positivity)
  rwa [abs_of_nonneg h₁]

end RandomClippedNJ
