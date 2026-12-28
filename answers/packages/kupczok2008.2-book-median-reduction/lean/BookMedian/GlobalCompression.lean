import BookMedian.GlobalModel

noncomputable section
open scoped BigOperators
namespace BookMedian.Global

variable {E I : Type*} [Fintype E] [Fintype I]

/-- Exact local elimination of existential binary masks.  This is the
polynomial disjunction emitted by the independent NRA threshold backend. -/
theorem segment_mask_iff {bad : E → E → Prop} {M x y : Vec E}
    (hx : InBox M x) (hy : InBox M y) :
    SegmentCompatible bad x y ↔ ∃ z : E → Bool,
      (∀ e f, bad e f → z e = false ∨ z f = false) ∧
      (∀ e, x e ≤ maskCap M z e) ∧ (∀ e, y e ≤ maskCap M z e) := by
  classical
  constructor
  · intro h
    let z : E → Bool := fun e => decide (x e ≠ 0 ∨ y e ≠ 0)
    refine ⟨z, ?_, ?_, ?_⟩
    · intro e f hef
      rcases h e f hef with he | hf
      · left
        simp [z, he.1, he.2]
      · right
        simp [z, hf.1, hf.2]
    · intro e
      by_cases he : x e = 0
      · by_cases hf : y e = 0
        · simp [maskCap, z, he, hf]
        · simpa [maskCap, z, he, hf] using (hx e).1.trans (hx e).2
      · simpa [maskCap, z, he] using (hx e).2
    · intro e
      by_cases hf : y e = 0
      · by_cases he : x e = 0
        · simp [maskCap, z, he, hf]
        · simpa [maskCap, z, he, hf] using (hy e).1.trans (hy e).2
      · simpa [maskCap, z, hf] using (hy e).2
  · rintro ⟨z, hz, hxl, hyl⟩ e f hef
    rcases hz e f hef with he | hf
    · left
      have ha := hxl e
      have hb := hyl e
      simp only [maskCap, he, Bool.false_eq_true, ↓reduceIte] at ha hb
      exact ⟨le_antisymm ha (hx e).1, le_antisymm hb (hy e).1⟩
    · right
      have ha := hxl f
      have hb := hyl f
      simp only [maskCap, hf, Bool.false_eq_true, ↓reduceIte] at ha hb
      exact ⟨le_antisymm ha (hx f).1, le_antisymm hb (hy f).1⟩

theorem eNorm_delete_zero_columns (keep : E → Prop) [DecidablePred keep]
    (x : Vec E) (hx : ∀ e, ¬ keep e → x e = 0) :
    eNorm (fun e : {e // keep e} => x e) = eNorm x := by
  have hzero : (∑ e : {e // ¬ keep e}, (x e) ^ 2) = 0 := by
    apply Finset.sum_eq_zero
    intro e _
    simp only [hx e e.property, zero_pow (by decide : 2 ≠ 0)]
  have hsum := Fintype.sum_subtype_add_sum_subtype keep (fun e => (x e) ^ 2)
  rw [hzero, add_zero] at hsum
  exact congrArg Real.sqrt hsum

-- BEGIN TRIM DEFINITIONS
def trimMasks {L : ℕ} (M : Vec E) (z : Masks E I L) : Masks E I L := by
  classical
  exact fun i t e => if M e = 0 then false else z i t e
-- END TRIM DEFINITIONS

theorem trim_zero_masks {bad : E → E → Prop} {data : I → Vec E}
    {M : Vec E} {L : ℕ} {z : Masks E I L} {s : State E I L}
    (h : Feasible bad data M L z s) :
    Feasible bad data M L (trimMasks M z) s := by
  classical
  refine ⟨h.bounded, ?_, h.first, h.last, ?_, ?_, h.soc⟩
  · intro i t e f hef
    rcases h.masks i t e f hef with he | hf
    · left
      simp [trimMasks, he]
    · right
      simp [trimMasks, hf]
  · intro i t e
    by_cases he : M e = 0
    · have hz := (zero_cap_coordinates h e he).2 i t.castSucc
      simp [trimMasks, maskCap, he, hz]
    · simpa [maskCap, trimMasks, he] using h.left i t e
  · intro i t e
    by_cases he : M e = 0
    · have hz := (zero_cap_coordinates h e he).2 i t.succ
      simp [trimMasks, maskCap, he, hz]
    · simpa [maskCap, trimMasks, he] using h.right i t e

end BookMedian.Global
end
