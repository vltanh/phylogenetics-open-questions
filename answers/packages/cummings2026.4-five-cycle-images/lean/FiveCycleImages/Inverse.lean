module

public import FiveCycleImages.Defs

@[expose] public noncomputable section

namespace FiveCycleImages


lemma image_test {O : Type} (D : Params → Prop) (f : Params → O)
    (test : O → Prop) (g : O → Params)
    (h : ∀ p, D p → test (f p) ∧ g (f p) = p)
    (k : ∀ v, test v → D (g v) ∧ f (g v) = v) (o : O) :
    (∀ p, D p → test (f p)) ∧ (test o ↔ ∃! p, D p ∧ f p = o) := by
  refine ⟨fun p hp => (h p hp).1, ?_⟩
  constructor
  · intro ho
    refine ⟨g o, k o ho, ?_⟩
    rintro p ⟨hp, rfl⟩
    exact (h p hp).2.symm
  rintro ⟨p, ⟨hp, rfl⟩, _⟩
  exact (h p hp).1

lemma obs9_eq (o : Obs9) (a b c d e f g h k : ℝ)
    (ha : a = o 0) (hb : b = o 1) (hc : c = o 2) (hd : d = o 3)
    (he : e = o 4) (hf : f = o 5) (hg : g = o 6) (hh : h = o 7) (hk : k = o 8) :
    ![a,b,c,d,e,f,g,h,k] = o := by
  rw [ha, hb, hc, hd, he, hf, hg, hh, hk]
  funext i
  fin_cases i <;> rfl

lemma obs8_eq (o : Obs8) (a b c d e f g k : ℝ)
    (ha : a = o 0) (hb : b = o 1) (hc : c = o 2) (hd : d = o 3)
    (he : e = o 4) (hf : f = o 5) (hg : g = o 6) (hk : k = o 7) :
    ![a,b,c,d,e,f,g,k] = o := by
  rw [ha, hb, hc, hd, he, hf, hg, hk]
  funext i
  fin_cases i <;> rfl

lemma undo_y {b : ℝ} (hb : b < 1) (y : ℝ) : (b*y-y)/(b-1) = y := by
  rw [div_eq_iff (sub_ne_zero.mpr hb.ne)]
  ring

lemma return_d {b a d y n : ℝ} (hb : b < 1) (hy : y = (d-a)/(b-1))
    (hn : n = a-y) : n+b*y = d := by
  rw [eq_div_iff (sub_ne_zero.mpr hb.ne)] at hy
  linarith

lemma sqrt_unit {q : ℝ} (hq : 0 < q) (hu : q < 1) : unit (Real.sqrt q) := by
  exact ⟨Real.sqrt_pos.mpr hq, (Real.sqrt_lt hq.le zero_le_one).mpr (by simpa using hu)⟩

end FiveCycleImages
