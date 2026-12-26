module
public import CalibratedInduced.Colours
import Mathlib.Tactic
@[expose] public noncomputable section
namespace CalibratedInduced
open ColourTree

theorem fork_score (U V : ColourTree) :
    (ColourTree.fork U V).splitScore = U.splitScore + V.splitScore - U.redMass * V.redMass := by
  rw [splitScore, internalScore, redMass, splitScore, splitScore]
  ring

private lemma mass_range (T : ColourTree) : 0 ≤ T.redMass ∧ T.redMass ≤ 1 := by
  induction T with
  | leaf b => cases b <;> simp [redMass]
  | fork U V l r =>
    rw [redMass]
    constructor <;> linarith

private lemma internal_bound (T : ColourTree) :
    T.internalScore ≤ ((T.leaves : ℝ) - 1) / 2 := by
  induction T with
  | leaf b => simp [internalScore, leaves]
  | fork U V l r =>
    obtain ⟨lu,hu⟩ := mass_range U
    obtain ⟨lv,hv⟩ := mass_range V
    rw [internalScore, leaves, Nat.cast_add]
    linarith only [l,r,mul_nonneg lu lv, mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv)]

private lemma full (T : ColourTree) (h : T.allRed) :
    T.hasRed ∧ T.redMass = 1 ∧ T.splitScore = 1 := by
  induction T with
  | leaf b => simpa [allRed, hasRed, splitScore, internalScore, redMass] using h
  | fork U V l r =>
    obtain ⟨hu,hv⟩ := h
    obtain ⟨red,mu,su⟩ := l hu
    obtain ⟨_,mv,sv⟩ := r hv
    exact ⟨Or.inl red, by norm_num [redMass,mu,mv], by norm_num [fork_score,su,sv,mu,mv]⟩

private lemma empty_red (T : ColourTree) (h : ¬ T.hasRed) :
    T.redMass = 0 ∧ T.splitScore = 0 := by
  induction T with
  | leaf b =>
    cases b <;> simp [hasRed, splitScore, internalScore, redMass] at *
  | fork U V l r =>
    obtain ⟨mu,su⟩ := l fun red => h (Or.inl red)
    obtain ⟨mv,sv⟩ := r fun red => h (Or.inr red)
    simp [redMass,mu,mv,fork_score,su,sv]

private lemma proper_mass (T : ColourTree) (hd : T.displayed) (h : ¬ T.allRed) :
    T.redMass ≤ 1 / 2 := by
  cases T with
  | leaf b => exact (h hd).elim
  | fork U V =>
    rw [redMass]
    rcases hd with both | ⟨_,off⟩ | ⟨off,_⟩
    · exact (h both).elim
    · rw [(empty_red V off).1]
      linarith only [(mass_range U).2]
    · rw [(empty_red U off).1]
      linarith only [(mass_range V).2]

private lemma lower_of_cases (T : ColourTree)
    (casesT : (T.displayed → T.splitScore = 1) ∧ (¬ T.displayed → 3/2 ≤ T.splitScore)) :
    1 ≤ T.splitScore ∧ (¬ T.allRed → 1/2 + T.redMass ≤ T.splitScore) := by
  by_cases h : T.displayed
  · rw [casesT.1 h]
    exact ⟨le_rfl, fun mixed => by linarith only [proper_mass T h mixed]⟩
  · exact ⟨by linarith only [casesT.2 h], fun _ => by linarith only [casesT.2 h, (mass_range T).2]⟩

private lemma red_cases (T : ColourTree) (red : T.hasRed) :
    (T.displayed → T.splitScore = 1) ∧ (¬ T.displayed → 3/2 ≤ T.splitScore) := by
  induction T with
  | leaf b => cases b <;> simp [hasRed,displayed,splitScore,internalScore,redMass] at *
  | fork U V l r =>
    rw [fork_score, displayed]
    by_cases hu : U.hasRed
    · by_cases hv : V.hasRed
      · simp only [hu,hv,not_true_eq_false,and_false,false_and,or_false]
        constructor
        · rintro ⟨left,right⟩
          obtain ⟨_,mu,su⟩ := full U left
          obtain ⟨_,mv,sv⟩ := full V right
          norm_num [mu,mv,su,sv]
        · intro mixed
          obtain ⟨lu,gu⟩ := lower_of_cases U (l hu)
          obtain ⟨lv,gv⟩ := lower_of_cases V (r hv)
          by_cases left : U.allRed
          · have right : ¬ V.allRed := fun h => mixed ⟨left,h⟩
            linarith only [lu,gv right,
              mul_le_of_le_one_left (mass_range V).1 (mass_range U).2]
          · linarith only [lv,gu left,
              mul_le_of_le_one_right (mass_range U).1 (mass_range V).2]
      · have off : ¬ V.allRed := fun h => hv (full V h).1
        obtain ⟨mv,sv⟩ := empty_red V hv
        simpa [off,hu,hv,mv,sv] using l hu
    · have off : ¬ U.allRed := fun h => hu (full U h).1
      have hv : V.hasRed := (show U.hasRed ∨ V.hasRed from red).resolve_left hu
      obtain ⟨mu,su⟩ := empty_red U hu
      simpa [off,hu,hv,mu,su] using r hv

theorem split_dichotomy (T : ColourTree) (red : T.hasRed) :
    1 ≤ T.splitScore ∧ T.splitScore ≤ ((T.leaves : ℝ)+1)/2 ∧
    (T.displayed → T.splitScore = 1) ∧ (¬ T.displayed → 3/2 ≤ T.splitScore) := by
  have casesT := red_cases T red
  refine ⟨(lower_of_cases T casesT).1, ?_, casesT⟩
  rw [splitScore]
  linarith only [internal_bound T, (mass_range T).2]

end CalibratedInduced
