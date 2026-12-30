module

public import IndependentSwitching.Calibration
public import IndependentSwitching.Exceptional

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace IndependentSwitching

variable {X : Type*} [DecidableEq X]

theorem resolution_positive (w : List (Peel X)) (s : Bits (hybridCount w)) (x y : X) :
    0 < resolutionDistance w s x y := by
  induction w generalizing x y with
  | nil => exact Nat.succ_pos _
  | cons t w ih =>
    rcases t with ⟨u,v,_|_⟩ <;> rw [resolutionDistance, insertDistances] <;>
      split_ifs <;> first | exact Nat.succ_pos _ | exact ih s.2 x y | exact ih s x y

theorem resolution_average (w : List (Peel X)) (f : (X → X → ℕ) → ℝ) :
    resolutionMean w f = uniformWeight (Bits (hybridCount w)) * ∑ s, f (resolutionDistance w s) := by
  induction w generalizing f with
  | nil =>
    change _ = uniformWeight Unit * ∑ _ : Unit, f (fun _ _ => 4)
    simp [uniformWeight, resolutionMean]
  | cons t w ih =>
    rcases t with ⟨u,v,_|_⟩
    · exact ih (f ∘ insertDistances ⟨u,v,false⟩ false)
    · change _ = uniformWeight (Bool × Bits (hybridCount w)) *
        ∑ s : Bool × Bits (hybridCount w),
          f (insertDistances ⟨u,v,true⟩ s.1 (resolutionDistance w s.2))
      rw [uniformWeight_prod, Fintype.sum_prod_type, Fintype.sum_bool, resolutionMean]
      have hb : uniformWeight Bool = 1/2 := by norm_num [uniformWeight]
      simp only [ite_true, ih, Function.comp_apply, hb]
      ring

theorem profile_moment (S : Set X) (w : List (Peel X)) (i : ActivePair S)
    (x : ℝ) (f : ℝ → ℝ) :
    resolutionMean w (fun d => f (x ^ d i.val.1 i.val.2)) =
      uniformWeight (Bits (hybridCount w)) * ∑ s, f (x ^ lengthProfile S w i s) :=
  resolution_average w _

theorem profile_signal (S : Set X) (w : List (Peel X)) (i : ActivePair S) (x : ℝ) :
    pairSignal x w i.val.1 i.val.2 = pathValue (lengthProfile S w i) x := by
  rw [← resolution_signal, resolution_average]
  rfl

theorem calibrated_histories (pick : Set (X × X) → X × X) (S : Set X)
    (w v : List (Peel X)) (ow : orderedHistory pick S w) (ov : orderedHistory pick S v)
    (hw : w ≠ []) (hv : v ≠ []) (hn : w ≠ v) :
    calibrates (lengthProfile S w) (lengthProfile S v) := by
  intro x y hx hx1 hy hy1 hm
  apply hn
  refine (unknown_fidelity pick S w v x y ow ov hw hv hx hx1 hy hy1 ?_).2
  intro a ha b hb hab f
  let i : ActivePair S := ⟨(a,b),ha,hb,hab⟩
  exact (profile_moment S w i x f).trans ((hm i f).trans (profile_moment S v i y f).symm)

theorem profile_positive (S : Set X) (w : List (Peel X)) (i : ActivePair S) (s : Bits (hybridCount w)) :
    0 < lengthProfile S w i s := resolution_positive _ _ _ _

theorem profile_unique (S : Set X) (w : List (Peel X)) (hw : anchored S w) {x y : ℝ}
    (h : matchPairs (lengthProfile S w) (lengthProfile S w) x y) : x = y := by
  obtain ⟨i, a, hi⟩ := hw
  exact within_profile ((profile_positive S w i (zeroBits _)).trans_eq (hi _)) hi h

private theorem bounded_lists (A : Type*) [Finite A] (n : ℕ) :
    {w : List A | w.length ≤ n}.Finite := by
  induction n with
  | zero =>
    apply (Set.finite_singleton ([] : List A)).subset
    intro w hw
    simpa using hw
  | succ n ih =>
    apply ((Set.finite_singleton ([] : List A)).union
      (Set.finite_iUnion fun a : A => ih.image (List.cons a))).subset
    intro w hw
    cases w with
    | nil => exact .inl rfl
    | cons a w =>
      apply Or.inr
      exact Set.mem_iUnion_of_mem a ⟨w, Nat.le_of_succ_le_succ hw, rfl⟩


theorem profile_exceptions (pick : Set (X × X) → X × X) (S : Set X)
    (w v : List (Peel X)) (ow : orderedHistory pick S w) (ov : orderedHistory pick S v)
    (hw : w ≠ []) (hv : v ≠ []) (aw : anchored S w) (av : anchored S v) (hn : w ≠ v) :
    {x : ℝ | ∃ y, matchPairs (lengthProfile S w) (lengthProfile S v) x y}.Finite ∧
      ∀ x y : ℝ, matchPairs (lengthProfile S w) (lengthProfile S v) x y → IsAlgebraic ℚ x := by
  obtain ⟨i,a,hi⟩ := aw
  obtain ⟨j,b,hj⟩ := av
  exact algebraic_exceptions _ _ i j ((profile_positive S v j (zeroBits _)).trans_eq (hj _))
    hi hj (profile_positive _ _ _) (calibrated_histories pick S w v ow ov hw hv hn)

theorem joint_recovery [Finite X] (pick : Set (X × X) → X × X) (S : Set X) (n : ℕ) :
    ∃ E : Set ℝ, E.Finite ∧ (∀ x ∈ E, IsAlgebraic ℚ x) ∧
      ∀ (x y : ℝ) (w v : List (Peel X)), x ∉ E →
        w.length ≤ n → v.length ≤ n → orderedHistory pick S w → orderedHistory pick S v →
        w ≠ [] → v ≠ [] → anchored S w → anchored S v →
        matchPairs (lengthProfile S w) (lengthProfile S v) x y → x = y ∧ w = v := by
  let _ : Finite (Peel X) := Finite.of_injective (fun t => (t.a, t.b, t.hybrid)) (by
    rintro ⟨a,b,h⟩ ⟨x,y,k⟩
    simp)
  let H := {w : List (Peel X) |
    w.length ≤ n ∧ orderedHistory pick S w ∧ w ≠ [] ∧ anchored S w}
  have hH : H.Finite := (bounded_lists (Peel X) n).subset fun _ hw => hw.1
  let E := ⋃ w ∈ H, ⋃ v ∈ H \ {w},
    {x | ∃ y, matchPairs (lengthProfile S w) (lengthProfile S v) x y}
  refine ⟨E, hH.biUnion (fun w hw => hH.sdiff.biUnion fun v hv => ?_), ?_, ?_⟩
  · exact (profile_exceptions pick S w v hw.2.1 hv.1.2.1 hw.2.2.1 hv.1.2.2.1
      hw.2.2.2 hv.1.2.2.2 (Ne.symm hv.2)).1
  · intro x hx
    obtain ⟨w, hw, h⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨v, hv, y, hm⟩ := Set.mem_iUnion₂.mp h
    exact (profile_exceptions pick S w v hw.2.1 hv.1.2.1 hw.2.2.1 hv.1.2.2.1
      hw.2.2.2 hv.1.2.2.2 (Ne.symm hv.2)).2 x y hm
  intro x y w v hx wn vn ow ov hw hv aw av hm
  by_cases he : w = v
  · subst v
    exact ⟨profile_unique S w aw hm, rfl⟩
  · exact (hx (Set.mem_biUnion (show w ∈ H from ⟨wn,ow,hw,aw⟩)
      (Set.mem_biUnion (show v ∈ H \ {w} from ⟨⟨vn,ov,hv,av⟩,Ne.symm he⟩)
        ⟨y,hm⟩))).elim

variable {A : Type*} [Fintype A] [DecidableEq A]

theorem pair_law_matches (S : Set X) (w v : List (Peel X)) (a : A) (hk : 1 < Fintype.card A)
    {μ ν : ℝ} (hm : 0 < μ) (hm' : 0 < 1 - Fintype.card A * μ)
    (hn : 0 < ν) (hn' : 0 < 1 - Fintype.card A * ν)
    (h : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → pairLaw μ w x y a a = pairLaw ν v x y a a) :
    matchPairs (lengthProfile S w) (lengthProfile S v)
      (1 - Fintype.card A * μ) (1 - Fintype.card A * ν) := by
  have hk' : (1 : ℝ) < Fintype.card A := by exact_mod_cast hk
  have hp : (0 : ℝ) < Fintype.card A := one_pos.trans hk'
  refine ⟨hm', sub_lt_self _ (mul_pos hp hm), hn', sub_lt_self _ (mul_pos hp hn), ?_⟩
  rintro ⟨⟨x,y⟩, hx, hy, hxy⟩
  rw [← profile_signal, ← profile_signal]
  apply mul_left_cancel₀ (sub_pos.mpr hk').ne'
  dsimp only
  rw [← pair_law_contrast μ w x y a, ← pair_law_contrast ν v x y a, h x hx y hy hxy]

/-- `thm:joint` Diagonals of pair marginals jointly identify mutation and bounded histories off a finite algebraic set. -/
theorem joint_mutation [Finite X] (pick : Set (X × X) → X × X) (S : Set X) (n : ℕ)
    (a : A) (hk : 1 < Fintype.card A) :
    ∃ E : Set ℝ, E.Finite ∧ (∀ z ∈ E, IsAlgebraic ℚ z) ∧ ∀ μ ν : ℝ,
      0 < μ → 0 < 1 - Fintype.card A * μ → 0 < ν → 0 < 1 - Fintype.card A * ν →
      1 - Fintype.card A * μ ∉ E → ∀ w v : List (Peel X),
      w.length ≤ n → v.length ≤ n → orderedHistory pick S w → orderedHistory pick S v →
      w ≠ [] → v ≠ [] → anchored S w → anchored S v →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → pairLaw μ w x y a a = pairLaw ν v x y a a) →
      μ = ν ∧ w = v := by
  obtain ⟨E,hE,hA,he⟩ := joint_recovery pick S n
  refine ⟨E,hE,hA,?_⟩
  intro μ ν hm hm' hn hn' hx w v wn vn ow ov hw hv aw av h
  have hmch := pair_law_matches S w v a hk hm hm' hn hn' h
  obtain ⟨hez,hew⟩ := he _ _ w v hx wn vn ow ov hw hv aw av hmch
  have hp : (0 : ℝ) < Fintype.card A := by exact_mod_cast Nat.zero_lt_of_lt hk
  exact ⟨mul_left_cancel₀ hp.ne' (sub_right_injective hez), hew⟩

end IndependentSwitching
