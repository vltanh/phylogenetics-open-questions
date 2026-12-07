module

public import FiniteProfile.Defs

@[expose] public section

open scoped BigOperators Topology
open Filter MeasureTheory
open Classical

noncomputable section

namespace FiniteProfile

private theorem aggregate_mono {ι : Type} [Fintype ι] [Nonempty ι] (m : Mode)
    {f g : ι → ℚ} (h : ∀ i, f i ≤ g i) : aggregate m f ≤ aggregate m g := by
  cases m with
  | forward => exact Finset.sum_le_sum (fun i _ => h i)
  | viterbi =>
    exact Finset.sup'_le Finset.univ_nonempty f (fun i hi => (h i).trans (Finset.le_sup' g hi))

private theorem aggregate_nonneg {ι : Type} [Fintype ι] [Nonempty ι] (m : Mode)
    {f : ι → ℚ} (h : ∀ i, 0 ≤ f i) : 0 ≤ aggregate m f := by
  cases m with
  | forward => exact Finset.sum_nonneg (fun i _ => h i)
  | viterbi =>
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact (h i).trans (Finset.le_sup' f (Finset.mem_univ i))

private theorem aggregate_scale {ι : Type} [Fintype ι] [Nonempty ι] (m : Mode)
    (f : ι → ℚ) (c : ℚ) (hc : 0 ≤ c) :
    aggregate m (fun i => c * f i) = c * aggregate m f := by
  cases m with
  | forward => exact (Finset.mul_sum _ _ _).symm
  | viterbi =>
    simp only [aggregate]
    apply le_antisymm
    · apply Finset.sup'_le
      intro i hi
      exact mul_le_mul_of_nonneg_left (Finset.le_sup' f hi) hc
    · obtain ⟨i, hi, hmax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
      rw [hmax]
      exact Finset.le_sup' (fun i => c * f i) hi

private theorem aggregate_swap {ι κ : Type} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    (m : Mode) (f : ι → κ → ℚ) :
    aggregate m (fun i => aggregate m (f i)) = aggregate m (fun j => aggregate m (fun i => f i j)) := by
  cases m with
  | forward => exact Finset.sum_comm
  | viterbi =>
    simp only [aggregate]
    apply le_antisymm
    · refine Finset.sup'_le _ _ (fun i hi => Finset.sup'_le _ _ (fun j hj => ?_))
      exact (Finset.le_sup' (fun i => f i j) hi).trans
        (Finset.le_sup' (fun j => Finset.univ.sup' Finset.univ_nonempty (fun i => f i j)) hj)
    · refine Finset.sup'_le _ _ (fun j hj => Finset.sup'_le _ _ (fun i hi => ?_))
      exact (Finset.le_sup' (f i) hj).trans
        (Finset.le_sup' (fun i => Finset.univ.sup' Finset.univ_nonempty (f i)) hi)

private theorem update_nonneg {d : ℕ} (m : Mode) (A : State d → State d → ℚ)
    (x : Vector d) (hA : ∀ i j, 0 ≤ A i j) (hx : ∀ i, 0 ≤ x i) :
    ∀ j, 0 ≤ update m A x j :=
  fun j => aggregate_nonneg m (fun i => mul_nonneg (hx i) (hA i j))

private theorem stateAfter_snoc {a d : ℕ} (H : Model a d) (m : Mode)
    (w : List (Alphabet a)) (c : Alphabet a) :
    stateAfter H m (w ++ [c]) = update m (H.letter c) (stateAfter H m w) := by
  simp [stateAfter, List.foldl_append]

private theorem roundedState_snoc {a d : ℕ} (H : Model a d) (m : Mode) {g : ℚ}
    (G : GeometricRounding g) (w : List (Alphabet a)) (c : Alphabet a) :
    roundedState H m G (w ++ [c]) = fun j => G.down (update m (H.letter c) (roundedState H m G w) j) := by
  simp [roundedState, List.foldl_append]

theorem viterbi_ceiling {a d L : ℕ} (H : Model a d) :
    ceiling (n := L) (score H .viterbi) =
      terminalScore H .viterbi
        (Nat.iterate (update .viterbi (maxMatrix H)) L H.initial) := by
  let recurrence (n : ℕ) := Nat.iterate (update .viterbi (maxMatrix H)) n H.initial
  have hmax (i j : State d) (c : Alphabet a) : H.letter c i j ≤ maxMatrix H i j :=
    Finset.le_sup' (fun c => H.letter c i j) (Finset.mem_univ c)
  have hN : ∀ n i, 0 ≤ recurrence n i := by
    intro n
    induction n with
    | zero => exact H.initial_nonnegative
    | succ n ih =>
      change ∀ i, 0 ≤ Nat.iterate (update .viterbi (maxMatrix H)) (n+1) H.initial i
      rw [Function.iterate_succ_apply']
      exact update_nonneg _ _ _ (fun i j => (H.letter_nonnegative 0 i j).trans (hmax i j 0)) ih
  have hrec (n : ℕ) : recurrence (n+1) = update .viterbi (maxMatrix H) (recurrence n) :=
    Function.iterate_succ_apply' _ _ _
  have hbound : ∀ n (w : Word a n) j, stateAfter H .viterbi (List.ofFn w) j ≤ recurrence n j := by
    intro n
    induction n with
    | zero => intro w j; simp [stateAfter, recurrence]
    | succ n ih =>
      intro w j
      rw [List.ofFn_succ_last, stateAfter_snoc, hrec]
      apply aggregate_mono
      intro i
      exact mul_le_mul (ih (Fin.init w) i) (hmax i j (w (Fin.last n)))
        (H.letter_nonnegative _ _ _) (hN n i)
  have hreach : ∀ n j, ∃ w : Word a n, stateAfter H .viterbi (List.ofFn w) j = recurrence n j := by
    intro n
    induction n with
    | zero => intro j; exact ⟨Fin.elim0, by simp [stateAfter, recurrence]⟩
    | succ n ih =>
      intro j
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun i : State d => recurrence n i * maxMatrix H i j)
      obtain ⟨c, _, hc⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun c : Alphabet a => H.letter c i j)
      obtain ⟨w, hw⟩ := ih i
      let v : Word a (n+1) := Fin.snoc w c
      have hv : List.ofFn v = List.ofFn w ++ [c] := by
        rw [List.ofFn_succ_last]
        simp [v]
      refine ⟨v, le_antisymm (hbound _ _ _) ?_⟩
      change maxMatrix H i j = H.letter c i j at hc
      rw [hv, stateAfter_snoc, hrec]
      change update .viterbi (maxMatrix H) (recurrence n) j ≤ _
      rw [show update .viterbi (maxMatrix H) (recurrence n) j = _ from hi, hc, ← hw]
      exact Finset.le_sup' (fun k : State d => stateAfter H .viterbi (List.ofFn w) k * H.letter c k j)
        (Finset.mem_univ i)
  change ceiling (n := L) (score H .viterbi) = terminalScore H .viterbi (recurrence L)
  apply le_antisymm
  · apply Finset.sup'_le
    intro w _
    apply aggregate_mono
    intro i
    exact mul_le_mul_of_nonneg_right (hbound L w i) (H.terminal_nonnegative i)
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i : State d => recurrence L i * H.terminal i)
    obtain ⟨w, hw⟩ := hreach L i
    rw [show terminalScore H .viterbi (recurrence L) = _ from hi, ← hw]
    exact (Finset.le_sup' (fun i => stateAfter H .viterbi (List.ofFn w) i * H.terminal i)
      (Finset.mem_univ i)).trans (Finset.le_sup' (fun w : Word a L => score H .viterbi (List.ofFn w))
        (Finset.mem_univ w))

private def suffixExact {a d : ℕ} (H : Model a d) (m : Mode) :
    List (Alphabet a) → Vector d
  | [] => H.terminal
  | c :: w => fun i => aggregate m (fun j => H.letter c i j * suffixExact H m w j)

private theorem suffix_exact_nonneg {a d : ℕ} (H : Model a d) (m : Mode)
    (w : List (Alphabet a)) : ∀ i, 0 ≤ suffixExact H m w i := by
  induction w with
  | nil => exact H.terminal_nonnegative
  | cons c w ih => exact fun i =>
      aggregate_nonneg m (fun j => mul_nonneg (H.letter_nonnegative c i j) (ih j))

private theorem fold_eq_suffix {a d : ℕ} (H : Model a d) (m : Mode) (s : List (Alphabet a))
    (x : Vector d) (hx : ∀ i, 0 ≤ x i) :
    terminalScore H m (s.foldl (fun x c => update m (H.letter c) x) x) =
      aggregate m (fun i => x i * suffixExact H m s i) := by
  induction s generalizing x with
  | nil => rfl
  | cons c s ih =>
    simp only [List.foldl_cons]
    rw [ih _ (update_nonneg _ _ _ (H.letter_nonnegative c) hx)]
    let z := suffixExact H m s
    have hleft (j : State d) :
        update m (H.letter c) x j * z j =
          aggregate m (fun i => x i * H.letter c i j * z j) := by
      unfold update
      rw [mul_comm _ (z j), ← aggregate_scale m _ _ (suffix_exact_nonneg H m s j)]
      congr 1
      funext i
      ring
    have hright (i : State d) :
        aggregate m (fun j => x i * H.letter c i j * z j) =
          x i * suffixExact H m (c :: s) i := by
      simpa only [suffixExact, mul_assoc, z] using
        aggregate_scale m (fun j => H.letter c i j * z j) (x i) (hx i)
    change aggregate m (fun j => update m (H.letter c) x j * z j) = _
    simp_rw [hleft]
    rw [aggregate_swap m (fun j i => x i * H.letter c i j * z j)]
    simp_rw [hright]

theorem prefix_bounds {a d : ℕ} (H : Model a d) (m : Mode)
    (w s : List (Alphabet a)) :
    aggregate m (fun i => stateAfter H m w i * suffixBound H m false s.length i)
      ≤ score H m (w ++ s) ∧
    score H m (w ++ s) ≤
      aggregate m (fun i => stateAfter H m w i * suffixBound H m true s.length i) := by
  have hx (w : List (Alphabet a)) : ∀ i, 0 ≤ stateAfter H m w i := by
    induction w using List.reverseRecOn with
    | nil => exact H.initial_nonnegative
    | append_singleton w c ih =>
      rw [stateAfter_snoc]
      exact update_nonneg _ _ _ (H.letter_nonnegative c) ih
  have hs (s : List (Alphabet a)) : ∀ i,
      suffixBound H m false s.length i ≤ suffixExact H m s i ∧
      suffixExact H m s i ≤ suffixBound H m true s.length i := by
    induction s with
    | nil => intro i; simp [suffixBound, suffixExact]
    | cons c s ih =>
      intro i
      simp only [suffixExact, List.length_cons, suffixBound, Bool.false_eq_true, ↓reduceIte]
      let lo (b : Alphabet a) := aggregate m (fun j => H.letter b i j * suffixBound H m false s.length j)
      let hi (b : Alphabet a) := aggregate m (fun j => H.letter b i j * suffixBound H m true s.length j)
      change -aggregate .viterbi (fun b => -lo b) ≤ _ ∧ _ ≤ aggregate .viterbi hi
      have hlo : -aggregate .viterbi (fun b => -lo b) ≤ lo c := by
        simpa only [aggregate, neg_neg] using neg_le_neg (Finset.le_sup' (fun b => -lo b) (Finset.mem_univ c))
      have hhi : hi c ≤ aggregate .viterbi hi := Finset.le_sup' hi (Finset.mem_univ c)
      exact ⟨hlo.trans (aggregate_mono m (fun j => mul_le_mul_of_nonneg_left
        (ih j).1 (H.letter_nonnegative c i j))), (aggregate_mono m (fun j =>
        mul_le_mul_of_nonneg_left (ih j).2 (H.letter_nonnegative c i j))).trans hhi⟩
  have he : score H m (w ++ s) = aggregate m (fun i => stateAfter H m w i * suffixExact H m s i) := by
    unfold score stateAfter
    rw [List.foldl_append]
    exact fold_eq_suffix H m s _ (hx w)
  rw [he]
  exact ⟨aggregate_mono m (fun i => mul_le_mul_of_nonneg_left (hs s i).1 (hx w i)),
    aggregate_mono m (fun i => mul_le_mul_of_nonneg_left (hs s i).2 (hx w i))⟩

theorem rounded_certificates {a d L : ℕ} (H : Model a d) (m : Mode)
    {g : ℚ} (hg : 1 < g) (G : GeometricRounding g)
    (R : Alphabet a → ℚ) (hR : ∀ c, 0 ≤ R c) (t : ℚ) :
    (∀ w : Word a L,
      score H m (List.ofFn w) / g ^ L ≤ roundedScore H m G (List.ofFn w) ∧
      roundedScore H m G (List.ofFn w) ≤ score H m (List.ofFn w)) ∧
    (tail (n := L) R (roundedScore H m G) t ≤ tail (n := L) R (score H m) t ∧
      tail (n := L) R (score H m) t ≤ tail (n := L) R (roundedScore H m G) (t / g ^ L)) ∧
    (ceiling (n := L) (roundedScore H m G) ≤ ceiling (n := L) (score H m) ∧
      ceiling (n := L) (score H m) ≤ g ^ L * ceiling (n := L) (roundedScore H m G)) := by
  have hg0 : 0 < g := zero_lt_one.trans hg
  have hstate (w : List (Alphabet a)) : ∀ j,
      0 ≤ roundedState H m G w j ∧
      stateAfter H m w j ≤ g^w.length * roundedState H m G w j ∧
      roundedState H m G w j ≤ stateAfter H m w j := by
    induction w using List.reverseRecOn with
    | nil => intro j; simp [roundedState, stateAfter, H.initial_nonnegative]
    | append_singleton w c ih =>
      intro j
      let q := update m (H.letter c) (roundedState H m G w) j
      have hq : 0 ≤ q := update_nonneg _ _ _ (H.letter_nonnegative c) (fun i => (ih i).1) j
      have hleft : update m (H.letter c) (stateAfter H m w) j ≤ g^w.length * q := by
        calc
          _ ≤ update m (H.letter c) (fun i => g^w.length * roundedState H m G w i) j :=
            aggregate_mono m (fun i => mul_le_mul_of_nonneg_right (ih i).2.1 (H.letter_nonnegative c i j))
          _ = _ := by
            simpa only [update, mul_assoc, q] using aggregate_scale m
              (fun i => roundedState H m G w i * H.letter c i j) (g^w.length) (pow_nonneg hg0.le _)
      have hright : q ≤ update m (H.letter c) (stateAfter H m w) j :=
        aggregate_mono m (fun i => mul_le_mul_of_nonneg_right (ih i).2.2 (H.letter_nonnegative c i j))
      simp only [stateAfter_snoc, roundedState_snoc, List.length_append, List.length_singleton, pow_succ]
      change 0 ≤ G.down q ∧
        update m (H.letter c) (stateAfter H m w) j ≤ g^w.length * g * G.down q ∧
        G.down q ≤ update m (H.letter c) (stateAfter H m w) j
      refine ⟨(div_nonneg hq hg0.le).trans (G.lower q hq), ?_, (G.upper q hq).trans hright⟩
      calc
        _ ≤ g^w.length * q := hleft
        _ ≤ g^w.length * (G.down q * g) :=
          mul_le_mul_of_nonneg_left ((div_le_iff₀ hg0).mp (G.lower q hq)) (pow_nonneg hg0.le _)
        _ = _ := by ring
  have hword (w : List (Alphabet a)) :
      score H m w ≤ g^w.length * roundedScore H m G w ∧ roundedScore H m G w ≤ score H m w := by
    unfold score roundedScore terminalScore
    constructor
    · rw [← aggregate_scale m _ _ (pow_nonneg hg0.le _)]
      apply aggregate_mono
      intro i
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (hstate w i).2.1 (H.terminal_nonnegative i)
    · exact aggregate_mono m (fun i => mul_le_mul_of_nonneg_right (hstate w i).2.2 (H.terminal_nonnegative i))
  have hpow : 0 < g^L := pow_pos hg0 _
  have hscore (w : Word a L) : score H m (List.ofFn w) / g^L ≤ roundedScore H m G (List.ofFn w) ∧
      roundedScore H m G (List.ofFn w) ≤ score H m (List.ofFn w) := by
    have hw := hword (List.ofFn w)
    rw [List.length_ofFn] at hw
    exact ⟨(div_le_iff₀ hpow).mpr (by simpa only [mul_comm] using hw.1), hw.2⟩
  have hnonneg (w : List (Alphabet a)) : 0 ≤ nullMass R w := by
    unfold nullMass
    induction w with
    | nil => simp
    | cons c w ih => exact mul_nonneg (hR c) ih
  refine ⟨hscore, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · unfold tail
    apply Finset.sum_le_sum
    intro w _
    by_cases hw : t ≤ roundedScore H m G (List.ofFn w)
    · simp [hw, hw.trans (hscore w).2]
    · simp only [hw, ite_false]
      split
      · exact hnonneg _
      · exact le_rfl
  · unfold tail
    apply Finset.sum_le_sum
    intro w _
    by_cases hw : t ≤ score H m (List.ofFn w)
    · simp [hw, (div_le_div_of_nonneg_right hw hpow.le).trans (hscore w).1]
    · simp only [hw, ite_false]
      split
      · exact hnonneg _
      · exact le_rfl
  · exact Finset.sup'_le Finset.univ_nonempty _ (fun w hw =>
      (hscore w).2.trans (Finset.le_sup' (fun w : Word a L => score H m (List.ofFn w)) hw))
  · apply Finset.sup'_le Finset.univ_nonempty
    intro w hw
    have he : score H m (List.ofFn w) ≤ g^L * roundedScore H m G (List.ofFn w) := by
      simpa only [List.length_ofFn] using (hword (List.ofFn w)).1
    exact he.trans (mul_le_mul_of_nonneg_left
      (Finset.le_sup' (fun w : Word a L => roundedScore H m G (List.ofFn w)) hw) hpow.le)

theorem rounded_state_update {a d n : ℕ} (H : Model a d) (m : Mode)
    {g : ℚ} (G : GeometricRounding g) (R : Alphabet a → ℚ) (v : Vector d) :
    roundedMass (n := n + 1) H m G R v =
      ∑ x ∈ (Finset.univ : Finset (Word a n)).image
          (fun w => roundedState H m G (List.ofFn w)),
        ∑ c : Alphabet a,
          if (fun j => G.down (update m (H.letter c) x j)) = v
          then roundedMass (n := n) H m G R x * R c else 0 := by
  let state (w : Word a n) := roundedState H m G (List.ofFn w)
  let advance (c : Alphabet a) (x : Vector d) := fun j => G.down (update m (H.letter c) x j)
  let reachable := (Finset.univ : Finset (Word a n)).image state
  have hone (c : Alphabet a) (w : Word a n) : List.ofFn (Fin.snoc w c) = List.ofFn w ++ [c] := by
    rw [List.ofFn_succ_last]
    simp
  have hsplit : roundedMass (n := n+1) H m G R v =
      ∑ c : Alphabet a, ∑ w : Word a n,
        if advance c (state w) = v then nullMass R (List.ofFn w)*R c else 0 := by
    unfold roundedMass
    rw [← Fintype.sum_prod_type (f := fun cw : Alphabet a × Word a n =>
      if advance cw.1 (state cw.2) = v then nullMass R (List.ofFn cw.2)*R cw.1 else 0)]
    refine (Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (n+1) => Alphabet a)) _ _ ?_).symm
    intro cw
    obtain ⟨c,w⟩ := cw
    change _ = if roundedState H m G (List.ofFn (Fin.snoc w c)) = v
      then nullMass R (List.ofFn (Fin.snoc w c)) else 0
    rw [hone, roundedState_snoc]
    simp [advance, state, nullMass]
  have hgroup (c : Alphabet a) :
      (∑ w : Word a n, if advance c (state w) = v then nullMass R (List.ofFn w)*R c else 0) =
        ∑ x ∈ reachable, if advance c x = v then roundedMass (n := n) H m G R x * R c else 0 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := state) (t := reachable)
      (fun w hw => Finset.mem_image_of_mem state hw)]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : advance c x = v
    · have hm : roundedMass (n := n) H m G R x =
          ∑ w ∈ Finset.univ.filter (fun w => state w = x), nullMass R (List.ofFn w) :=
        (Finset.sum_filter _ _).symm
      rw [ite_eq_left hx, hm, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro w hw
      have he : state w = x := (Finset.mem_filter.mp hw).2
      simp [he, hx]
    · rw [ite_eq_right hx]
      apply Finset.sum_eq_zero
      intro w hw
      have he : state w = x := (Finset.mem_filter.mp hw).2
      simp [he, hx]
  rw [hsplit]
  simp_rw [hgroup]
  exact Finset.sum_comm

theorem low_information_bound {n L k : ℕ} (m : Mode) (δ : ℚ)
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1)
    (w : Fin (k + 1) → ℚ) (hw : ∀ j, 0 ≤ w j)
    (informative : Fin (k + 1) → Finset (Fin L))
    (hsize : ∀ j, (informative j).card ≤ n)
    (u : Fin (k + 1) → Fin L → ℚ)
    (hin : ∀ j i, i ∈ informative j → 1 - δ ≤ u j i ∧ u j i ≤ 1 + δ)
    (hout : ∀ j i, i ∉ informative j → u j i = 1) :
    (1 - δ) ^ min n L * aggregate m w ≤
      aggregate m (fun j => w j * ∏ i, u j i) ∧
    aggregate m (fun j => w j * ∏ i, u j i) ≤
      (1 + δ) ^ min n L * aggregate m w := by
  have hlo : 0 ≤ 1-δ := by linarith
  have hhi : 0 ≤ 1+δ := by linarith
  have hprod (j : Fin (k+1)) :
      (1-δ)^min n L ≤ ∏ i, u j i ∧ (∏ i, u j i) ≤ (1+δ)^min n L := by
    have hcard : (informative j).card ≤ min n L :=
      le_min (hsize j) (by simpa using Finset.card_le_univ (informative j))
    have heq : (∏ i ∈ informative j, u j i) = ∏ i, u j i :=
      Finset.prod_subset (Finset.subset_univ _) (fun i _ hi => hout j i hi)
    have hleft := Finset.prod_le_prod₀ (s := informative j)
      (f := fun _ => 1-δ) (g := u j) (fun _ _ => hlo) (fun i hi => (hin j i hi).1)
    have hright := Finset.prod_le_prod₀ (s := informative j)
      (f := u j) (g := fun _ => 1+δ) (fun i hi => hlo.trans (hin j i hi).1)
        (fun i hi => (hin j i hi).2)
    rw [Finset.prod_const, heq] at hleft hright
    exact ⟨(pow_le_pow_of_le_one hlo (by linarith) hcard).trans hleft,
      hright.trans (pow_le_pow_right₀ (by linarith) hcard)⟩
  constructor
  · rw [← aggregate_scale m w _ (pow_nonneg hlo _)]
    exact aggregate_mono m (fun j => by
      simpa only [mul_comm ((1-δ)^min n L) (w j)] using
        mul_le_mul_of_nonneg_left (hprod j).1 (hw j))
  · rw [← aggregate_scale m w _ (pow_nonneg hhi _)]
    exact aggregate_mono m (fun j => by
      simpa only [mul_comm ((1+δ)^min n L) (w j)] using
        mul_le_mul_of_nonneg_left (hprod j).2 (hw j))

theorem two_match_example (δ : ℚ) (hp : 0 < δ) (hq : δ < 1) :
    (∀ a b, twoMatchScore .viterbi δ a b =
      9 / 32 * max (twoMatchOdds δ a) (twoMatchOdds δ b)) ∧
    (∀ a b, twoMatchScore .forward δ a b =
      9 / 16 * ((1 / 4) * twoMatchOdds δ a * twoMatchOdds δ b +
        twoMatchOdds δ a + twoMatchOdds δ b)) ∧
    (9 / 64 * (1 + δ)^2 < twoMatchScore .viterbi δ true true) ∧
    ((Finset.univ.filter (fun w : Bool × Bool =>
      twoMatchScore .viterbi δ w.1 w.2 = twoMatchScore .viterbi δ true true)).card = 3) ∧
    ((Finset.univ.filter (fun w : Bool × Bool =>
      twoMatchScore .forward δ w.1 w.2 = twoMatchScore .forward δ true true)).card = 1) := by
  have hnonneg (a : Bool) : 0 ≤ twoMatchOdds δ a := by cases a <;> simp [twoMatchOdds] <;> linarith
  have htwo (a : Bool) : twoMatchOdds δ a ≤ 2 := by cases a <;> simp [twoMatchOdds] <;> linarith
  have hv (a b : Bool) :
      twoMatchScore .viterbi δ a b = 9/32 * max (twoMatchOdds δ a) (twoMatchOdds δ b) := by
    let x := twoMatchOdds δ a
    let y := twoMatchOdds δ b
    have hx : 0 ≤ 9/32*x := mul_nonneg (by norm_num) (hnonneg a)
    have hxy : 9/64*x*y ≤ 9/32*x := by
      have h := mul_nonneg (hnonneg a) (sub_nonneg.mpr (htwo b))
      change 0 ≤ x * (2-y) at h
      nlinarith
    change max (max (max (max (max 0 (9/32*x)) (9/32*x)) (9/32*y)) (9/32*y))
        (9/64*x*y) = _
    rw [max_eq_right hx, max_self, max_eq_left (le_max_right (9/32*x) (9/32*y))]
    rw [max_eq_left (hxy.trans (le_max_left _ _))]
    rcases le_total x y with h | h
    · rw [max_eq_right (mul_le_mul_of_nonneg_left h (by norm_num)), max_eq_right h]
    · rw [max_eq_left (mul_le_mul_of_nonneg_left h (by norm_num)), max_eq_left h]
  have hf (a b : Bool) :
      twoMatchScore .forward δ a b =
        9/16 * (1/4 * twoMatchOdds δ a * twoMatchOdds δ b + twoMatchOdds δ a + twoMatchOdds δ b) := by
    simp only [twoMatchScore, twoMatchPaths, List.sum_cons, List.sum_nil]
    ring
  refine ⟨hv, hf, ?_, ?_, ?_⟩
  · rw [hv]
    simp only [max_self, twoMatchOdds, ite_true]
    nlinarith [mul_pos (show 0 < 1+δ by linarith) (show 0 < 1-δ by linarith)]
  · have horder : 1-δ ≤ 1+δ := by linarith
    have hset : (Finset.univ.filter (fun w : Bool × Bool =>
        twoMatchScore .viterbi δ w.1 w.2 = twoMatchScore .viterbi δ true true)) =
          {(true,true), (true,false), (false,true)} := by
      ext w
      obtain ⟨a,b⟩ := w
      cases a <;> cases b <;> simp [hv, twoMatchOdds, max_eq_right horder, max_eq_left horder]
      linarith
    rw [hset]
    decide +kernel
  · have hset : (Finset.univ.filter (fun w : Bool × Bool =>
        twoMatchScore .forward δ w.1 w.2 = twoMatchScore .forward δ true true)) =
          {(true,true)} := by
      ext w
      obtain ⟨a,b⟩ := w
      have hminus := mul_pos hp (show 0 < 1-δ by linarith)
      have hplus := mul_pos hp (show 0 < 1+δ by linarith)
      cases a <;> cases b <;> simp [hf, twoMatchOdds] <;> nlinarith
    rw [hset]
    decide +kernel

theorem loop_removal_odds {a N : ℕ} (C : Core a N) {L : ℕ}
    (hL : 0 < L) (hhold : C.holdBound ≤ lengthP L) (h : ℕ) :
    ∃ k ∈ C.shortened, (C.path k).length ≤ (C.path h).length ∧
      bestPathOdds C h / (lengthP L)^(C.path h).length ≤
        bestPathOdds C k / (lengthP L)^(C.path k).length := by
  obtain ⟨k, hk, hlen, hmarks, hmass⟩ := C.remove_loops h
  refine ⟨k, hk, hlen, ?_⟩
  let p := lengthP L
  let repeats := (C.path h).length - (C.path k).length
  let odds := ∏ i ∈ ((C.path h).filterMap id).toFinset,
    Finset.univ.sup' Finset.univ_nonempty (fun c => C.emissions i c / C.null c)
  have hP : 0 < p := by
    have hn : (0 : ℝ) < L := by exact_mod_cast hL
    unfold p lengthP
    positivity
  have ho : 0 ≤ odds := by
    apply Finset.prod_nonneg
    intro i _
    exact (div_nonneg (C.emission_nonnegative i 0) (C.null_positive 0).le).trans
      (Finset.le_sup' (fun c => C.emissions i c / C.null c) (Finset.mem_univ 0))
  have hb : C.mass h ≤ C.mass k * p^repeats :=
    hmass.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ C.hold_nonnegative hhold _) (C.mass_nonnegative k))
  have hpower : p^(C.path h).length = p^(C.path k).length * p^repeats := by
    rw [← pow_add, Nat.add_sub_of_le hlen]
  unfold bestPathOdds
  simp_rw [hmarks]
  change C.mass h * odds / p^(C.path h).length ≤ C.mass k * odds / p^(C.path k).length
  calc
    _ ≤ (C.mass k * p^repeats)*odds / p^(C.path h).length :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb ho) (pow_nonneg hP.le _)
    _ = _ := by
      rw [hpower]
      field_simp [ne_of_gt hP]

theorem flank_factor_limit :
    Tendsto (fun L : ℕ => (L : ℝ) * flankFactor L) atTop (𝓝 (4 / Real.exp 1)) := by
  let g (L : ℕ) := (-1 : ℝ)/((L : ℝ)+2)
  have hsmall (c : ℝ) : Tendsto (fun L : ℕ => c / ((L : ℝ)+2)) atTop (𝓝 0) := by
    simpa [Function.comp_def, Nat.cast_add] using
      (tendsto_const_div_atTop_nhds_zero_nat c).comp (tendsto_add_atTop_nat 2)
  have h₁ : Tendsto (fun L : ℕ => (L : ℝ) / ((L : ℝ)+2)) atTop (𝓝 1) := by
    have h : Tendsto (fun n : ℕ => 1 - 2 / ((n : ℝ)+2)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hsmall 2)
    refine h.congr (fun n => ?_)
    have hn : (n : ℝ)+2 ≠ 0 := by positivity
    field_simp [hn]
    ring
  have h₂ : Tendsto (fun L : ℕ => ((L : ℝ)+1) / ((L : ℝ)+2)) atTop (𝓝 1) := by
    have h : Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ)+2)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hsmall 1)
    refine h.congr (fun n => ?_)
    have hn : (n : ℝ)+2 ≠ 0 := by positivity
    field_simp [hn]
    ring
  have hg : Tendsto (fun L : ℕ => (L : ℝ) * g L) atTop (𝓝 (-1)) := by
    have h : Tendsto (fun n : ℕ => -1 + 2 / ((n : ℝ)+2)) atTop (𝓝 (-1)) := by
      simpa using (tendsto_const_nhds (x := (-1 : ℝ))).add (hsmall 2)
    refine h.congr (fun n => ?_)
    have hn : (n : ℝ)+2 ≠ 0 := by positivity
    dsimp [g]
    field_simp [hn]
    ring
  have hp := Real.tendsto_one_add_pow_exp_of_tendsto hg
  have h := (((tendsto_const_nhds (x := (4 : ℝ))).mul h₁).mul h₂).mul hp
  have hh : Tendsto (fun L : ℕ =>
      4 * ((L : ℝ)/((L : ℝ)+2)) * (((L : ℝ)+1)/((L : ℝ)+2)) * (1+g L)^L)
      atTop (𝓝 (4 / Real.exp 1)) := by
    simpa [Real.exp_neg, div_eq_mul_inv] using h
  refine hh.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
  have hn1 : (n : ℝ)+1 ≠ 0 := by positivity
  have hn2 : (n : ℝ)+2 ≠ 0 := by positivity
  have hp1 : 1 - lengthP n = 2 / ((n : ℝ)+2) := by
    unfold lengthP
    field_simp [hn2]
    ring
  have hr1 : 1 - lengthR n = 1 / ((n : ℝ)+1) := by
    unfold lengthR
    field_simp [hn1]
    ring
  have hratio : lengthP n / lengthR n = 1 + g n := by
    unfold lengthP lengthR g
    field_simp [ne_of_gt hn0, hn1, hn2]
    ring
  calc
    _ = (n : ℝ) * ((1-lengthP n)^2/(1-lengthR n)) * (lengthP n / lengthR n)^n := by
      rw [hratio, hp1, hr1]
      field_simp [hn1, hn2]
      ring
    _ = _ := by
      unfold flankFactor
      rw [div_pow, mul_div_mul_comm]
      ring

end FiniteProfile
