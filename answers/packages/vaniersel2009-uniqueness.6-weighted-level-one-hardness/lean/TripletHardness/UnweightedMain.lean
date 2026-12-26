import TripletHardness.UnweightedOccurrences

namespace TripletHardness.Unweighted

lemma sourceMaskScore_rank {n m : ℕ} (A : Arcs n m) (r : Fin n → ℕ) :
    sourceMaskScore A (rankMask r) = sourceScore A r := by
  simp [sourceMaskScore,sourceScore,rankMask]

lemma sourceScore_le_opt {n m : ℕ} (A : Arcs n m) (r : Fin n → ℕ) :
    sourceScore A r ≤ sourceOpt A := by
  have h := Finset.le_sup' (sourceMaskScore A) (rankMask_mem r)
  simpa only [sourceOpt,sourceMaskScore_rank] using h

lemma sourceOpt_attained {n m : ℕ} (A : Arcs n m) :
    ∃ r : Fin n → ℕ, sourceScore A r = sourceOpt A := by
  classical
  rcases Finset.exists_mem_eq_sup' (orderMasks_nonempty n) (sourceMaskScore A) with
    ⟨P,hP,hmax⟩
  rcases (Finset.mem_filter.mp hP).2 with ⟨r,hr⟩
  subst P
  refine ⟨r, ?_⟩
  simpa [sourceOpt,sourceMaskScore_rank] using hmax.symm

lemma sourceScore_refine {n m : ℕ} (A : Arcs n m) (r : Fin n → ℕ) :
    sourceScore A r ≤ sourceScore A (refineRank r) := by
  exact Finset.sum_le_sum (fun _ _ => bit_mono (fun h => refineRank_strict h))

theorem sourceOpt_attained_injective {n m : ℕ} (A : Arcs n m) :
    ∃ r : Fin n → ℕ, Function.Injective r ∧ sourceScore A r = sourceOpt A := by
  rcases sourceOpt_attained A with ⟨r,hr⟩
  refine ⟨refineRank r,refineRank_injective r,le_antisymm (sourceScore_le_opt A _) ?_⟩
  rw [← hr]
  exact sourceScore_refine A r

/-- Actual set scoring and an injective source order, with no weights. -/
theorem input_repair {n m : ℕ} {A : Arcs n m} (hA : NoLoops A)
    (N : GallCode (Leaf n m)) :
    ∃ r : Fin n → ℕ, Function.Injective r ∧
      inputScore A N ≤ 8 * (m : ℚ) + sourceScore A r := by
  rcases repair A N with ⟨r,hr⟩
  rw [← inputScore_eq hA N] at hr
  exact ⟨refineRank r,refineRank_injective r,
    hr.trans (add_le_add_right (sourceScore_refine A r) _)⟩

local instance localCanonicalHeightNeZero {n m : ℕ} (r : Fin n → ℕ) (e : Fin m) :
    NeZero (localCode (canonicalCode r) e).height := ⟨by simp [localCode,canonicalCode]⟩

lemma canonical_before {n m : ℕ} (r : Fin n → ℕ) (e : Fin m)
    (x y : Taxon (Fin n)) : Before (localCode (canonicalCode r) e) 0 x y := by
  intro d hd
  exact False.elim (not_lt_of_ge (Fin.zero_le d) hd)

lemma canonical_display_of_port {n m : ℕ} (r : Fin n → ℕ) (e : Fin m)
    (x y z : Taxon (Fin n))
    (h : portTriplet ((localCode (canonicalCode r) e).address x 0)
      ((localCode (canonicalCode r) e).address y 0)
      ((localCode (canonicalCode r) e).address z 0)) :
    Displays (localCode (canonicalCode r) e) x y z :=
  ⟨0,canonical_before r e x y,canonical_before r e x z,h⟩

lemma canonical_scaffold {n m : ℕ} (r : Fin n → ℕ) (e : Fin m) :
    Scaffold (localCode (canonicalCode r) e) := by
  have hb : 0 < Finset.univ.sup r + 2 + e.val := by omega
  unfold Scaffold
  refine ⟨?_,?_,?_,?_⟩
  all_goals apply canonical_display_of_port
  all_goals simp [localCode,localLabel,canonicalCode,portTriplet,Prod.mk.injEq]
  all_goals omega

lemma canonical_good {n m : ℕ} (r : Fin n → ℕ) (e : Fin m) (v : Fin n) :
    Good (localCode (canonicalCode r) e) v := by
  have hv : r v ≤ Finset.univ.sup r := Finset.le_sup (Finset.mem_univ v)
  constructor
  all_goals apply canonical_display_of_port
  all_goals simp [localCode,localLabel,canonicalCode,portTriplet,Prod.mk.injEq]
  all_goals omega

lemma canonical_data {n m : ℕ} (r : Fin n → ℕ) (e : Fin m) (u v : Fin n) :
    Displays (localCode (canonicalCode r) e) .z (.var v) (.var u) ↔ r u < r v := by
  have hs : ¬((localCode (canonicalCode r) e).address .z 0 =
      (localCode (canonicalCode r) e).address (.var v) 0 ∧
      (localCode (canonicalCode r) e).address .z 0 =
      (localCode (canonicalCode r) e).address (.var u) 0) := by
    simp [localCode,localLabel,canonicalCode]
  rw [displays_at_split (localCode (canonicalCode r) e) 0 .z (.var v) (.var u)
    (canonical_before r e .z (.var v)) (canonical_before r e .z (.var u)) hs]
  change portTriplet none (some (false,r v + 1)) (some (false,r u + 1)) ↔ _
  rw [bottom_order]
  omega

theorem canonical_score {n m : ℕ} {A : Arcs n m} (hA : NoLoops A)
    (r : Fin n → ℕ) : inputScore A (canonicalCode r) =
      8 * (m : ℚ) + sourceScore A r := by
  rw [inputScore_eq hA]
  have he : ∀ e, blockScore A (canonicalCode r) e =
      8 + bit (r (A.tail e) < r (A.head e)) := by
    intro e
    have ha := anchorCount_eq (canonical_scaffold r e)
    have hu := good_guardCount (canonical_good r e (A.tail e))
    have hv := good_guardCount (canonical_good r e (A.head e))
    norm_num [blockScore,ha,hu,hv,canonical_data]
  simp [targetScore,he,sourceScore,Finset.sum_add_distrib,mul_comm]

/-- All source and private leaves have different addresses, including tied ranks. -/
theorem canonical_injective {n m : ℕ} (r : Fin n → ℕ) :
    Function.Injective (canonicalCode (m := m) r).address := by
  intro x y h
  have h0 := congrFun h (0 : Fin 2)
  have h1 := congrFun h (1 : Fin 2)
  cases x <;> cases y <;> simp_all [canonicalCode,Prod.mk.injEq]
  all_goals first
    | omega
    | (apply Fin.ext; omega)
    | (rename_i v e; have hv : r v ≤ Finset.univ.sup r :=
        Finset.le_sup (Finset.mem_univ v); omega)
    | (rename_i e v; have hv : r v ≤ Finset.univ.sup r :=
        Finset.le_sup (Finset.mem_univ v); omega)

lemma reversal_sum {n m : ℕ} {A : Arcs n m} (hA : NoLoops A) :
    sourceScore A (fun v => v.val) + sourceScore A (fun v => n - 1 - v.val) = (m : ℚ) := by
  have hedge : ∀ e, bit ((A.tail e).val < (A.head e).val) +
      bit (n - 1 - (A.tail e).val < n - 1 - (A.head e).val) = 1 := by
    intro e
    have hu := (A.tail e).isLt
    have hv := (A.head e).isLt
    have hne : (A.tail e).val ≠ (A.head e).val := fun h => hA e (Fin.ext h)
    rcases lt_trichotomy (A.tail e).val (A.head e).val with h | h | h
    · have hr : ¬n - 1 - (A.tail e).val < n - 1 - (A.head e).val := by omega
      simp [bit,h,hr]
    · exact False.elim (hne h)
    · have hr : n - 1 - (A.tail e).val < n - 1 - (A.head e).val := by omega
      have hn : ¬(A.tail e).val < (A.head e).val := by omega
      simp [bit,hn,hr]
  unfold sourceScore
  rw [← Finset.sum_add_distrib]
  simp_rw [hedge]
  simp

lemma mass_le_twice_opt {n m : ℕ} {A : Arcs n m} (hA : NoLoops A) :
    (m : ℚ) ≤ 2 * sourceOpt A := by
  have hf := sourceScore_le_opt A (fun v => v.val)
  have hr := sourceScore_le_opt A (fun v => n - 1 - v.val)
  have hs := reversal_sum hA
  linarith

lemma sourceScore_le_mass {n m : ℕ} (A : Arcs n m) (r : Fin n → ℕ) :
    sourceScore A r ≤ (m : ℚ) := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun e _ => bit_le_one (r (A.tail e) < r (A.head e)))
  simpa [sourceScore] using h

lemma sourceOpt_le_mass {n m : ℕ} (A : Arcs n m) : sourceOpt A ≤ (m : ℚ) := by
  rcases sourceOpt_attained A with ⟨r,hr⟩
  rw [← hr]
  exact sourceScore_le_mass A r

/-- Exact optimum for a genuine set of distinct unweighted triplets. -/
theorem exact_optimum {n m : ℕ} {A : Arcs n m} (hA : NoLoops A) :
    IsGreatest {q : ℚ | ∃ N : GallCode (Leaf n m), inputScore A N = q}
      (8 * (m : ℚ) + sourceOpt A) := by
  constructor
  · rcases sourceOpt_attained A with ⟨r,hr⟩
    refine ⟨canonicalCode r, ?_⟩
    rw [canonical_score hA,hr]
  · rintro q ⟨N,rfl⟩
    rcases input_repair hA N with ⟨r,_,hr⟩
    exact hr.trans (add_le_add_right (sourceScore_le_opt A r) _)

theorem reduction_bounds {n m : ℕ} {A : Arcs n m} (hA : NoLoops A)
    (N : GallCode (Leaf n m)) :
    8 * (m : ℚ) + sourceOpt A ≤ 17 * sourceOpt A ∧
    ∃ r : Fin n → ℕ, Function.Injective r ∧ sourceOpt A - sourceScore A r ≤
      (8 * (m : ℚ) + sourceOpt A) - inputScore A N := by
  have hm := mass_le_twice_opt hA
  constructor
  · linarith
  · rcases input_repair hA N with ⟨r,hri,hr⟩
    exact ⟨r,hri,by linarith⟩

theorem approximation_transfer {n m : ℕ} {A : Arcs n m} (hA : NoLoops A)
    (N : GallCode (Leaf n m)) (ε : ℚ) (hε : 0 ≤ ε)
    (hN : (1 - ε) * (8 * (m : ℚ) + sourceOpt A) ≤ inputScore A N) :
    ∃ r : Fin n → ℕ, Function.Injective r ∧
      (1 - 17 * ε) * sourceOpt A ≤ sourceScore A r := by
  rcases reduction_bounds hA N with ⟨hsize,r,hri,hr⟩
  have hm := mul_le_mul_of_nonneg_left hsize hε
  exact ⟨r,hri,by nlinarith⟩

theorem reduction_family_approximation {n m : ℕ} {A : Arcs n m} (hA : NoLoops A) :
    ∃ r : Fin n → ℕ, (17 / 18 : ℚ) * (8 * (m : ℚ) + sourceOpt A) ≤
      inputScore A (canonicalCode r) := by
  have hm : (0 : ℚ) ≤ m := Nat.cast_nonneg _
  have ho := sourceOpt_le_mass A
  have hs := reversal_sum hA
  by_cases h : sourceScore A (fun v => v.val) ≤ sourceScore A (fun v => n - 1 - v.val)
  · refine ⟨fun v => n - 1 - v.val, ?_⟩
    rw [canonical_score hA]
    nlinarith
  · refine ⟨fun v => v.val, ?_⟩
    have h' := le_of_lt (lt_of_not_ge h)
    rw [canonical_score hA]
    nlinarith

end TripletHardness.Unweighted
