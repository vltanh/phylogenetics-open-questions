module
public import RMNetwork.Window
import Mathlib.Tactic
@[expose] public noncomputable section
namespace RMNetwork
open Finset Filter
open scoped Classical Topology

private lemma diffTransition {r : ℕ} (a b : Choice r) :
    Differentiable ℝ (fun p : ℝ => transition p a b) := by
  unfold transition
  apply Differentiable.fun_finsetProd
  intro i _
  by_cases e : a i = b i <;> simp only [e, ↓reduceIte] <;> fun_prop

private lemma diffEmission {n r q : ℕ} (M : Network n r) (s : Choice r) (a : Pattern n q) :
    Differentiable ℝ (fun μ : ℝ => emission M μ s a) := by
  unfold emission
  apply Differentiable.mul (differentiable_const _)
  apply Differentiable.fun_sum
  intro labels _
  by_cases h : ∀ x, labels (M.leaf x) = a x
  · simp only [ite_eq_left h]
    apply Differentiable.fun_finsetProd
    intro uv _
    unfold mutation
    by_cases e : labels uv.1 = labels uv.2 <;> simp only [e, ↓reduceIte] <;> fun_prop
  · simp only [h, ↓reduceIte]
    exact differentiable_const _

private lemma diffSuffix {n r q : ℕ} (M : Network n r) (w : List (Pattern n q)) (a : Choice r) :
    Differentiable ℝ (fun z : ℝ × ℝ => suffixLaw M z.1 z.2 w a) := by
  induction w generalizing a with
  | nil => simp only [suffixLaw]; exact differentiable_const _
  | cons b w ih =>
    simp only [suffixLaw]
    apply Differentiable.fun_sum
    intro i _
    exact (((diffTransition a i).comp differentiable_snd).mul
      ((diffEmission M i b).comp differentiable_fst)).mul (ih i)

variable {k : ℕ}

private lemma diffWords {n r q : ℕ} (M : Network n r) :
    Differentiable ℝ (fun (z : ℝ × ℝ) (w : Word n q k) =>
      wordLaw M z.1 z.2 (List.ofFn w)) := by
  apply differentiable_pi.mpr
  intro w
  cases List.ofFn w with
  | nil => simp only [wordLaw]; exact differentiable_const _
  | cons a w =>
    simp only [wordLaw, div_eq_mul_inv]
    refine Differentiable.mul ?_ (differentiable_const _)
    apply Differentiable.fun_sum
    intro s _
    exact ((diffEmission M s a).comp differentiable_fst).mul (diffSuffix M w s)

private lemma roundUnit (x : ℝ) (hx : 0 ≤ x) (h1 : x ≤ 1) :
    ∃ u : ∀ s : ℕ, Fin (s+1), ∀ s : ℕ, 0 < s →
      dist ((↑(u s).val : ℝ) / s) x ≤ 1 / (s : ℝ) := by
  have a (s : ℕ) : ⌊x * s⌋₊ ≤ s :=
    Nat.floor_le_of_le (mul_le_of_le_one_left (by positivity) h1)
  refine ⟨fun s => ⟨_, Nat.lt_succ_of_le (a s)⟩, ?_⟩
  intro s hs
  have sp : 0 < (s : ℝ) := by positivity
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr
    ((div_le_iff₀ sp).mpr (Nat.floor_le (mul_nonneg hx sp.le))))]
  field_simp
  linarith only [Nat.lt_floor_add_one (x * (s : ℝ))]

private lemma fixedStage {q : ℕ} {μ p : ℝ} (h : Admissible q μ p)
    {z : ℕ → ℝ × ℝ} (hz : Tendsto z atTop (𝓝 (μ,p))) :
    ∃ j : ℕ, 0 < j ∧ ∀ᶠ s : ℕ in atTop, InStage q j (z s).1 (z s).2 := by
  obtain ⟨hm, hm', hp, hp', hv⟩ := h
  have tend := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  obtain ⟨j, hj, a, b, c, d, e⟩ := ((eventually_gt_atTop (0 : ℕ)).and <|
    (tend.eventually_lt_const hm).and <|
    (tend.eventually_lt_const (sub_pos.mpr hm')).and <|
    (tend.eventually_lt_const hp).and <|
    (tend.eventually_lt_const (sub_pos.mpr hp')).and <|
    (tend.eventually_lt_const (abs_pos.mpr (sub_ne_zero.mpr hv)))).exists
  refine ⟨j, hj, ?_⟩
  have hz₁ : Tendsto (fun s => (z s).1) atTop (𝓝 μ) := hz.fst_nhds
  have hz₂ : Tendsto (fun s => (z s).2) atTop (𝓝 p) := hz.snd_nhds
  filter_upwards [hz₁.eventually_const_lt a, hz₁.eventually_lt_const (lt_sub_comm.mp b),
    hz₂.eventually_const_lt c, hz₂.eventually_lt_const (lt_sub_comm.mp d),
    (hz₂.sub_const (1/2)).abs.eventually_const_lt e] with s h₁ h₂ h₃ h₄ h₅
  exact ⟨h₁.le, h₂.le, h₃.le, h₄.le, h₅.le⟩

private lemma smoothApprox {ι : Type} [Fintype ι] (f : ℝ × ℝ → ι → ℝ)
    (hf : Differentiable ℝ f) (x : ℝ × ℝ) (z : ℕ → ℝ × ℝ)
    (hz : Tendsto z atTop (𝓝 x)) (hd : ∀ s : ℕ, 0 < s → dist (z s) x ≤ 1/(s : ℝ)) :
    ∀ᶠ s : ℕ in atTop, ∀ i, |f (z s) i - f x i| ^ 4 ≤ 1/(16 * (s : ℝ)) := by
  obtain ⟨C, hC, bound⟩ := (hf x).isBigO_sub.exists_pos
  have grow : Tendsto (fun n : ℕ => (n : ℝ)^3) atTop atTop :=
    (tendsto_pow_atTop (by decide : 3 ≠ 0)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0, hz.eventually bound.bound,
    grow.eventually (eventually_ge_atTop (16 * C ^ 4))] with s hs h hg
  have sp : 0 < (s : ℝ) := by positivity
  have estimate : dist (f (z s)) (f x) ≤ C * (1 / (s : ℝ)) := by
    rw [dist_eq_norm]
    exact h.trans (mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact hd _ hs) hC.le)
  intro i
  have e := (dist_pi_le_iff (by positivity : 0 ≤ C * (1 / (s : ℝ)))).mp estimate i
  rw [Real.dist_eq] at e
  refine (pow_le_pow_left₀ (abs_nonneg _) e 4).trans ?_
  field_simp
  linarith only [hg]

private lemma foldMaxIff {ι : Type} (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i)
    (l : List ι) (b a : ℝ) (ha : 0 ≤ a) :
    (l.foldl (fun t w => max t (f w)) a)^4 ≤ b ↔ a^4 ≤ b ∧ ∀ i ∈ l, (f i)^4 ≤ b := by
  induction l generalizing a with
  | nil => simp
  | cons i t ih =>
    have h : (max a (f i))^4 ≤ b ↔ a^4 ≤ b ∧ (f i)^4 ≤ b := by
      constructor
      · intro u
        exact ⟨(pow_le_pow_left₀ ha (le_max_left _ _) _).trans u,
          (pow_le_pow_left₀ (hf i) (le_max_right _ _) _).trans u⟩
      · rintro ⟨u,v⟩
        rcases max_choice a (f i) with e|e
        · rwa [e]
        · rwa [e]
    rw [List.foldl_cons, ih _ (ha.trans (le_max_left _ _)), h]
    simp [and_assoc]

private lemma maxErrorIff {n q : ℕ} (M : Candidate n) (μ p : ℝ) (s : ℕ)
    (data : List (Pattern n q)) :
    (Window.maxError k M μ p s data)^4 ≤ 1/(s : ℝ) ↔ ∀ w : Word n q k,
      |empirical s k data (List.ofFn w) - wordLaw M.2 μ p (List.ofFn w)|^4 ≤
      1/(s : ℝ) := by
  unfold Window.maxError
  rw [foldMaxIff _ (fun _ => abs_nonneg _) _ _ _ le_rfl]
  simp

private lemma fourthTriangle (x y z : ℝ) :
    |x - y|^4 ≤ 8 * (|z - x|^4 + |z - y|^4) := by
  have h := abs_sub_le x z y
  rw [abs_sub_comm x z] at h
  refine (pow_le_pow_left₀ (abs_nonneg _) h 4).trans ?_
  set a := |z - x|
  set b := |z - y|
  have i : 0 ≤ a := abs_nonneg _
  have j : 0 ≤ b := abs_nonneg _
  have p : 0 ≤ (a-b)^2 * (7*a^2+10*a*b+7*b^2) := by positivity
  linarith only [p]

private lemma trueFits {n q : ℕ} {μ p : ℝ} (alphabet : 2 ≤ q) (params : Admissible q μ p)
    (M : Candidate n) (P : Word n q k → ℝ)
    (matchLaw : ∀ w, wordLaw M.2 μ p (List.ofFn w) = P w) :
    ∃ j : ℕ, 0 < j ∧ ∀ᶠ s : ℕ in atTop, ∀ data : List (Pattern n q),
      (∀ w, |empirical s k data (List.ofFn w) - P w|^4 ≤ 1/(16 * (s:ℝ))) →
      Window.stageFits k j s data M := by
  have hq : 1 ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
  have hm : μ ≤ 1 := params.2.1.le.trans (one_div_le_one_div_of_le zero_lt_one hq |>.trans
    (by norm_num))
  obtain ⟨u, hu⟩ := roundUnit μ params.1.le hm
  obtain ⟨v, hv⟩ := roundUnit p params.2.2.1.le params.2.2.2.1.le
  let z (s : ℕ) := ((↑(u s).val : ℝ)/s, (↑(v s).val : ℝ)/s)
  have hd (s : ℕ) (hs : 0 < s) : dist (z s) (μ,p) ≤ 1/(s : ℝ) :=
    max_le (hu s hs) (hv s hs)
  have hz : Tendsto z atTop (𝓝 (μ,p)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      tendsto_one_div_atTop_nhds_zero_nat (Eventually.of_forall fun _ => dist_nonneg)
      ((eventually_gt_atTop 0).mono hd)
  obtain ⟨j, hj, stage⟩ := fixedStage params hz
  refine ⟨j, hj, ?_⟩
  filter_upwards [stage, smoothApprox _ (diffWords (k := k) (q := q) M.2) _ z hz hd]
    with s hs near data close
  refine ⟨u s, v s, hs, (maxErrorIff (k := k) _ _ _ s data).mpr ?_⟩
  intro w
  have approx := near w
  rw [matchLaw w, abs_sub_comm] at approx
  have samples := close w
  rw [abs_sub_comm] at samples
  refine (fourthTriangle _ _ (P w)).trans ((mul_le_mul_of_nonneg_left
    (add_le_add samples approx) (by norm_num : (0:ℝ) ≤ 8)).trans ?_)
  apply le_of_eq
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private lemma stageCompact (q j : ℕ) : IsCompact {x : ℝ × ℝ | InStage q j x.1 x.2} := by
  have eq : {x : ℝ × ℝ | InStage q j x.1 x.2} =
      (Set.Icc (1/(j:ℝ)) (1/(q:ℝ) - 1/(j:ℝ)) ×ˢ Set.Icc (1/(j:ℝ)) (1 - 1/(j:ℝ))) ∩
      {x : ℝ × ℝ | 1/(j:ℝ) ≤ |x.2 - 1/2|} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_prod, Set.mem_Icc,
      InStage, and_assoc]
  rw [eq]
  exact (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le continuous_const
    (continuous_snd.sub continuous_const).abs)

private lemma stageAdmissible {q j : ℕ} {u v : ℝ} (hj : 0 < j)
    (h : InStage q j u v) : Admissible q u v := by
  have hj' : 0 < 1/(j:ℝ) := by positivity
  obtain ⟨a,b,c,d,e⟩ := h
  refine ⟨hj'.trans_le a, b.trans_lt (sub_lt_self _ hj'), hj'.trans_le c,
    d.trans_lt (sub_lt_self _ hj'), ?_⟩
  exact sub_ne_zero.mp (abs_pos.mp (hj'.trans_le e))

private lemma stageMono {n q s i j : ℕ} (hi : 0 < i) (hij : i ≤ j)
    {M : Candidate n} {data : List (Pattern n q)}
    (fit : Window.stageFits k i s data M) : Window.stageFits k j s data M := by
  have h := one_div_le_one_div_of_le (by exact_mod_cast hi : (0:ℝ) < i)
    (by exact_mod_cast hij : (i:ℝ) ≤ j)
  obtain ⟨u,v,⟨a,b,c,d,e⟩,close⟩ := fit
  exact ⟨u,v,⟨h.trans a, b.trans (sub_le_sub_left h _), h.trans c,
    d.trans (sub_le_sub_left h _), h.trans e⟩,close⟩

private lemma wrongExcluded {n q j : ℕ} (hj : 0 < j)
    (M : Candidate n) (P : Word n q k → ℝ)
    (wrong : ∀ u v, Admissible q u v →
      ¬∀ w, P w = wordLaw M.2 u v (List.ofFn w)) :
    ∀ᶠ s : ℕ in atTop, ∀ data : List (Pattern n q),
      (∀ w, |empirical s k data (List.ofFn w) - P w|^4 ≤ 1/(16 * (s:ℝ))) →
      ¬Window.stageFits k j s data M := by
  let F (x : ℝ × ℝ) (w : Word n q k) := wordLaw M.2 x.1 x.2 (List.ofFn w)
  let K := {x : ℝ × ℝ | InStage q j x.1 x.2}
  have closed : IsClosed (F '' K) :=
    ((stageCompact q j).image (diffWords (k := k) M.2).continuous).isClosed
  have hP : P ∈ (F '' K)ᶜ := by
    rintro ⟨z, hz, eq⟩
    exact wrong z.1 z.2 (stageAdmissible hj hz) (fun w => congrFun eq.symm w)
  obtain ⟨δ, hδ, ball⟩ := Metric.isOpen_iff.mp closed.isOpen_compl P hP
  have tend := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have pos : 0 < δ^4 / 16 := by positivity
  filter_upwards [tend.eventually_lt_const pos] with s hs data samples hit
  obtain ⟨u,v,huv,fit⟩ := hit
  let z := ((u.val : ℝ)/s, (v.val : ℝ)/s)
  have mem : F z ∈ F '' K := ⟨z,huv,rfl⟩
  refine (ball ?_) mem
  apply (dist_pi_lt_iff hδ).mpr
  intro w
  rw [Real.dist_eq]
  apply (pow_lt_pow_iff_left₀ (abs_nonneg _) hδ.le (by decide : 4 ≠ 0)).mp
  have fitted := (maxErrorIff (k := k) _ _ _ _ _).mp fit w
  refine (fourthTriangle _ _ (empirical s _ data (List.ofFn w))).trans_lt
    ((mul_le_mul_of_nonneg_left (add_le_add fitted (samples w))
      (by norm_num : (0:ℝ) ≤ 8)).trans_lt ?_)
  have e : 1/(16 * (s:ℝ)) ≤ 1 / (s:ℝ) := by
    rw [show 1/(16 * (s:ℝ)) = (1 / (s:ℝ))/16 by ring]
    exact div_le_self (by positivity) (by norm_num)
  linarith only [e, hs]

private lemma memSchedule {n j i : ℕ} {candidates : List (Candidate n)} {M : Candidate n} :
    (i,M) ∈ stageSchedule j candidates ↔ 0 < i ∧ i ≤ j ∧ M ∈ candidates := by
  unfold stageSchedule
  simp only [List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨t, ht, A, hA, rfl, rfl⟩
    exact ⟨Nat.succ_pos t, ht, hA⟩
  · rintro ⟨hi,hij,hM⟩
    exact ⟨i-1, by omega, M, hM, by omega, rfl⟩

private lemma selectedFits {n q j s : ℕ} (hj : 0 < j) (hjs : j ≤ s)
    (candidates : List (Candidate n)) (fallback : Candidate n) (data : List (Pattern n q))
    (hit : ∃ M ∈ candidates, Window.stageFits k j s data M) :
    Window.estimate k candidates fallback s data ∈ candidates ∧
      Window.stageFits k j s data (Window.estimate k candidates fallback s data) := by
  let fits : ℕ × Candidate n → Bool := fun e => decide (Window.stageFits k e.1 s data e.2)
  obtain ⟨M,hM,h⟩ := hit
  have head : ∃ tail, stageSchedule s candidates = stageSchedule j candidates ++ tail := by
    unfold stageSchedule
    rw [← Nat.add_sub_of_le hjs, List.range_add, List.flatMap_append]
    exact ⟨_,rfl⟩
  obtain ⟨tail,eq⟩ := head
  cases he : (stageSchedule j candidates).find? fits with
  | none =>
    have bad := (List.find?_eq_none.mp he) (j,M) (memSchedule.mpr ⟨hj,le_rfl,hM⟩)
    exact (bad (decide_eq_true h)).elim
  | some e =>
    obtain ⟨i,A⟩ := e
    obtain ⟨hi,hij,hA⟩ := memSchedule.mp (List.mem_of_find?_eq_some he)
    have yes := List.find?_some he
    have good : Window.stageFits k i s data A := of_decide_eq_true yes
    have out : Window.estimate k candidates fallback s data = A := by
      change (((stageSchedule s candidates).find? fits).map Prod.snd).getD fallback = A
      rw [eq, List.find?_append, he]
      rfl
    rw [out]
    exact ⟨hA,stageMono hi hij good⟩

theorem window_selects {n r q : ℕ} (taxa : 2 ≤ n) (alphabet : 2 ≤ q)
    (N : Network n r) (μ p : ℝ) (params : Admissible q μ p)
    (candidates : List (Candidate n)) (fallback : Candidate n)
    (includes : ∃ M ∈ candidates, ∀ w : Word n q k,
      wordLaw M.2 μ p (List.ofFn w) = wordLaw N μ p (List.ofFn w))
    (distinguish : ∀ M ∈ candidates, ∀ u v, Admissible q u v →
      (∀ w : Word n q k,
       wordLaw N μ p (List.ofFn w) = wordLaw M.2 u v (List.ofFn w)) → N.Isomorphic M.2) :
    ∀ᶠ s : ℕ in atTop, ∀ data : List (Pattern n q),
      (∀ w : Word n q k,
       |empirical s k data (List.ofFn w) - wordLaw N μ p (List.ofFn w)|^4 ≤
          1/(16*(s:ℝ))) →
      N.Isomorphic (Window.estimate k candidates fallback s data).2 := by
  have _ := taxa
  let P (w : Word n q k) := wordLaw N μ p (List.ofFn w)
  obtain ⟨M,hM,matchLaw⟩ := includes
  obtain ⟨j,hj,hit⟩ := trueFits alphabet params M P matchLaw
  have ok : ∀ᶠ s : ℕ in atTop, ∀ A ∈ candidates.toFinset, ∀ data : List (Pattern n q),
      (∀ w, |empirical s k data (List.ofFn w) - P w|^4 ≤ 1/(16 * (s:ℝ))) →
      Window.stageFits k j s data A → N.Isomorphic A.2 := by
    apply candidates.toFinset.eventually_all.mpr
    intro A hA
    by_cases eq : N.Isomorphic A.2
    · exact Eventually.of_forall fun _ _ _ _ => eq
    have wrong : ∀ u v, Admissible q u v → ¬∀ w, P w = wordLaw A.2 u v (List.ofFn w) :=
      fun u v ha same => eq (distinguish A (List.mem_toFinset.mp hA) u v ha same)
    filter_upwards [wrongExcluded hj A P wrong] with s nofit data near fit
    exact (nofit data near fit).elim
  filter_upwards [eventually_ge_atTop j, hit, ok] with s hs success correct data close
  obtain ⟨mem,fit⟩ := selectedFits hj hs candidates fallback data ⟨M,hM,success data close⟩
  exact correct _ (List.mem_toFinset.mpr mem) data close fit

end RMNetwork
