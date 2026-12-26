module
public import DefinitiveQuartets.Defs

@[expose] public section

namespace DefinitiveQuartets

open scoped BigOperators

variable {Instance Query Reply Tree : Type}

private theorem scan_single_parent (p : Program Query Reply Tree) (view : Query → Tree → Reply)
    (tree : Tree) :
    p.scan (Possible {tree} view) = Result.unique (p.run (fun q => view q tree)) := by
  classical
  induction p with
  | done tree => rfl
  | ask q next ih =>
    have h : ∃! r, Possible {tree} view q r := by
      refine ⟨view q tree, ⟨tree, by simp, rfl⟩, ?_⟩
      rintro r ⟨t, ht, heq⟩
      rwa [Set.mem_singleton_iff.mp ht, eq_comm] at heq
    have selected : Classical.choose h = view q tree :=
      h.unique (Classical.choose_spec h).1 ⟨tree, by simp, rfl⟩
    simp only [Program.scan, dite_eq_left h, selected, Program.run]
    exact ih (view q tree)

private theorem unique_scan_follows_parent (p : Program Query Reply Tree)
    (trees : Set Tree) (view : Query → Tree → Reply) (t tree : Tree)
    (ht : t ∈ trees) (hscan : p.scan (Possible trees view) = Result.unique tree) :
    p.run (fun q => view q t) = tree := by
  classical
  induction p with
  | done val => simpa [Program.scan] using hscan
  | ask q next ih =>
    have feasible : Possible trees view q (view q t) := ⟨t, ht, rfl⟩
    by_cases unique : ∃! r, Possible trees view q r
    · have selected : Classical.choose unique = view q t :=
        unique.unique (Classical.choose_spec unique).1 feasible
      simp only [Program.scan, dite_eq_left unique, selected] at hscan
      exact ih _ hscan
    · have hSome : ∃ r, Possible trees view q r := ⟨_, feasible⟩
      simp [Program.scan, unique, hSome] at hscan

/-- Theorem 2. Finishing the trace certifies uniqueness among all parents. -/
theorem singleton_trace (p : Program Query Reply Tree) (trees : Set Tree)
    (view : Query → Tree → Reply) (correct : p.Recovers view)
    (rootQuery : ∃ q next, p = Program.ask q next) (tree : Tree) :
    p.scan (Possible trees view) = Result.unique tree ↔ trees = {tree} := by
  classical
  constructor
  · intro scan
    have parentExists : ∃ t, t ∈ trees := by
      by_contra empty
      obtain ⟨q, next, rfl⟩ := rootQuery
      have off : ¬ ∃ r, Possible trees view q r := by
        rintro ⟨r, t, ht, _⟩
        exact empty ⟨t, ht⟩
      have offUnique : ¬ ∃! r, Possible trees view q r := fun h => off h.exists
      simp [Program.scan, offUnique, off] at scan
    obtain ⟨a, ha⟩ := parentExists
    have every (t : Tree) (ht : t ∈ trees) : t = tree :=
      (correct t).symm.trans (unique_scan_follows_parent p trees view t tree ht scan)
    ext t
    simp only [Set.mem_singleton_iff]
    exact ⟨every t, fun ht => by simpa [ht, every a ha] using ha⟩
  · intro h
    rw [h, scan_single_parent p view tree, correct tree]

private theorem compatible_scan (p : Program Query Reply Tree)
    (trees : Set Tree) (view : Query → Tree → Reply) (t : Tree) (ht : t ∈ trees) :
    p.scan (Possible trees view) ≠ Result.incompatible := by
  classical
  induction p with
  | done t => simp [Program.scan]
  | ask q next ih =>
    have feasible : ∃ r, Possible trees view q r := ⟨view q t, t, ht, rfl⟩
    by_cases one : ∃! r, Possible trees view q r
    · simpa only [Program.scan, dite_eq_left one] using ih (Classical.choose one)
    · simp [Program.scan, one, feasible]

/-- Theorem 2. A queried program reports incompatibility exactly when the family is empty. -/
theorem incompatible_trace (p : Program Query Reply Tree) (trees : Set Tree)
    (view : Query → Tree → Reply) (rootQuery : ∃ q next, p = Program.ask q next) :
    p.scan (Possible trees view) = Result.incompatible ↔ trees = ∅ := by
  classical
  constructor
  · intro h
    ext t
    exact ⟨fun ht => (compatible_scan p trees view t ht h).elim, by simp⟩
  · intro h
    obtain ⟨q, next, rfl⟩ := rootQuery
    have noReply : ¬ ∃ r, Possible trees view q r := by simp [h, Possible]
    have notUnique : ¬ ∃! r, Possible trees view q r := fun h => noReply h.exists
    simp [Program.scan, notUnique, noReply]

/-- Theorem 2. A returned ambiguous query has two distinct feasible replies. -/
theorem ambiguous_reply (p : Program Query Reply Tree) (trees : Set Tree)
    (view : Query → Tree → Reply) (q : Query)
    (ambiguous : p.scan (Possible trees view) = Result.ambiguous q) :
    ∃ t ∈ trees, ∃ u ∈ trees, view q t ≠ view q u := by
  classical
  induction p with
  | done tree => simp [Program.scan] at ambiguous
  | ask query next ih =>
    by_cases one : ∃! r, Possible trees view query r
    · simp only [Program.scan, dite_eq_left one] at ambiguous
      exact ih _ ambiguous
    · by_cases someReply : ∃ r, Possible trees view query r
      · have eq : query = q := by simpa [Program.scan, one, someReply] using ambiguous
        subst q
        obtain ⟨r, hr⟩ := someReply
        have two : ∃ s, Possible trees view query s ∧ s ≠ r := by
          by_contra noTwo
          exact one ⟨r, hr, fun s hs => by
            by_contra hsr
            exact noTwo ⟨s, hs, hsr⟩⟩
        obtain ⟨s, ⟨u, hu, hsu⟩, hsr⟩ := two
        obtain ⟨t, ht, hrt⟩ := hr
        exact ⟨t, ht, u, hu, by simpa [hrt, hsu] using hsr.symm⟩
      · simp [Program.scan, one, someReply] at ambiguous

/-- Corollary 3, the two oracle reductions behind the polynomial-time equivalence.
    The efficiency of the concrete reconstruction program is proved in the paper. -/
theorem unique_family_iff_single_extension [DecidableEq Reply] (family : Set Instance)
    (parents : Instance → Set Tree) (view : Query → Tree → Reply)
    (strategy : Instance → Program Query Reply Tree)
    (correct : ∀ i ∈ family, (strategy i).Recovers view)
    (defined : ∀ i ∈ family, ∃ tree, parents i = {tree}) :
    (∀ d, AnswersReconstruction family parents d →
      AnswersFeasibility family parents view (encodeFromDecoder view d)) ∧
    (∀ o, AnswersFeasibility family parents view o →
      AnswersReconstruction family parents (decodeFromOracle strategy o)) := by
  constructor
  · intro decoder hd i hi q r
    obtain ⟨tree, parentsEq, output⟩ := hd i hi
    simp [encodeFromDecoder, parentsEq, output, Possible]
  · intro oracle ho i hi
    obtain ⟨tree, parentsEq⟩ := defined i hi
    have same : (fun q r => oracle i q r = true) = Possible (parents i) view := by
      funext q r
      exact propext (ho i hi q r)
    refine ⟨tree, parentsEq, ?_⟩
    simp [decodeFromOracle, same, parentsEq, scan_single_parent, correct i hi tree]

/-- Theorem 2, query bound. `sizes k t` counts eligible attachment edges before
    the `t`th query of the insertion after `k` non-anchor leaves. -/
theorem centroid_recursion_bound (n : ℕ) (hn : 4 ≤ n)
    (queries : ℕ → ℕ) (sizes : ℕ → ℕ → ℕ)
    (initial : ∀ k ∈ Finset.Icc 2 (n - 2), sizes k 0 ≤ 2 * k - 1)
    (active : ∀ k ∈ Finset.Icc 2 (n - 2), ∀ t < queries k, 2 ≤ sizes k t)
    (step : ∀ k ∈ Finset.Icc 2 (n - 2), ∀ t < queries k,
      sizes k (t + 1) - 1 ≤ (sizes k t - 1) / 2) :
    3 * (∑ k ∈ Finset.Icc 2 (n - 2), queries k) ≤ 3 * (n - 3) * Nat.clog 2 (2 * n - 5) := by
  have query_bound (k : ℕ) (hk : k ∈ Finset.Icc 2 (n - 2)) :
      queries k ≤ Nat.clog 2 (2*k - 1) := by
    let excess (t : ℕ) := sizes k t - 1
    have decay (t : ℕ) (ht : t ≤ queries k) : 2^t * excess t ≤ excess 0 := by
      induction t with
      | zero => simp
      | succ t ih =>
        have h := step k hk t (by omega)
        have h2 : 2 * excess (t+1) ≤ excess t := by dsimp [excess]; omega
        rw [pow_succ, Nat.mul_assoc]
        exact (Nat.mul_le_mul_left (2^t) h2).trans (ih (by omega))
    let d := Nat.clog 2 (2*k - 1)
    apply Nat.le_of_not_gt
    intro h
    have activeAt := active k hk d h
    have exceeds : 1 ≤ excess d := by dsimp [excess]; omega
    have powBound := Nat.le_pow_clog (by decide : 1 < 2) (2*k - 1)
    have cap := initial k hk
    have h2 := (Nat.mul_le_mul_left (2^d) exceeds).trans (decay d h.le)
    rw [Nat.mul_one] at h2
    change 2*k - 1 ≤ 2^d at powBound
    have impossible := powBound.trans h2
    change 2*k - 1 ≤ sizes k 0 - 1 at impossible
    have lower := (Finset.mem_Icc.mp hk).1
    omega
  have count_bound : (∑ k ∈ Finset.Icc 2 (n - 2), queries k) ≤
      (Finset.Icc 2 (n - 2)).card * Nat.clog 2 (2*n - 5) := by
    calc
      _ ≤ ∑ _k ∈ Finset.Icc 2 (n - 2), Nat.clog 2 (2*n - 5) := by
        refine Finset.sum_le_sum fun k hk => (query_bound k hk).trans ?_
        have upper := (Finset.mem_Icc.mp hk).2
        exact Nat.clog_mono_right 2 (by omega)
      _ = _ := by simp
  have card : (Finset.Icc 2 (n - 2)).card = n - 3 := by rw [Nat.card_Icc]; omega
  rw [card] at count_bound
  simpa [Nat.mul_assoc] using Nat.mul_le_mul_left 3 count_bound

/-- Theorem 1 uses the published solution bijection at precisely zero and one solutions. -/
theorem parsimonious_zero_one {Source Target : Type} (bijection : Source ≃ Target) :
    (IsEmpty Source ↔ IsEmpty Target) ∧
      ((Nonempty Source ∧ Subsingleton Source) ↔ (Nonempty Target ∧ Subsingleton Target)) := by
  constructor
  · exact ⟨fun ⟨h⟩ => ⟨fun x => h (bijection.symm x)⟩,
      fun ⟨h⟩ => ⟨fun x => h (bijection x)⟩⟩
  · constructor
    · rintro ⟨⟨x⟩, hs⟩
      exact ⟨⟨bijection x⟩, ⟨fun a b => bijection.symm.injective (hs.elim _ _)⟩⟩
    · rintro ⟨⟨x⟩, hs⟩
      exact ⟨⟨bijection.symm x⟩, ⟨fun a b => bijection.injective (hs.elim _ _)⟩⟩

/-- Theorem 1, one isolation trial and verified decoding with independent finite seeds.
    Computational reductions, seed bounds and amplification are given in the paper. -/
theorem verified_isolation {IsolationCoin DecoderCoin : Type}
    [Fintype IsolationCoin] [Fintype DecoderCoin]
    [Nonempty IsolationCoin] [Nonempty DecoderCoin]
    (outcome : IsolationCoin → Set Tree) (decoder : IsolationCoin → DecoderCoin → Option Tree)
    (p c : ℚ) (cp : 0 ≤ c)
    (isolates : p ≤ probability (fun i => ∃ t, outcome i = {t}))
    (success : ∀ i t, outcome i = {t} → c ≤ probability (fun j => decoder i j = some t)) :
    p * c ≤ probability (fun pair : IsolationCoin × DecoderCoin =>
      ∃ t ∈ outcome pair.1, decoder pair.1 pair.2 = some t) := by
  classical
  let good (i : IsolationCoin) (j : DecoderCoin) :=
    ∃ t ∈ outcome i, decoder i j = some t
  let isolated := Finset.univ.filter (fun i => ∃ t, outcome i = {t})
  let accepted := Finset.univ.filter (fun ij : IsolationCoin × DecoderCoin => good ij.1 ij.2)
  let hits (i : IsolationCoin) := Finset.univ.filter (good i)
  let d : ℚ := Fintype.card DecoderCoin
  let m : ℚ := Fintype.card IsolationCoin
  have hd : 0 < d := by dsimp [d]; exact_mod_cast Fintype.card_pos
  have hm : 0 < m := by dsimp [m]; exact_mod_cast Fintype.card_pos
  have split : accepted.card = ∑ i : IsolationCoin, (hits i).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst)
      (t := (Finset.univ : Finset IsolationCoin)) (by simp)]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.card_bij (fun a _ => a.2) ?_ ?_ ?_
    · intro a ha
      have facts : good a.1 a.2 ∧ a.1 = i := by simpa [accepted] using ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, facts.2 ▸ facts.1⟩
    · intro a ha b hb rhs
      have ha' : good a.1 a.2 ∧ a.1 = i := by simpa [accepted] using ha
      have hb' : good b.1 b.2 ∧ b.1 = i := by simpa [accepted] using hb
      exact Prod.ext (ha'.2.trans hb'.2.symm) rhs
    · intro j hj
      have retained : good i j := (Finset.mem_filter.mp hj).2
      exact ⟨(i,j), by simp [accepted, retained], rfl⟩
  have trial (i : IsolationCoin) (hi : i ∈ isolated) : c*d ≤ ((hits i).card : ℚ) := by
    obtain ⟨t, ht⟩ := (Finset.mem_filter.mp hi).2
    have same : (fun j => decoder i j = some t) = good i := by
      funext j
      apply propext
      simp [good, ht]
    have h := success i t ht
    rw [same] at h
    change c ≤ ((hits i).card : ℚ) / d at h
    exact (le_div_iff₀ hd).mp h
  have allTrials : (isolated.card : ℚ) * (c*d) ≤ (accepted.card : ℚ) := by
    rw [split, Nat.cast_sum]
    calc
      (isolated.card : ℚ) * (c*d) = ∑ i ∈ isolated, c*d := by simp [nsmul_eq_mul]
      _ ≤ ∑ i ∈ isolated, ((hits i).card : ℚ) :=
        Finset.sum_le_sum fun i hi => trial i hi
      _ ≤ ∑ i : IsolationCoin, ((hits i).card : ℚ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
  change p ≤ (isolated.card : ℚ) / m at isolates
  change p*c ≤ (accepted.card : ℚ) / (Fintype.card (IsolationCoin × DecoderCoin) : ℚ)
  rw [Fintype.card_prod, Nat.cast_mul]
  change p*c ≤ (accepted.card : ℚ) / (m*d)
  apply (le_div_iff₀ (mul_pos hm hd)).mpr
  calc
    p*c*(m*d) ≤ ((isolated.card : ℚ)/m*c)*(m*d) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right isolates cp) (by positivity)
    _ = (isolated.card : ℚ) * (c*d) := by field_simp
    _ ≤ (accepted.card : ℚ) := allTrials

end DefinitiveQuartets
