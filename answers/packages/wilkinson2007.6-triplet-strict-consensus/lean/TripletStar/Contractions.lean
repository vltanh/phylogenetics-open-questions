module

public import TripletStar.Replication

@[expose] public section
namespace TripletStar
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem has_testBit (A : Mask) (a : Taxon) :
    has A a = A.val.testBit a.val := by
  unfold has Nat.testBit
  rw [Nat.and_comm 1, Nat.and_one_is_mod]
  have hlt : (A.val >>> a.val) % 2 < 2 := Nat.mod_lt _ (by decide)
  have h : (A.val >>> a.val) % 2 = 0 ∨ (A.val >>> a.val) % 2 = 1 := by omega
  rcases h with h | h <;> simp [h]

private theorem has_union (A B : Mask) (a : Taxon) :
    has (union A B) a = (has A a || has B a) := by
  simp only [has_testBit, union]
  rw [Nat.mod_eq_of_lt (Nat.or_lt_two_pow (n := 6) A.isLt B.isLt), Nat.testBit_or]

private theorem separates_parent_left (A B : Mask) (q : Triple) (h : Separates A q) :
    Separates (union A B) q ∨ Cross q A B := by
  rcases h with ⟨hi, hj, hk⟩
  cases hb : has B q.2.2 with
  | false => exact Or.inl (by simp [Separates, has_union, hi, hj, hk, hb])
  | true => exact Or.inr (Or.inl ⟨hi, hj, hb⟩)

private theorem separates_parent_right (A B : Mask) (q : Triple) (h : Separates B q) :
    Separates (union A B) q ∨ Cross q A B := by
  rcases h with ⟨hi, hj, hk⟩
  cases ha : has A q.2.2 with
  | false => exact Or.inl (by simp [Separates, has_union, hi, hj, hk, ha])
  | true => exact Or.inr (Or.inr ⟨hi, hj, ha⟩)

private theorem full_not_separates (q : Triple) : ¬ Separates 63 q := by
  intro h
  have hall : ∀ a : Taxon, has 63 a = true := by decide +kernel
  have hfalse := h.2.2
  rw [hall] at hfalse
  cases hfalse

/-- A separating cluster either already creates a display event below the root,
    or still separates the pair from the outgroup at the current subtree root. -/
private theorem separating_clade_event (t : Tree) (A : Mask) (q : Triple)
    (hc : HasClade t A) (hs : Separates A q) :
    Displays t q ∨ Separates (leaves t) q := by
  induction t with
  | empty =>
    apply Or.inr
    change A = 0 at hc
    simpa only [leaves, hc] using hs
  | leaf a =>
    apply Or.inr
    change A = singleton a at hc
    simpa only [leaves, hc] using hs
  | fork l r il ir =>
    rcases hc with hc | hc | hc
    · exact Or.inr (hc ▸ hs)
    · rcases il hc with h | h
      · apply Or.inl
        change 0 < hits l q at h
        change 0 < hits l q + hits r q + (if Cross q (leaves l) (leaves r) then 1 else 0)
        omega
      · rcases separates_parent_left (leaves l) (leaves r) q h with h | h
        · exact Or.inr h
        · apply Or.inl
          change 0 < hits l q + hits r q + (if Cross q (leaves l) (leaves r) then 1 else 0)
          simp only [if_pos h]
          omega
    · rcases ir hc with h | h
      · apply Or.inl
        change 0 < hits r q at h
        change 0 < hits l q + hits r q + (if Cross q (leaves l) (leaves r) then 1 else 0)
        omega
      · rcases separates_parent_right (leaves l) (leaves r) q h with h | h
        · exact Or.inr h
        · apply Or.inl
          change 0 < hits l q + hits r q + (if Cross q (leaves l) (leaves r) then 1 else 0)
          simp only [if_pos h]
          omega

/-- Retaining fewer clusters can never create a triple not present in the refinement. -/
theorem retained_implies_display (t : Tree) (kept : Mask → Bool)
    (hfull : leaves t = 63) (q : Triple) (h : RetainedDisplays t kept q) : Displays t q := by
  rcases h with ⟨A, hc, _, hs⟩
  rcases separating_clade_event t A q hc hs with h | h
  · exact h
  · rw [hfull] at h
    exact False.elim (full_not_separates q h)

private theorem sum_le {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h x (by simp)) (ih (by intro y hy; exact h y (by simp [hy])))

private theorem sum_eq {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x = g x) : (xs.map f).sum = (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [h x (by simp), ih (by intro y hy; exact h y (by simp [hy]))]

theorem retainedScore_le_base (t : Tree) (kept : Mask → Bool) (hfull : leaves t = 63) :
    retainedScore t kept ≤ fitScore t := by
  rw [fitScore_eq_score]
  unfold retainedScore score
  apply sum_le
  intro qw _
  apply Nat.mul_le_mul_left
  by_cases h : RetainedDisplays t kept qw.1
  · have hb := retained_implies_display t kept hfull qw.1 h
    simp [h, hb]
  · simp only [if_neg h]
    exact Nat.zero_le _

theorem retained_upper (t : Tree) (kept : Mask → Bool) (ht : Valid t)
    (hfull : leaves t = 63) : retainedScore t kept ≤ 40 := by
  exact Nat.le_trans (retainedScore_le_base t kept hfull) (fitScore_le_40 t ht hfull)

private theorem separates_nontrivial (A : Mask) (q : Triple)
    (hq : q ∈ validTriples) (h : Separates A q) : Nontrivial A := by
  have all : ∀ A : Mask, ∀ q : Triple, q ∈ validTriples → Separates A q → Nontrivial A := by
    decide +kernel
  exact all A q hq h

private theorem supported_valid (qw : Triple × Nat) (h : qw ∈ weights) : qw.1 ∈ validTriples := by
  have all : ∀ qw ∈ weights, qw.1 ∈ validTriples := by decide +kernel
  exact all qw h

private theorem retained_congr (t u : Tree) (kept : Mask → Bool) (h : SameTopology t u)
    (q : Triple) (hq : q ∈ validTriples) :
    RetainedDisplays t kept q ↔ RetainedDisplays u kept q := by
  constructor
  · rintro ⟨A, hc, hk, hs⟩
    exact ⟨A, (h A (separates_nontrivial A q hq hs)).mp hc, hk, hs⟩
  · rintro ⟨A, hc, hk, hs⟩
    exact ⟨A, (h A (separates_nontrivial A q hq hs)).mpr hc, hk, hs⟩

theorem retainedScore_congr (t u : Tree) (kept : Mask → Bool) (h : SameTopology t u) :
    retainedScore t kept = retainedScore u kept := by
  unfold retainedScore
  apply sum_eq
  intro qw hqw
  simp only [retained_congr t u kept h qw.1 (supported_valid qw hqw)]

private theorem retained_witness_iff (kept : Mask → Bool) (q : Triple) (hq : q ∈ validTriples) :
    RetainedDisplays witness kept q ↔
      (kept 33 = true ∧ Separates 33 q) ∨ (kept 49 = true ∧ Separates 49 q) ∨
      (kept 57 = true ∧ Separates 57 q) ∨ (kept 61 = true ∧ Separates 61 q) := by
  constructor
  · rintro ⟨A, hc, hk, hs⟩
    have hm := (witness_clades A (separates_nontrivial A q hq hs)).mp hc
    simp only [forcedClades, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm | hm | hm
    · subst A; exact Or.inl ⟨hk, hs⟩
    · subst A; exact Or.inr (Or.inl ⟨hk, hs⟩)
    · subst A; exact Or.inr (Or.inr (Or.inl ⟨hk, hs⟩))
    · subst A; exact Or.inr (Or.inr (Or.inr ⟨hk, hs⟩))
  · intro h
    rcases h with h | h | h | h
    · exact ⟨33, by decide, h.1, h.2⟩
    · exact ⟨49, by decide, h.1, h.2⟩
    · exact ⟨57, by decide, h.1, h.2⟩
    · exact ⟨61, by decide, h.1, h.2⟩

private theorem encoded_contraction (a b c d : Bool) (q : Triple) :
    contractionDisplays (encodeRetention a b c d) q ↔
      (a = true ∧ Separates 33 q) ∨ (b = true ∧ Separates 49 q) ∨
      (c = true ∧ Separates 57 q) ∨ (d = true ∧ Separates 61 q) := by
  have all : ∀ a b c d : Bool, ∀ i j k : Taxon,
      contractionDisplays (encodeRetention a b c d) (i, j, k) ↔
        (a = true ∧ Separates 33 (i, j, k)) ∨ (b = true ∧ Separates 49 (i, j, k)) ∨
        (c = true ∧ Separates 57 (i, j, k)) ∨ (d = true ∧ Separates 61 (i, j, k)) := by
    decide +kernel
  exact all a b c d q.1 q.2.1 q.2.2

private theorem encode_full (a b c d : Bool) (h : encodeRetention a b c d = 15) :
    a = true ∧ b = true ∧ c = true ∧ d = true := by
  have all : ∀ a b c d : Bool, encodeRetention a b c d = 15 →
      a = true ∧ b = true ∧ c = true ∧ d = true := by decide +kernel
  exact all a b c d h

theorem retained_witness_score (kept : Mask → Bool) :
    retainedScore witness kept = contractionScore (retentionCode kept) := by
  unfold retainedScore contractionScore
  apply sum_eq
  intro qw hqw
  have he : RetainedDisplays witness kept qw.1 ↔
      contractionDisplays (retentionCode kept) qw.1 := by
    rw [retained_witness_iff kept qw.1 (supported_valid qw hqw)]
    exact (encoded_contraction (kept 33) (kept 49) (kept 57) (kept 61) qw.1).symm
  simp only [he]

theorem retained_witness_attainment : retainedScore witness (fun _ => true) = 40 := by
  rw [retained_witness_score] <;> exact proper_contractions_lose.1

/-- All optimal contractions of arbitrary valid binary refinements retain every forced edge. -/
theorem retained_optimizer_forced (t : Tree) (kept : Mask → Bool) (ht : Valid t)
    (hfull : leaves t = 63) (hs : retainedScore t kept = 40) :
    ∀ F ∈ forcedClades, HasClade t F ∧ kept F = true := by
  have hb := retainedScore_le_base t kept hfull
  have hu := fitScore_le_40 t ht hfull
  have hbase : fitScore t = 40 := by omega
  have htop := optimizer_unique_topology t ht hfull hbase
  have hcontract : contractionScore (retentionCode kept) = 40 := by
    rw [← retained_witness_score, ← retainedScore_congr t witness kept htop]
    exact hs
  have hcode : retentionCode kept = 15 := by
    by_cases h : retentionCode kept = 15
    · exact h
    · have hlose := proper_contractions_lose.2 (retentionCode kept) h
      omega
  have hflags := encode_full (kept 33) (kept 49) (kept 57) (kept 61) hcode
  intro F hF
  refine ⟨optimizer_forced_clades t ht hfull hbase F hF, ?_⟩
  simp only [forcedClades, List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with hF | hF | hF | hF
  · subst F; exact hflags.1
  · subst F; exact hflags.2.1
  · subst F; exact hflags.2.2.1
  · subst F; exact hflags.2.2.2

/-- Starred failure includes multifurcations in the standard contraction presentation. -/
theorem retained_strict_consensus_counterexample :
    (∀ t ∈ profile, Valid t ∧ leaves t = 63) ∧
    (∀ t ∈ profile, ¬ Displays t (0, 2, 1)) ∧ RetainedStarDisplays (0, 2, 1) := by
  refine ⟨inputs_valid, unsupported_triplet, 61, ?_, by decide⟩
  intro t kept ht hf hs
  exact retained_optimizer_forced t kept ht hf hs 61 (by decide)

theorem retained_inputs_faithful :
    ∀ t ∈ profile, ∀ q : Triple, q ∈ validTriples →
      (RetainedDisplays t (fun _ => true) q ↔ Displays t q) := by decide +kernel

private theorem drop_zero_retained (xs : List (Triple × Nat)) (f : Triple → Nat) :
    (xs.map fun qw => qw.2 * f qw.1).sum =
    ((xs.filter (fun qw => decide (qw.2 ≠ 0))).map fun qw => qw.2 * f qw.1).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases h : x.2 = 0 <;> simp [h, ih]

theorem retained_profile_identity (t : Tree) (kept : Mask → Bool) :
    retainedProfileScore profile t kept = retainedScore t kept := by
  unfold retainedScore
  rw [← weights_correct,
    ← drop_zero_retained _ (fun q => if RetainedDisplays t kept q then 1 else 0)]
  simp only [retainedProfileScore, support, List.map_map] <;> rfl

private theorem support_repeated (k : Nat) (q : Triple) :
    supportFor (repeatedProfile k) q = k * support q := by
  induction k with
  | zero => simp [repeatedProfile, supportFor]
  | succ k ih =>
    rw [repeatedProfile_succ, support_append, ih, Nat.add_mul, Nat.one_mul]
    change support q + k * support q = k * support q + support q
    omega

private theorem map_sum_mul {α : Type} (xs : List α) (f : α → Nat) (k : Nat) :
    (xs.map fun x => k * f x).sum = k * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

theorem retained_repeated_score (k : Nat) (t : Tree) (kept : Mask → Bool) :
    retainedProfileScore (repeatedProfile k) t kept = k * retainedScore t kept := by
  unfold retainedProfileScore
  simp only [support_repeated, Nat.mul_assoc, map_sum_mul]
  change k * retainedProfileScore profile t kept = k * retainedScore t kept
  rw [retained_profile_identity]

theorem retained_repeated_maximum (k : Nat) :
    retainedProfileScore (repeatedProfile k) witness (fun _ => true) = k * 40 ∧
    ∀ t kept, Valid t → leaves t = 63 →
      retainedProfileScore (repeatedProfile k) t kept ≤ k * 40 := by
  constructor
  · rw [retained_repeated_score, retained_witness_attainment]
  · intro t kept ht hf
    rw [retained_repeated_score]
    exact Nat.mul_le_mul_left k (retained_upper t kept ht hf)

theorem retained_repeated_forced (k : Nat) (hk : 0 < k)
    (t : Tree) (kept : Mask → Bool) (ht : Valid t) (hf : leaves t = 63)
    (hs : retainedProfileScore (repeatedProfile k) t kept = k * 40) :
    ∀ F ∈ forcedClades, HasClade t F ∧ kept F = true := by
  rw [retained_repeated_score] at hs
  have hu := retained_upper t kept ht hf
  have he : retainedScore t kept = 40 := by
    by_cases h : retainedScore t kept = 40
    · exact h
    · have hsmall : retainedScore t kept ≤ 39 := by omega
      have hscale := Nat.mul_le_mul_left k hsmall
      omega
  exact retained_optimizer_forced t kept ht hf he

theorem retained_perturbation_robustness (k B : Nat) (hgap : B < k)
    (bonus : Tree → (Mask → Bool) → Nat)
    (hbonus : ∀ t kept, Valid t → leaves t = 63 → bonus t kept ≤ B)
    (t : Tree) (kept : Mask → Bool) (ht : Valid t) (hf : leaves t = 63)
    (hopt : retainedProfileScore (repeatedProfile k) witness (fun _ => true) +
        bonus witness (fun _ => true) ≤
      retainedProfileScore (repeatedProfile k) t kept + bonus t kept) :
    ∀ F ∈ forcedClades, HasClade t F ∧ kept F = true := by
  have hu := retained_upper t kept ht hf
  have he : retainedScore t kept = 40 := by
    by_cases h : retainedScore t kept = 40
    · exact h
    · have hsmall : retainedScore t kept ≤ 39 := by omega
      have hs := Nat.mul_le_mul_left k hsmall
      have hb := hbonus t kept ht hf
      rw [retained_repeated_score, retained_repeated_score, retained_witness_attainment] at hopt
      omega
  exact retained_optimizer_forced t kept ht hf he

end TripletStar
