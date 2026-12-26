import QuartetOracle.Main

/-! Independent statement interface. Source-reviewed draft; compilation pending. -/

open QuartetOracle

namespace QuartetOracleChallenge

/-- Lemma 2.1. -/
theorem reach_glue_iff {V W : Type} (E : Graph V) (F : Graph W) (p : V) (q : W)
    (P : Sum V W → Prop) (x y : Sum V W) :
    Reach (Glue E F p q) P x y ↔ GlueForm E F p q P x y := by
  exact QuartetOracle.reach_glue_iff E F p q P x y

/-- Theorem 2.2(a). -/
theorem quartet_prune_bridge {V W : Type} (E : Graph V) (F : Graph W) (p : V) (q : W)
    (a b c d : V) :
    Quartet (Glue E F p q) (.inl a) (.inl b) (.inl c) (.inl d) ↔ Quartet E a b c d := by
  exact QuartetOracle.quartet_prune_bridge E F p q a b c d

/-- Theorem 2.2(b). -/
theorem quartet_move_bridge {V W : Type} (E : Graph V) (F : Graph W) (p : V) (q : W)
    (hF : Connected F) (a b c : V) (d : W) :
    Quartet (Glue E F p q) (.inl a) (.inl b) (.inl c) (.inr d) ↔ Quartet E a b c p := by
  exact QuartetOracle.quartet_move_bridge E F p q hF a b c d

/-- Theorem 2.2(c). -/
theorem quartet_bridge_split {V W : Type} (E : Graph V) (F : Graph W) (p : V) (q : W)
    (a b : V) (c d : W) :
    Quartet (Glue E F p q) (.inl a) (.inl b) (.inr c) (.inr d) ↔
      Reach E (fun _ => True) a b ∧ Reach F (fun _ => True) c d := by
  exact QuartetOracle.quartet_bridge_split E F p q a b c d

/-- Theorem 2.2(d). -/
theorem quartet_bridge_crossing {V W : Type} (E : Graph V) (F : Graph W) (p : V) (q : W)
    (a c : V) (b d : W) :
    ¬ Quartet (Glue E F p q) (.inl a) (.inr b) (.inl c) (.inr d) := by
  exact QuartetOracle.quartet_bridge_crossing E F p q a c b d

/-- Theorem 2.3. -/
theorem quartet_star_four {V A B C D : Type} (E : Graph V)
    (FA : Graph A) (FB : Graph B) (FC : Graph C) (FD : Graph D)
    (hE : Symmetric E) (hAs : Symmetric FA) (hBs : Symmetric FB)
    (hCs : Symmetric FC) (hDs : Symmetric FD)
    (hA : Connected FA) (hB : Connected FB) (hC : Connected FC) (hD : Connected FD)
    (pa pb pc pd : V) (qa a : A) (qb b : B) (qc c : C) (qd d : D) :
    Quartet (StarFour E FA FB FC FD pa pb pc pd qa qb qc qd)
      (.inl (.inl (.inl (.inr a)))) (.inl (.inl (.inr b))) (.inl (.inr c)) (.inr d) ↔
      Quartet E pa pb pc pd := by
  exact QuartetOracle.quartet_star_four E FA FB FC FD hE hAs hBs hCs hDs hA hB hC hD pa pb pc pd qa a qb b qc c qd d

/-- Theorem 3.1. -/
theorem quartet_suppress {V : Type} (E : Graph V) (p q a b c d : V) :
    Quartet (Subdivided E p q) (some a) (some b) (some c) (some d) ↔
      Quartet (Suppressed E p q) a b c d := by
  exact QuartetOracle.quartet_suppress E p q a b c d

/-- Theorem 4.1(a). -/
theorem reduction_correct {Q R : Query} (h : Reduction Q R) : Q.valid ↔ R.valid := by
  exact QuartetOracle.reduction_correct h

/-- Theorem 4.1(b). -/
theorem trace_correct {Q R : Query} (h : Trace Q R) : Q.valid ↔ R.valid := by
  exact QuartetOracle.trace_correct h

/-- Theorem 4.2. -/
theorem exhaustive_iff {V : Type} [Fintype V] [DecidableEq V] (E : Graph V) (a b c d : V) :
    Exhaustive E a b c d ↔ Quartet E a b c d := by
  exact QuartetOracle.exhaustive_iff E a b c d

/-- Theorem 4.3. -/
theorem certified_kernel {Q : Query} {V : Type} [Fintype V] [DecidableEq V]
    (E : Graph V) (a b c d : V) (h : Trace Q (query E a b c d)) :
    Q.valid ↔ Exhaustive E a b c d := by
  exact QuartetOracle.certified_kernel E a b c d h

/-- Lemma 5.1(a). -/
theorem blob_branch_count (C : BlobCounts) : C.degreeThree + 2 = 2 * C.rank := by
  exact QuartetOracle.blob_branch_count C

/-- Lemma 5.1(b). -/
theorem four_port_kernel_bound (C : BlobCounts) (k marks kernel : ℕ)
    (hk : C.rank ≤ k) (hm : marks ≤ 4) (hker : kernel ≤ C.degreeThree + marks) :
    kernel ≤ 2 * k + 2 := by
  exact QuartetOracle.four_port_kernel_bound C k marks kernel hk hm hker

/-- Lemma 5.1(c). -/
theorem cycle_four_port_bound (kernel : ℕ) (hker : kernel ≤ 4) : kernel ≤ 2 * 1 + 2 := by
  exact QuartetOracle.cycle_four_port_bound kernel hker

/-- Lemma 5.2. -/
theorem signature_count (s : ℕ) :
    Fintype.card ((Fin 4 → Fin s) × Equiv.Perm (Fin 4)) = 24 * s ^ 4 := by
  exact QuartetOracle.signature_count s

end QuartetOracleChallenge
