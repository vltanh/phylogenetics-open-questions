import BoundaryCompression.Defs

namespace BoundaryCompression

theorem forall_pullback {A B : Type*} (π : A → B) (σ : B → A)
    (hsec : ∀ b, π (σ b) = b) (P : B → Prop) :
    (∀ a, P (π a)) ↔ ∀ b, P b := by
  constructor
  · intro h b
    simpa only [hsec b] using h (σ b)
  · intro h a
    exact h (π a)

theorem collapse_inflate {A B V : Type*} (π : A → B) (σ : B → A)
    (hsec : ∀ b, π (σ b) = b) (f : B → V) :
    collapse σ (inflate π f) = f := by
  funext b
  exact congrArg f (hsec b)

theorem collapseHistory_inflate {N A B : Type*} (π : A → B) (σ : B → A)
    (hsec : ∀ b, π (σ b) = b) (H : N → B → Bool) :
    collapseHistory σ (inflateHistory π H) = H := by
  funext v
  exact collapse_inflate π σ hsec (H v)

theorem gapRule_inflate_iff {A B : Type*} (π : A → B) (σ : B → A)
    (hsec : ∀ b, π (σ b) = b) (kind : Kind) (inside : B → Prop)
    (parent row : B → Bool) :
    GapRule kind (fun a => inside (π a)) (inflate π parent) (inflate π row) ↔
      GapRule kind inside parent row := by
  cases kind with
  | zero =>
    exact forall_pullback π σ hsec (fun b => inside b → row b = false)
  | copy =>
    exact forall_pullback π σ hsec (fun b => inside b → row b = parent b)
  | choice =>
    exact or_congr
      (forall_pullback π σ hsec (fun b => inside b → row b = false))
      (forall_pullback π σ hsec (fun b => inside b → row b = parent b))

theorem rowRule_inflate_iff {A B G : Type*} (π : A → B) (σ : B → A)
    (hsec : ∀ b, π (σ b) = b) (inside : G → B → Prop) (kind : G → Kind)
    (parent row : B → Bool) :
    RowRule (fun g a => inside g (π a)) kind (inflate π parent) (inflate π row) ↔
      RowRule inside kind parent row := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · exact (forall_pullback π σ hsec
        (fun b => (∀ g, ¬inside g b) → row b = true)).mp h.1
    · intro g
      exact (gapRule_inflate_iff π σ hsec (kind g) (inside g) parent row).mp (h.2 g)
  · intro h
    refine ⟨?_, ?_⟩
    · exact (forall_pullback π σ hsec
        (fun b => (∀ g, ¬inside g b) → row b = true)).mpr h.1
    · intro g
      exact (gapRule_inflate_iff π σ hsec (kind g) (inside g) parent row).mpr (h.2 g)

/-- The crucial whole-gap choice implies constancy of every child block. -/
theorem rowRule_fiberConstant {A B G : Type*} (π : A → B)
    (inside : G → B → Prop) (kind : G → Kind) (parent row : A → Bool)
    (hp : FiberConstant π parent)
    (h : RowRule (fun g a => inside g (π a)) kind parent row) :
    FiberConstant π row := by
  classical
  intro a a' heq
  by_cases covered : ∃ g, inside g (π a)
  · obtain ⟨g, hg⟩ := covered
    have hg' : inside g (π a') := by simpa only [← heq] using hg
    have hr := h.2 g
    cases hk : kind g with
    | zero =>
      simp only [GapRule, hk] at hr
      exact (hr a hg).trans (hr a' hg').symm
    | copy =>
      simp only [GapRule, hk] at hr
      exact (hr a hg).trans ((hp a a' heq).trans (hr a' hg').symm)
    | choice =>
      simp only [GapRule, hk] at hr
      rcases hr with hz | hc
      · exact (hz a hg).trans (hz a' hg').symm
      · exact (hc a hg).trans ((hp a a' heq).trans (hc a' hg').symm)
  · have hna : ∀ g, ¬inside g (π a) := by
      intro g hg
      exact covered ⟨g, hg⟩
    have hna' : ∀ g, ¬inside g (π a') := by simpa only [← heq] using hna
    exact (h.1 a hna).trans (h.1 a' hna').symm

theorem generated_inflate_iff {N A B G : Type*} (O : NodeOrder N)
    (π : A → B) (σ : B → A) (hsec : ∀ b, π (σ b) = b)
    (inside : N → G → B → Prop) (kind : N → G → Kind) (H : N → B → Bool) :
    Generated O (pullInside π inside) kind (inflateHistory π H) ↔
      Generated O inside kind H := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · exact (forall_pullback π σ hsec (fun b => H O.root b = true)).mp h.1
    · intro v hv
      exact (rowRule_inflate_iff π σ hsec (inside v) (kind v)
        (H (O.parent v)) (H v)).mp (h.2 v hv)
  · intro h
    refine ⟨?_, ?_⟩
    · exact (forall_pullback π σ hsec (fun b => H O.root b = true)).mpr h.1
    · intro v hv
      exact (rowRule_inflate_iff π σ hsec (inside v) (kind v)
        (H (O.parent v)) (H v)).mpr (h.2 v hv)

theorem generated_fiberConstant {N A B G : Type*} (O : NodeOrder N)
    (π : A → B) (inside : N → G → B → Prop) (kind : N → G → Kind)
    (H : N → A → Bool) (h : Generated O (pullInside π inside) kind H) :
    ∀ v, FiberConstant π (H v) := by
  have aux : ∀ k, ∀ v, O.rank v = k → FiberConstant π (H v) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro v hv
      by_cases hr : v = O.root
      · subst v
        intro a a' _
        exact (h.1 a).trans (h.1 a').symm
      · have hparent : O.rank (O.parent v) < k := by
          simpa only [hv] using O.parent_lt v hr
        exact rowRule_fiberConstant π (inside v) (kind v) (H (O.parent v)) (H v)
          (ih (O.rank (O.parent v)) hparent (O.parent v) rfl) (h.2 v hr)
  intro v
  exact aux (O.rank v) v rfl

theorem generated_unique_quotient {N A B G : Type*} (O : NodeOrder N)
    (π : A → B) (σ : B → A) (hsec : ∀ b, π (σ b) = b)
    (inside : N → G → B → Prop) (kind : N → G → Kind)
    (H : N → A → Bool) (h : Generated O (pullInside π inside) kind H) :
    ∃! K, Generated O inside kind K ∧ inflateHistory π K = H := by
  let K := collapseHistory σ H
  have hs := generated_fiberConstant O π inside kind H h
  have heq : inflateHistory π K = H := by
    funext v a
    exact hs v (σ (π a)) a (hsec (π a))
  have hk : Generated O inside kind K := by
    apply (generated_inflate_iff O π σ hsec inside kind K).mp
    rw [heq]
    exact h
  refine ⟨K, ⟨hk, heq⟩, ?_⟩
  intro L hL
  have hc := congrArg (collapseHistory σ) hL.2
  simpa only [collapseHistory_inflate π σ hsec L] using hc

/-- The published optimality characterization is an explicit premise for BOTH inputs. -/
theorem optimum_inflate_iff {N A B G : Type*} (O : NodeOrder N)
    (π : A → B) (σ : B → A) (hsec : ∀ b, π (σ b) = b)
    (inside : N → G → B → Prop) (kind : N → G → Kind)
    (rawOptimal : (N → A → Bool) → Prop) (blockOptimal : (N → B → Bool) → Prop)
    (rawSpec : ∀ H, rawOptimal H ↔ Generated O (pullInside π inside) kind H)
    (blockSpec : ∀ K, blockOptimal K ↔ Generated O inside kind K)
    (K : N → B → Bool) :
    rawOptimal (inflateHistory π K) ↔ blockOptimal K := by
  exact (rawSpec (inflateHistory π K)).trans
    ((generated_inflate_iff O π σ hsec inside kind K).trans (blockSpec K).symm)

theorem optimum_unique_quotient {N A B G : Type*} (O : NodeOrder N)
    (π : A → B) (σ : B → A) (hsec : ∀ b, π (σ b) = b)
    (inside : N → G → B → Prop) (kind : N → G → Kind)
    (rawOptimal : (N → A → Bool) → Prop) (blockOptimal : (N → B → Bool) → Prop)
    (rawSpec : ∀ H, rawOptimal H ↔ Generated O (pullInside π inside) kind H)
    (blockSpec : ∀ K, blockOptimal K ↔ Generated O inside kind K)
    (H : N → A → Bool) (hH : rawOptimal H) :
    ∃! K, blockOptimal K ∧ inflateHistory π K = H := by
  obtain ⟨K, hK, unique⟩ := generated_unique_quotient O π σ hsec inside kind H
    ((rawSpec H).mp hH)
  refine ⟨K, ⟨(blockSpec K).mpr hK.1, hK.2⟩, ?_⟩
  intro L hL
  exact unique L ⟨(blockSpec L).mp hL.1, hL.2⟩

/-- Transfer the published compressed graph path theorem to original-coordinate rows.
This is a statement about one node's support, not independent whole-tree sampling. -/
theorem marginal_graph_transfer {N A B G : Type*} (O : NodeOrder N)
    (π : A → B) (σ : B → A) (hsec : ∀ b, π (σ b) = b)
    (inside : N → G → B → Prop) (kind : N → G → Kind)
    (rawOptimal : (N → A → Bool) → Prop) (blockOptimal : (N → B → Bool) → Prop)
    (rawSpec : ∀ H, rawOptimal H ↔ Generated O (pullInside π inside) kind H)
    (blockSpec : ∀ K, blockOptimal K ↔ Generated O inside kind K)
    (v : N) (paths : (B → Bool) → Prop)
    (graphSpec : ∀ r, paths r ↔ ∃ K, blockOptimal K ∧ K v = r)
    (row : A → Bool) :
    (∃ H, rawOptimal H ∧ H v = row) ↔ ∃ r, paths r ∧ inflate π r = row := by
  constructor
  · rintro ⟨H, hH, hv⟩
    obtain ⟨K, hK, _⟩ := optimum_unique_quotient O π σ hsec inside kind
      rawOptimal blockOptimal rawSpec blockSpec H hH
    refine ⟨K v, (graphSpec (K v)).mpr ⟨K, hK.1, rfl⟩, ?_⟩
    exact (congrFun hK.2 v).trans hv
  · rintro ⟨r, hr, heq⟩
    obtain ⟨K, hK, hv⟩ := (graphSpec r).mp hr
    refine ⟨inflateHistory π K, ?_, ?_⟩
    · exact (optimum_inflate_iff O π σ hsec inside kind rawOptimal blockOptimal
        rawSpec blockSpec K).mpr hK
    · change inflate π (K v) = row
      rw [hv]
      exact heq

end BoundaryCompression
