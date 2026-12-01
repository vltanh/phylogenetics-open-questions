import CommonLevelOne.Defs

namespace CommonLevelOne

namespace RState

@[simp] theorem mask_join (s t : RState) : mask (join s t) = mask s ∪ mask t := by
  revert s t
  decide

@[simp] theorem join_empty_left (s : RState) : join .empty s = s := by
  revert s
  decide

@[simp] theorem join_empty_right (s : RState) : join s .empty = s := by
  revert s
  decide

@[simp] theorem join_self (s : RState) : join s s = s := by
  revert s
  decide

@[simp] theorem mask_empty_iff (s : RState) : mask s = ∅ ↔ s = .empty := by
  revert s
  decide

/-- On zero, one, or two named taxa there is just one rooted restriction. -/
theorem proper_unique (s t : RState) (h : mask s = mask t)
    (small : mask s ≠ Finset.univ) : s = t := by
  have finite : ∀ s t : RState, mask s = mask t → mask s ≠ Finset.univ → s = t := by
    decide
  exact finite s t h small

end RState

namespace Tree

@[simp] theorem eval_bind (tag : β → RState) (t : Tree α) (f : α → Tree β) :
    eval tag (t.bind f) = eval (fun x => eval tag (f x)) t := by
  induction t with
  | leaf x => rfl
  | fork l r il ir => simp only [bind, eval, il, ir]

@[simp] theorem mask_eval (tag : α → RState) (t : Tree α) :
    RState.mask (eval tag t) = support (fun x => RState.mask (tag x)) t := by
  induction t with
  | leaf x => rfl
  | fork l r il ir => simp only [eval, support, RState.mask_join, il, ir]

theorem mem_support (tag : α → Finset (Fin 3)) (t : Tree α) (x : Fin 3) :
    x ∈ support tag t ↔ ∃ i, i ∈ t.leaves ∧ x ∈ tag i := by
  induction t with
  | leaf i => simp [support, leaves]
  | fork l r il ir =>
      simp only [support, Finset.mem_union, il, ir, leaves, List.mem_append]
      aesop

theorem support_complete {k : Nat} (tag : Fin k → Finset (Fin 3))
    (t : Tree (Fin k)) (complete : ∀ i, i ∈ t.leaves) :
    support tag t = Finset.univ.biUnion tag := by
  ext x
  simp only [mem_support, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, _, h⟩
    exact ⟨i, h⟩
  · rintro ⟨i, h⟩
    exact ⟨i, complete i, h⟩

/-- A frame with only one occupied port suppresses to that port, even when
that port's restriction itself varies with a deeper switching. -/
theorem eval_single [DecidableEq α] (tag : α → RState) (t : Tree α) (i : α)
    (empty : ∀ j, j ≠ i → tag j = .empty) :
    eval tag t = if i ∈ t.leaves then tag i else .empty := by
  induction t with
  | leaf j =>
      by_cases h : j = i
      · subst j
        simp [eval, leaves]
      · simp [eval, leaves, h, Ne.symm h, empty j h]
  | fork l r il ir =>
      by_cases hl : i ∈ l.leaves <;> by_cases hr : i ∈ r.leaves <;>
        simp [eval, leaves, il, ir, hl, hr]

end Tree

namespace Network

variable {α V : Type}

/-- The restriction interpreter is the ordinary fold of the actual displayed
binary tree, not an independent or assumed observation oracle. -/
theorem eval_realize (N : Network α V) (tag : α → RState) (σ : V → Bool) :
    Tree.eval tag (N.realize σ) = N.eval tag σ := by
  induction N with
  | leaf x => rfl
  | node k v f0 f1 child ih =>
      change Tree.eval tag ((if σ v then f1 else f0).bind
        (fun i => (child i).realize σ)) =
        (if σ v then f1.eval (fun i => (child i).eval tag σ)
          else f0.eval (fun i => (child i).eval tag σ))
      rw [Tree.eval_bind, funext ih]
      cases h : σ v <;> simp [h]

theorem mem_support [DecidableEq α] (N : Network α V) (tag : α → RState)
    (x : Fin 3) : x ∈ N.support tag ↔ ∃ a ∈ N.labels, x ∈ RState.mask (tag a) := by
  induction N with
  | leaf a => simp [support, labels]
  | node k v f0 f1 child ih =>
      change x ∈ Finset.univ.biUnion (fun i => (child i).support tag) ↔
        ∃ a ∈ Finset.univ.biUnion (fun i => (child i).labels), x ∈ RState.mask (tag a)
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, ih]
      aesop

/-- Disjoint leaf sets give disjoint restriction supports. -/
theorem support_disjoint [DecidableEq α] (M N : Network α V) (tag : α → RState)
    (h : Disjoint M.labels N.labels)
    (tag_disjoint : ∀ a b, a ≠ b → Disjoint (RState.mask (tag a)) (RState.mask (tag b))) :
    Disjoint (M.support tag) (N.support tag) := by
  apply Finset.disjoint_left.mpr
  intro x hm hn
  obtain ⟨a, ha, hxa⟩ := (mem_support M tag x).mp hm
  obtain ⟨b, hb, hxb⟩ := (mem_support N tag x).mp hn
  have hab : a ≠ b := by
    intro e
    subst b
    exact Finset.disjoint_left.mp h ha hb
  exact Finset.disjoint_left.mp (tag_disjoint a b hab) hxa hxb

/-- The query hypotheses are structural, and follow from the usual unique
leaf-label condition for every tagging of distinct query taxa. -/
theorem queryValid_of_valid [DecidableEq α] (N : Network α V) (tag : α → RState)
    (valid : N.Valid)
    (tag_disjoint : ∀ a b, a ≠ b → Disjoint (RState.mask (tag a)) (RState.mask (tag b))) :
    N.QueryValid tag := by
  induction N with
  | leaf _ => trivial
  | node k v f0 f1 child ih =>
      rcases valid with ⟨h0, h1, _, _, hc, hd⟩
      refine ⟨h0, h1, fun i => ih i (hc i), ?_⟩
      intro i j hij
      exact support_disjoint (child i) (child j) tag (hd i j hij) tag_disjoint

theorem mask_eval (N : Network α V) (tag : α → RState) (σ : V → Bool)
    (valid : N.QueryValid tag) : RState.mask (N.eval tag σ) = N.support tag := by
  induction N with
  | leaf x => rfl
  | node k v f0 f1 child ih =>
      rcases valid with ⟨h0, h1, hc, _⟩
      have hstates : (fun i => RState.mask ((child i).eval tag σ)) =
          (fun i => (child i).support tag) := funext (fun i => ih i (hc i))
      change RState.mask
        (if σ v then f1.eval (fun i => (child i).eval tag σ)
          else f0.eval (fun i => (child i).eval tag σ)) =
        Finset.univ.biUnion (fun i => (child i).support tag)
      cases hv : σ v <;>
        simp only [hv, Bool.false_eq_true, ite_false, ite_true,
          Tree.mask_eval, Tree.support_complete _ _ h0, Tree.support_complete _ _ h1,
          hstates]

/-- First-separating-block theorem: every three-taxon restriction is constant
or depends on the switch of a single block, including arbitrarily nested blocks. -/
theorem compile_correct (N : Network α V) (tag : α → RState) (σ : V → Bool)
    (valid : N.QueryValid tag) : (N.compile tag).eval σ = N.eval tag σ := by
  induction N with
  | leaf x => rfl
  | node k v f0 f1 child ih =>
      rcases valid with ⟨h0, h1, hc, hd⟩
      by_cases full : ∃ i, (child i).support tag = Finset.univ
      · let i : Fin k := Classical.choose full
        have hi : (child i).support tag = Finset.univ := Classical.choose_spec full
        have others (j : Fin k) (hji : j ≠ i) : (child j).eval tag σ = .empty := by
          have disj := hd i j (Ne.symm hji)
          have hj : (child j).support tag = ∅ := by
            apply Finset.eq_empty_iff_forall_notMem.mpr
            intro x hx
            apply Finset.disjoint_left.mp disj _ hx
            rw [hi]
            exact Finset.mem_univ x
          apply (RState.mask_empty_iff _).mp
          rw [mask_eval _ _ _ (hc j), hj]
        have e0 : f0.eval (fun j => (child j).eval tag σ) = (child i).eval tag σ := by
          rw [Tree.eval_single _ _ i others, if_pos (h0 i)]
        have e1 : f1.eval (fun j => (child j).eval tag σ) = (child i).eval tag σ := by
          rw [Tree.eval_single _ _ i others, if_pos (h1 i)]
        change (if h : ∃ j, (child j).support tag = Finset.univ then
            (child (Classical.choose h)).compile tag else
            Expr.switch v (f0.eval (fun j => (child j).eval tag (fun _ => false)))
              (f1.eval (fun j => (child j).eval tag (fun _ => false)))).eval σ = _
        rw [dif_pos full]
        change ((child i).compile tag).eval σ = _
        rw [ih i (hc i)]
        change (child i).eval tag σ =
          if σ v then f1.eval (fun j => (child j).eval tag σ)
          else f0.eval (fun j => (child j).eval tag σ)
        rw [e0, e1]
        split <;> rfl
      · have small (i : Fin k) : (child i).support tag ≠ Finset.univ :=
          fun h => full ⟨i, h⟩
        have same (i : Fin k) : (child i).eval tag σ =
            (child i).eval tag (fun _ => false) := by
          apply RState.proper_unique
          · rw [mask_eval _ _ _ (hc i), mask_eval _ _ _ (hc i)]
          · rw [mask_eval _ _ _ (hc i)]
            exact small i
        have samefun := funext same
        change (if h : ∃ j, (child j).support tag = Finset.univ then
            (child (Classical.choose h)).compile tag else
            Expr.switch v (f0.eval (fun j => (child j).eval tag (fun _ => false)))
              (f1.eval (fun j => (child j).eval tag (fun _ => false)))).eval σ = _
        rw [dif_neg full]
        change (if σ v then f1.eval (fun j => (child j).eval tag (fun _ => false))
            else f0.eval (fun j => (child j).eval tag (fun _ => false))) =
          if σ v then f1.eval (fun j => (child j).eval tag σ)
            else f0.eval (fun j => (child j).eval tag σ)
        rw [samefun]

end Network

namespace Expr

/-- Each state indicator is an affine Boolean expression. -/
theorem indicator_correct (e : Expr V) (s : RState) (σ : V → Bool) :
    (e.indicator s).eval σ = decide (e.eval σ = s) := by
  cases e with
  | const t =>
      by_cases ht : t = s <;> simp [indicator, Atom.eval, Atom.vertexValue, eval, ht]
  | switch v t u =>
      cases hv : σ v <;> by_cases ht : t = s <;> by_cases hu : u = s <;>
        simp [indicator, Atom.eval, Atom.vertexValue, eval, hv, ht, hu]

/-- The information carried by all triple coordinates is exactly that of the
switches which occur nontrivially in at least one coordinate. -/
theorem same_readout_iff (family : Q → Expr V) (σ τ : V → Bool) :
    (∀ q, (family q).eval σ = (family q).eval τ) ↔
      ∀ v, Active family v → σ v = τ v := by
  constructor
  · intro h v hv
    obtain ⟨q, s, t, he, hne⟩ := hv
    have hh := h q
    rw [he] at hh
    cases hs : σ v <;> cases ht : τ v <;>
      simp [eval, hs, ht, hne, Ne.symm hne] at hh ⊢
  · intro h q
    cases he : family q with
    | const s => rfl
    | switch v s t =>
        by_cases hst : s = t
        · simp [eval, hst]
        · have hv := h v ⟨q, s, t, he, hst⟩
          simp [eval, hv]

end Expr

namespace Equation

/-- Comparing affine Boolean expressions gives one signed graph edge. -/
theorem compare_correct (a b : Atom V) (σ : V → Bool) :
    (compare a b).Holds σ ↔ a.eval σ = b.eval σ := by
  have finite : ∀ w x y z : Bool,
      Bool.xor w x = Bool.xor y z ↔ Bool.xor w y = Bool.xor x z := by decide
  exact (finite (Atom.vertexValue σ a.vertex) a.offset
    (Atom.vertexValue σ b.vertex) b.offset).symm

end Equation

theorem checks_iff (e f : Expr V) (σ : V → Bool) :
    Checks σ e f ↔ e.eval σ = f.eval σ := by
  simp only [Checks, Equation.compare_correct, Expr.indicator_correct]
  constructor
  · intro h
    by_contra neq
    have hh := h (e.eval σ)
    have rev : f.eval σ ≠ e.eval σ := Ne.symm neq
    simp [rev] at hh
  · intro h s
    rw [h]

/-- Exact reduction for any number of networks and query coordinates. All
new combinatorial work is in `compile_correct`; no unary dependency is assumed. -/
theorem common_iff_parity (N₀ : Network α V) (N : I → Network α V)
    (tags : Q → α → RState) (σ : V → Bool)
    (valid₀ : ∀ q, N₀.QueryValid (tags q))
    (valid : ∀ i q, (N i).QueryValid (tags q)) :
    CommonReadout N₀ N tags σ ↔ ParitySystem N₀ N tags σ := by
  constructor
  · intro h i q
    apply (checks_iff _ _ σ).mpr
    rw [Network.compile_correct _ _ _ (valid₀ q),
      Network.compile_correct _ _ _ (valid i q)]
    simpa only [Network.eval_realize] using h i q
  · intro h i q
    have hh := (checks_iff _ _ σ).mp (h i q)
    rw [Network.compile_correct _ _ _ (valid₀ q),
      Network.compile_correct _ _ _ (valid i q)] at hh
    simpa only [Network.eval_realize] using hh

/-- Feasibility itself, rather than only a verifier implication. -/
theorem exists_common_iff_parity (N₀ : Network α V) (N : I → Network α V)
    (tags : Q → α → RState)
    (valid₀ : ∀ q, N₀.QueryValid (tags q))
    (valid : ∀ i q, (N i).QueryValid (tags q)) :
    (∃ σ, CommonReadout N₀ N tags σ) ↔ ∃ σ, ParitySystem N₀ N tags σ := by
  exact exists_congr (fun σ => common_iff_parity N₀ N tags σ valid₀ valid)

/-- Literal three-taxon queries satisfy the structural support condition. -/
theorem tripleTag_disjoint [DecidableEq α] (q : α × α × α) (a b : α) (hab : a ≠ b) :
    Disjoint (RState.mask (tripleTag q a)) (RState.mask (tripleTag q b)) := by
  unfold tripleTag
  split_ifs <;> simp_all [RState.mask]

/-- The reduction instantiated at actual labelled rooted-triple restrictions. -/
theorem common_triples_iff [DecidableEq α] (N₀ : Network α V) (N : I → Network α V)
    (valid₀ : N₀.Valid) (valid : ∀ i, (N i).Valid) :
    (∃ σ, CommonReadout N₀ N tripleTag σ) ↔ ∃ σ, ParitySystem N₀ N tripleTag σ := by
  apply exists_common_iff_parity
  · intro q
    exact Network.queryValid_of_valid N₀ (tripleTag q) valid₀ (tripleTag_disjoint q)
  · intro i q
    exact Network.queryValid_of_valid (N i) (tripleTag q) (valid i) (tripleTag_disjoint q)

/-- A satisfying switching transports parity along every signed constraint walk. -/
theorem signedWalk_sound (E : W → Equation V) (σ : V → Bool)
    (sat : ∀ e, (E e).Holds σ) {u v : Option V} {p : Bool}
    (walk : SignedWalk E u v p) :
    Bool.xor (Atom.vertexValue σ u) (Atom.vertexValue σ v) = p := by
  induction walk with
  | nil u => cases Atom.vertexValue σ u <;> rfl
  | @step u v w p q edge tail ih =>
      have he : Bool.xor (Atom.vertexValue σ u) (Atom.vertexValue σ v) = p := by
        obtain ⟨e, h | h⟩ := edge
        · rcases h with ⟨rfl, rfl, rfl⟩
          exact sat e
        · rcases h with ⟨rfl, rfl, rfl⟩
          simpa [Equation.Holds, Bool.xor_comm] using sat e
      have compose : ∀ a b c d e : Bool, Bool.xor a b = d → Bool.xor b c = e →
          Bool.xor a c = Bool.xor d e := by decide
      exact compose _ _ _ _ _ he ih

/-- The solver's odd closed walk is an independently checkable no-certificate. -/
theorem odd_closed_walk_obstruction (E : W → Equation V) (u : Option V)
    (walk : SignedWalk E u u true) : ¬ ∃ σ, ∀ e, (E e).Holds σ := by
  rintro ⟨σ, sat⟩
  have h := signedWalk_sound E σ sat walk
  cases hv : Atom.vertexValue σ u <;> simp [hv] at h

end CommonLevelOne
