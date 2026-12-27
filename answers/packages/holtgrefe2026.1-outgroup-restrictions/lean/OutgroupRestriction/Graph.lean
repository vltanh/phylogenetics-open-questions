module

public import OutgroupRestriction.Main

set_option autoImplicit false

@[expose] public section

namespace OutgroupRestrictionProof
open OutgroupRestriction Finset Relation

/-- `thm:commute`. A spanning orientation away from a specified root is forced.
No depth function for the competing orientation is required. -/
theorem force_orientation {V : Type*} (root : V) (P Q : V → V → Prop)
    (reach : ∀ v, ReflTransGen P root v)
    (cover : ∀ x y, P x y ∨ P y x ↔ Q x y ∨ Q y x)
    (pa : ∀ x y, P x y → ¬ P y x) (qa : ∀ x y, Q x y → ¬ Q y x)
    (start : ∀ v, ¬ Q v root)
    (unique : ∀ x y z, Q x z → Q y z → x = y) :
    P = Q := by
  have forward (v : V) (h : ReflTransGen P root v) : ∀ w, P v w → Q v w := by
    induction h with
    | refl =>
      intro w p
      exact ((cover root w).mp (.inl p)).resolve_right (start w)
    | @tail u v path uv ih =>
      intro w p
      refine ((cover v w).mp (.inl p)).resolve_right (fun q => ?_)
      obtain rfl := unique u w v (ih v uv) q
      exact pa _ _ uv p
  funext x y
  exact propext ⟨forward x (reach x) y,fun q =>
    ((cover x y).mpr (.inl q)).resolve_right fun p => qa x y q (forward y (reach y) x p)⟩

/-- `thm:exists`. The degree sum on the source tree forces original leaves
when every internal vertex has undirected degree at least two. -/
theorem level_one_leaves {V : Type*} (internal : Finset V) (leaves : ℕ)
    (degree : V → ℕ) (nonempty : 1 ≤ internal.card + leaves)
    (tree : (∑ v ∈ internal, degree v) + leaves = 2 * (internal.card + leaves - 1))
    (bound : ∀ v ∈ internal, 2 ≤ degree v) :
    2 ≤ leaves := by
  have h : internal.card * 2 ≤ ∑ v ∈ internal, degree v := by
    simpa using sum_le_sum bound
  omega

/-- `thm:local`. A protecting set in an incident-branch sample suffices for
testing all deletions at the clipped arity. -/
theorem local_from_branches {L : Type*} [DecidableEq L] (X : Finset L) (o : L)
    (level : ℕ) (eligible : Finset L → Prop) (ho : o ∈ X)
    (hereditary : ∀ S T : Finset L, 3 ≤ S.card → o ∈ S → S ⊆ T → T ⊆ X →
      eligible T → eligible S)
    (branches : 3 ≤ X.card → ¬ eligible X →
      ∃ R ⊆ X, 3 ≤ R.card ∧ o ∈ R ∧ ∃ C ⊆ R, C.card ≤ level ∧
        ∀ S ⊆ R, 3 ≤ S.card → o ∈ S → C ⊆ S → ¬ eligible S) :
    eligible X ↔ ∀ S ⊆ X, o ∈ S → S.card = queryArity X.card level → eligible S := by
  by_cases h : 3 ≤ X.card
  · have qx : queryArity X.card level ≤ X.card := min_le_left _ _
    constructor
    · intro hx S sx os sc
      exact hereditary S X (by rw [sc]; unfold queryArity; omega) os sx (Subset.refl _) hx
    intro test
    by_contra hx
    obtain ⟨R,rx,lr,oor,C,cr,lc,bad⟩ := branches h hx
    have B := padded_witness_bound X C o level h lc (cr.trans rx) ho
    obtain ⟨W,cw,wr,ns⟩ := exists_subsuperset_card_eq (insert_subset oor cr)
      (le_max_right 3 (insert o C).card)
      (max_le lr (card_le_card (insert_subset oor cr)))
    have l : 3 ≤ W.card := by rw [ns]; exact le_max_left _ _
    have ow := cw (mem_insert_self o C)
    obtain ⟨S,ws,sx,sc⟩ := exists_subsuperset_card_eq (wr.trans rx) (ns.le.trans B) qx
    exact bad W wr l ow ((subset_insert _ _).trans cw)
      (hereditary W S l ow ws sx (test S sx (ws ow) sc))
  have eq : queryArity X.card level = X.card := by unfold queryArity; omega
  constructor
  · intro hx S sx _ sc
    rwa [eq_of_subset_of_card_le sx ((sc.trans eq).symm.le)]
  exact fun test => test X (Subset.refl _) ho eq.symm

/-- `lem:diamond`. A redundant block in a deletion that lost a reticulation
exhausts the remaining budget at level three. -/
theorem loss_budget (before tree hidden outside : ℕ)
    (level : before ≤ 3) (drop : hidden + outside < before)
    (balance : tree + 2 * hidden = 2 * tree + hidden)
    (source : 3 ≤ tree + hidden) :
    before = 3 ∧ hidden = 2 ∧ tree = 2 ∧ outside = 0 := by
  omega

/-- `lem:diamond`. Topological ordering makes the internal diamond unique.
The variables count the possible forward arcs in lexicographic order. -/
theorem diamond_unique (ab ac ad bc bd cd : ℕ)
    (simple : ab ≤ 1 ∧ ac ≤ 1 ∧ ad ≤ 1 ∧ bc ≤ 1 ∧ bd ≤ 1 ∧ cd ≤ 1)
    (a : ab + ac + ad = 2) (b : ab + bc + bd = 3)
    (c : ac + bc + cd = 3) (d : ad + bd + cd = 2) :
    ab = 1 ∧ ac = 1 ∧ ad = 0 ∧ bc = 1 ∧ bd = 1 ∧ cd = 1 := by
  omega

/-- `lem:ports`. Classification by the directed arcs outside the source tree. -/
theorem source_budget (vertices retics ports other : ℕ)
    (source : 2 ≤ vertices) (level : retics ≤ 3)
    (degree : 2 * (vertices - 1) + ports = 3 * vertices)
    (incoming : ports + other = 2 * retics) :
    (retics = 2 ∧ ports = 4 ∧ other = 0) ∨
    (retics = 3 ∧ ports = 6 ∧ other = 0) ∨
    (retics = 3 ∧ ports = 5 ∧ other = 1) ∨
    (retics = 3 ∧ ports = 4 ∧ other = 2) := by
  omega

end OutgroupRestrictionProof
