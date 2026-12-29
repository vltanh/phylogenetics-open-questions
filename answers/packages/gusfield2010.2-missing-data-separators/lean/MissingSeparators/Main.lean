module

public import MissingSeparators.Defs
public import Mathlib.Tactic.Tauto
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Push

@[expose] public section

namespace MissingSeparators

variable {n : ℕ}

@[simp] theorem parent_ne (c : Column n) : parent c ≠ c := by
  cases c <;> simp [parent]

theorem exists_row (P : Row n → Prop) :
    (∃ r, P r) ↔ (∃ i, P (.start i)) ∨ (∃ i, P (.middle i)) ∨
      (∃ i, P (.finish i)) ∨ (∃ c, P (.witness c)) := by
  constructor
  · rintro ⟨r, hr⟩
    cases r with
    | start i => exact Or.inl ⟨i, hr⟩
    | middle i => exact Or.inr (Or.inl ⟨i, hr⟩)
    | finish i => exact Or.inr (Or.inr (Or.inl ⟨i, hr⟩))
    | witness c => exact Or.inr (Or.inr (Or.inr ⟨c, hr⟩))
  · rintro (⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨c, hc⟩)
    · exact ⟨.start i, hi⟩
    · exact ⟨.middle i, hi⟩
    · exact ⟨.finish i, hi⟩
    · exact ⟨.witness c, hc⟩

@[simp] theorem witness_false (c d : Column n) :
    matrix (Row.witness d) c = some false ↔ c = parent d := by
  by_cases h : c = d
  · subst c
    simp [matrix, Ne.symm (parent_ne d)]
  · simp [matrix, h]

@[simp] theorem witness_true (c d : Column n) :
    matrix (Row.witness d) c = some true ↔ c = d := by
  by_cases h : c = d
  · simp [matrix, h]
  · simp [matrix, h]

/-- `lem:matrix` Both states occur in each column. -/
theorem both_states_observed (c : Column n) (b : Bool) :
    ∃ r : Row n, matrix r c = some b := by
  cases b with
  | true => exact ⟨Row.witness c, by simp [matrix]⟩
  | false =>
      cases c with
      | source => exact ⟨.witness .target, by simp [matrix, parent]⟩
      | target => exact ⟨.witness .source, by simp [matrix, parent]⟩
      | left i => exact ⟨.start i, by simp [matrix]⟩
      | right i => exact ⟨.finish i, by simp [matrix]⟩

private theorem mem_observedColumns (r : Row n) (c : Column n) :
    c ∈ observedColumns r ↔ matrix r c ≠ none := by
  unfold observedColumns
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ c, h⟩

/-- `lem:matrix` Each row observes precisely two columns. -/
theorem row_support_two (r : Row n) : (observedColumns r).card = 2 := by
  classical
  cases r with
  | start i =>
      have h : observedColumns (Row.start i) = {Column.source, Column.left i} := by
        ext c
        simp only [mem_observedColumns, Finset.mem_insert, Finset.mem_singleton, matrix]
        split_ifs <;> simp_all
      rw [h]
      simp
  | middle i =>
      have h : observedColumns (Row.middle i) = {Column.left i, Column.right i} := by
        ext c
        simp only [mem_observedColumns, Finset.mem_insert, Finset.mem_singleton, matrix]
        split_ifs <;> simp_all
      rw [h]
      simp
  | finish i =>
      have h : observedColumns (Row.finish i) = {Column.right i, Column.target} := by
        ext c
        simp only [mem_observedColumns, Finset.mem_insert, Finset.mem_singleton, matrix]
        split_ifs <;> simp_all
      rw [h]
      simp
  | witness d =>
      have h : observedColumns (Row.witness d) = {d, parent d} := by
        ext c
        simp only [mem_observedColumns, Finset.mem_insert, Finset.mem_singleton, matrix]
        split_ifs <;> simp_all
      rw [h]
      simp [Ne.symm (parent_ne d)]

private theorem start_eq (i : Fin n) (c : Column n) (b : Bool) :
    matrix (Row.start i) c = some b ↔ b = false ∧ (c = Column.source ∨ c = Column.left i) := by
  by_cases h : c = Column.source ∨ c = Column.left i <;> cases b <;> simp [matrix, h]

private theorem middle_eq (i : Fin n) (c : Column n) (b : Bool) :
    matrix (Row.middle i) c = some b ↔ b = false ∧ (c = Column.left i ∨ c = Column.right i) := by
  by_cases h : c = Column.left i ∨ c = Column.right i <;> cases b <;> simp [matrix, h]

private theorem finish_eq (i : Fin n) (c : Column n) (b : Bool) :
    matrix (Row.finish i) c = some b ↔ b = false ∧ (c = Column.right i ∨ c = Column.target) := by
  by_cases h : c = Column.right i ∨ c = Column.target <;> cases b <;> simp [matrix, h]

/-- `lem:graph` The observed co-occurrences give parallel paths with pendant vertices. -/
theorem piAdj_iff (u v : Vertex n) : piAdj u v ↔ expandedAdj u v := by
  rcases u with ⟨u, b⟩
  rcases v with ⟨v, d⟩
  constructor
  · rintro ⟨hne, r, hu, hv⟩
    cases r with
    | start i =>
      rcases (start_eq i u b).mp hu with ⟨rfl, rfl | rfl⟩ <;>
        rcases (start_eq i v d).mp hv with ⟨rfl, rfl | rfl⟩ <;>
        simp_all [expandedAdj, skeleton]
    | middle i =>
      rcases (middle_eq i u b).mp hu with ⟨rfl, rfl | rfl⟩ <;>
        rcases (middle_eq i v d).mp hv with ⟨rfl, rfl | rfl⟩ <;>
        simp_all [expandedAdj, skeleton]
    | finish i =>
      rcases (finish_eq i u b).mp hu with ⟨rfl, rfl | rfl⟩ <;>
        rcases (finish_eq i v d).mp hv with ⟨rfl, rfl | rfl⟩ <;>
        simp_all [expandedAdj, skeleton]
    | witness c =>
      cases b <;> cases d <;>
        simp only [witness_false, witness_true, expandedAdj] at * <;>
        subst_vars <;> tauto
  · intro h
    cases b <;> cases d
    · cases u <;> cases v <;> simp only [expandedAdj, skeleton] at h
      · rename_i i
        exact ⟨by simp, Row.start i, by simp [matrix], by simp [matrix]⟩
      · rename_i i
        exact ⟨by simp, Row.finish i, by simp [matrix], by simp [matrix]⟩
      · rename_i i
        exact ⟨by simp, Row.start i, by simp [matrix], by simp [matrix]⟩
      · rename_i i j
        subst j
        exact ⟨by simp, Row.middle i, by simp [matrix], by simp [matrix]⟩
      · rename_i i
        exact ⟨by simp, Row.finish i, by simp [matrix], by simp [matrix]⟩
      · rename_i i j
        subst j
        exact ⟨by simp, Row.middle i, by simp [matrix], by simp [matrix]⟩
    · change u = parent v at h
      subst u
      exact ⟨parent_ne v, Row.witness v, (witness_false _ _).mpr rfl, (witness_true _ _).mpr rfl⟩
    · change v = parent u at h
      subst v
      exact ⟨Ne.symm (parent_ne u), Row.witness u, (witness_true _ _).mpr rfl, (witness_false _ _).mpr rfl⟩
    · exact False.elim h

theorem Avoid.start_not_mem {V : Type*} {R : V → V → Prop} {S : Set V}
    {u v : V} (h : Avoid R S u v) : u ∉ S := by
  cases h with
  | here hu => exact hu
  | step hu _ _ => exact hu

theorem Avoid.trans {V : Type*} {R : V → V → Prop} {S : Set V}
    {u v w : V} (h : Avoid R S u v) (k : Avoid R S v w) : Avoid R S u w := by
  revert k
  induction h with
  | here _ => intro k; exact k
  | step hu huv _ ih => intro k; exact .step hu huv (ih k)

theorem Avoid.invariant {V : Type*} {R : V → V → Prop} {S : Set V}
    {u v : V} (label : V → Bool)
    (hstep : ∀ x y, x ∉ S → y ∉ S → R x y → label x = label y)
    (h : Avoid R S u v) : label u = label v := by
  induction h with
  | here _ => rfl
  | @step x y z hx hxy hyz ih =>
      exact (hstep x y hx hyz.start_not_mem hxy).trans ih

/-- The only edges crossing the two fixed sides are the middle edges. -/
theorem side_preserved (S : Set (Vertex n))
    (hit : ∀ i : Fin n, (Column.left i, false) ∈ S ∨ (Column.right i, false) ∈ S)
    (u v : Vertex n) (hu : u ∉ S) (hv : v ∉ S) (huv : piAdj u v) :
    side u = side v := by
  have he := (piAdj_iff u v).mp huv
  rcases u with ⟨u, b⟩
  rcases v with ⟨v, d⟩
  cases b <;> cases d <;> cases u <;> cases v <;>
    simp_all [expandedAdj, skeleton, side, baseSide, parent]
  · rename_i i
    exact (hit i).elim hu hv
  · rename_i i
    exact (hit i).elim hv hu

theorem branch_walk (S : Set (Vertex n)) (i : Fin n)
    (hs : (Column.source, false) ∉ S) (ht : (Column.target, false) ∉ S)
    (ha : (Column.left i, false) ∉ S) (hb : (Column.right i, false) ∉ S) :
    Avoid piAdj S (Column.source, false) (Column.target, false) := by
  apply Avoid.step (v := (Column.left i, false)) hs
    ((piAdj_iff _ _).mpr (by simp [expandedAdj, skeleton]))
  apply Avoid.step (v := (Column.right i, false)) ha
    ((piAdj_iff _ _).mpr (by simp [expandedAdj, skeleton]))
  apply Avoid.step (v := (Column.target, false)) hb
    ((piAdj_iff _ _).mpr (by simp [expandedAdj, skeleton]))
  exact Avoid.here ht

/-- `lem:hit` Separation of the zero endpoints is equivalent to hitting every branch. -/
theorem separation_iff (S : Set (Vertex n))
    (hs : (Column.source, false) ∉ S) (ht : (Column.target, false) ∉ S) :
    ¬Avoid piAdj S (Column.source, false) (Column.target, false) ↔
      ∀ i : Fin n, (Column.left i, false) ∈ S ∨ (Column.right i, false) ∈ S := by
  constructor
  · intro h i
    by_contra hi
    push Not at hi
    exact h (branch_walk S i hs ht hi.1 hi.2)
  · intro hit h
    have he := h.invariant side (side_preserved S hit)
    simp [side, baseSide] at he

@[simp] theorem mem_cut_left (f : Fin n → Bool) (i : Fin n) :
    (Column.left i, false) ∈ cut f ↔ f i = false := by
  simp [cut, chosen]

@[simp] theorem mem_cut_right (f : Fin n → Bool) (i : Fin n) :
    (Column.right i, false) ∈ cut f ↔ f i = true := by
  simp [cut, chosen]

theorem cut_legal (f : Fin n → Bool) : Legal (cut f) := by
  rintro ⟨u, b⟩ hu ⟨v, d⟩ hv he
  simp only [cut, Set.mem_ofPred_eq] at hu hv
  exact Prod.ext he (hu.1.trans hv.1.symm)

theorem cut_minimal (f : Fin n → Bool) :
    MinimalSeparator piAdj (cut f) (Column.source, false) (Column.target, false) := by
  have hs : (Column.source, false) ∉ cut f := by simp [cut, chosen]
  have ht : (Column.target, false) ∉ cut f := by simp [cut, chosen]
  refine ⟨hs, ht, (separation_iff (cut f) hs ht).mpr ?_, ?_⟩
  · intro i
    cases h : f i <;> simp [h]
  · intro T hT
    have hsub : T ⊆ cut f := hT.1
    obtain ⟨v, hv, hnot⟩ := Set.exists_of_ssubset hT
    rcases v with ⟨v, b⟩
    have hb : b = false := hv.1
    subst b
    cases v with
    | source => exact False.elim (hs hv)
    | target => exact False.elim (ht hv)
    | left i =>
        have hf : f i = false := (mem_cut_left f i).mp hv
        apply branch_walk T i (fun h => hs (hsub h)) (fun h => ht (hsub h)) hnot
        intro h
        have := (mem_cut_right f i).mp (hsub h)
        simp [hf] at this
    | right i =>
        have hf : f i = true := (mem_cut_right f i).mp hv
        apply branch_walk T i (fun h => hs (hsub h)) (fun h => ht (hsub h)) _ hnot
        intro h
        have := (mem_cut_left f i).mp (hsub h)
        simp [hf] at this

/-- `thm:paths` The minimal separators are exactly the branch choices. -/
theorem minimal_iff_choice (S : Set (Vertex n)) :
    MinimalSeparator piAdj S (Column.source, false) (Column.target, false) ↔
      ∃ f : Fin n → Bool, S = cut f := by
  classical
  constructor
  · intro h
    let f : Fin n → Bool := fun i => if (Column.left i, false) ∈ S then false else true
    have hit := (separation_iff S h.1 h.2.1).mp h.2.2.1
    have hsub : cut f ⊆ S := by
      rintro ⟨v, b⟩ hv
      have hb : b = false := hv.1
      subst b
      cases v with
      | source => exfalso; simp [cut, chosen] at hv
      | target => exfalso; simp [cut, chosen] at hv
      | left i =>
          have hf := (mem_cut_left f i).mp hv
          simpa [f] using hf
      | right i =>
          have hf := (mem_cut_right f i).mp hv
          have ha : (Column.left i, false) ∉ S := by simpa [f] using hf
          exact (hit i).resolve_left ha
    have heq : cut f = S := by
      by_contra heq
      have hp : cut f ⊂ S := ⟨hsub, fun hback => heq (Set.Subset.antisymm hsub hback)⟩
      exact (cut_minimal f).2.2.1 (h.2.2.2 (cut f) hp)
    exact ⟨f, heq.symm⟩
  · rintro ⟨f, rfl⟩
    exact cut_minimal f

/-- `thm:paths` The separator determines the choices. -/
theorem cut_injective : Function.Injective (cut (n := n)) := by
  intro f g h
  funext i
  have he := congrArg (fun S : Set (Vertex n) => (Column.left i, false) ∈ S) h
  have hs : (f i = false) ↔ (g i = false) := by
    simpa only [mem_cut_left] using Iff.of_eq he
  cases hf : f i <;> cases hg : g i <;> simp_all

@[simp] theorem mem_cutFin (f : Fin n → Bool) (v : Vertex n) :
    v ∈ cutFin f ↔ v ∈ cut f := by
  classical
  simp [cutFin]

theorem cutFin_injective : Function.Injective (cutFin (n := n)) := by
  intro f g h
  apply cut_injective
  ext v
  have he := congrArg (fun s : Finset (Vertex n) => v ∈ s) h
  simpa using he

/-- `thm:paths` The branch selections give an exponential family. -/
theorem separator_family_card (n : ℕ) : (separatorFamily n).card = 2 ^ n := by
  classical
  rw [separatorFamily, Finset.card_image_of_injective _ cutFin_injective]
  simp

/-- `thm:paths` Every member is legal and minimal. -/
theorem family_sound (S : Finset (Vertex n)) (hS : S ∈ separatorFamily n) :
    Legal (S : Set (Vertex n)) ∧
      MinimalSeparator piAdj (S : Set (Vertex n))
        (Column.source, false) (Column.target, false) := by
  classical
  obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hS
  have he : (cutFin f : Set (Vertex n)) = cut f := by ext v; simp
  rw [he]
  exact ⟨cut_legal f, cut_minimal f⟩

theorem completion_true_iff (r : Row n) (c : Column n) :
    completion r c = true ↔ r = Row.witness c := by
  cases r with
  | start i =>
    by_cases h : c = Column.source ∨ c = Column.left i <;> simp [completion, matrix, h]
  | middle i =>
    by_cases h : c = Column.left i ∨ c = Column.right i <;> simp [completion, matrix, h]
  | finish i =>
    by_cases h : c = Column.right i ∨ c = Column.target <;> simp [completion, matrix, h]
  | witness d =>
    by_cases h : c = d
    · subst c
      simp [completion, matrix]
    · by_cases hp : c = parent d <;>
        simp [completion, matrix, h, hp, Ne.symm h, Ne.symm (parent_ne d)]

theorem completion_extends (r : Row n) (c : Column n) (b : Bool)
    (h : matrix r c = some b) : completion r c = b := by
  simp [completion, h]

/-- `lem:star` Filling missing entries by zero gives connected state fibres. -/
theorem convex_star_completion (n : ℕ) : ConvexStarCompletion n := by
  constructor
  · exact completion_extends
  · intro c b u v hu hv
    cases b with
    | false =>
        have hu0 : Avoid starAdj {w : StarVertex n | starValue w c ≠ false} u none := by
          cases u with
          | none => exact .here (by simp [starValue])
          | some r =>
              exact .step (by simpa using hu) (by trivial) (.here (by simp [starValue]))
        have h0v : Avoid starAdj {w : StarVertex n | starValue w c ≠ false} none v := by
          cases v with
          | none => exact .here (by simp [starValue])
          | some r =>
              exact .step (by simp [starValue]) (by trivial) (.here (by simpa using hv))
        exact hu0.trans h0v
    | true =>
        have fiber : ∀ w : StarVertex n, starValue w c = true → w = some (.witness c) := by
          intro w hw
          cases w with
          | none => simp [starValue] at hw
          | some r =>
              have hr := (completion_true_iff r c).mp hw
              exact congrArg some hr
        have he : u = v := (fiber u hu).trans (fiber v hv).symm
        subst v
        exact .here (by simpa using hu)

/-- `lem:matrix` Number of columns of the binary matrix. -/
theorem column_card (n : ℕ) : Fintype.card (Column n) = 2 * n + 2 := by
  let e : Column n ≃ (Bool ⊕ (Fin n × Bool)) :=
    { toFun := fun c => match c with
        | .source => .inl false | .target => .inl true
        | .left i => .inr (i, false) | .right i => .inr (i, true)
      invFun := fun c => match c with
        | .inl false => .source | .inl true => .target
        | .inr (i, false) => .left i | .inr (i, true) => .right i
      left_inv := by intro c; cases c <;> rfl
      right_inv := by rintro (b | ⟨i, b⟩) <;> cases b <;> rfl }
  rw [Fintype.card_congr e]
  simp
  omega

/-- `lem:matrix` Number of rows of the binary matrix. -/
theorem row_card (n : ℕ) : Fintype.card (Row n) = 5 * n + 2 := by
  let e : Row n ≃ (((Fin n ⊕ Fin n) ⊕ Fin n) ⊕ Column n) :=
    { toFun := fun r => match r with
        | .start i => .inl (.inl (.inl i))
        | .middle i => .inl (.inl (.inr i))
        | .finish i => .inl (.inr i)
        | .witness c => .inr c
      invFun := fun r => match r with
        | .inl (.inl (.inl i)) => .start i
        | .inl (.inl (.inr i)) => .middle i
        | .inl (.inr i) => .finish i
        | .inr c => .witness c
      left_inv := by intro r; cases r <;> rfl
      right_inv := by rintro (((i | i) | i) | c) <;> rfl }
  rw [Fintype.card_congr e]
  simp [column_card]
  omega

end MissingSeparators
