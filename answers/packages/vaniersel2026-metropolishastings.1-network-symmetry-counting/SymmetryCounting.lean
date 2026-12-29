module

public import Mathlib.Tactic
public import Decomposition
public import Mathlib.Data.List.Permutation
public import Mathlib.GroupTheory.GroupAction.Quotient

@[expose] public section

namespace SymmetryCounting

open Finset

variable {V : Type*} [DecidableEq V]

/-- The list order used to present the incoming arcs is immaterial. -/
structure Network (V : Type*) where
  parents : V → List V
  color : V → ℕ
  pin : V → Prop

variable (N : Network V)

/-- An ordinary colored, pin-fixing digraph automorphism, for distinct parents. -/
def aut : Subgroup (Equiv.Perm V) where
  carrier := {f | (∀ v, (N.parents v).map f |>.Perm (N.parents (f v))) ∧
    (∀ v, N.color (f v) = N.color v) ∧ (∀ v, N.pin v → f v = v)}
  one_mem' := by simp
  mul_mem' := by
    rintro f g ⟨hf, cf, pf⟩ ⟨hg, cg, pg⟩
    refine ⟨fun v => ?_, fun v => (cf _).trans (cg _), fun v hv => ?_⟩
    · simpa [List.map_map, Function.comp_def] using ((hg v).map f).trans (hf (g v))
    · change f (g v) = v
      rw [pg _ hv, pf _ hv]
  inv_mem' := by
    rintro f ⟨hf, cf, pf⟩
    refine ⟨fun v => ?_, fun v => ?_, fun v hv => ?_⟩
    · simpa [List.map_map, Function.comp_def] using ((hf (f.symm v)).map f.symm).symm
    · simpa using (cf (f.symm v)).symm
    · simpa using congrArg f.symm (pf v hv).symm

omit [DecidableEq V] in
/-- A simple parent-list presentation represents the usual adjacency-relation
    automorphism group exactly. -/
def graphAutEquiv (simple : ∀ v, (N.parents v).Nodup) :
    aut N ≃ DirectedAut (fun u v => u ∈ N.parents v) N.color N.pin where
  toFun g := ⟨g.val, fun u v => by
    change g.val u ∈ N.parents (g.val v) ↔ u ∈ N.parents v
    rw [← (g.property.1 v).mem_iff]
    simp, g.property.2⟩
  invFun f := ⟨f.val, fun v =>
    (List.perm_ext_iff_of_nodup ((simple v).map f.val.injective) (simple _)).mpr (fun x => by
      obtain ⟨u, rfl⟩ := f.val.surjective x
      simpa using (f.property.1 u v).symm), f.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Color-sorted orders of the incoming arcs at a single vertex. -/
def choices (v : V) : Finset (List V) :=
  (N.parents v).permutations.toFinset.filter (fun l => (l.map N.color).Pairwise (· ≤ ·))

theorem mem_choices {v : V} {l : List V} :
    l ∈ choices N v ↔ l.Perm (N.parents v) ∧ (l.map N.color).Pairwise (· ≤ ·) := by
  simp [choices, List.mem_permutations]

abbrev Orders := (v : V) → ↥(choices N v)

/-- Carry local orders along an ordinary graph automorphism. -/
def transport (g : aut N) (o : Orders N) : Orders N := fun v =>
  ⟨(o (g.val.symm v)).val.map g.val, by
    obtain ⟨hp, hc⟩ := (mem_choices N).mp (o (g.val.symm v)).property
    apply (mem_choices N).mpr
    refine ⟨?_, ?_⟩
    · simpa using (hp.map g.val).trans (g.property.1 (g.val.symm v))
    · simpa [List.map_map, Function.comp_def, g.property.2.1] using hc⟩

instance : MulAction (aut N) (Orders N) where
  smul := transport N
  one_smul o := by
    funext v
    apply Subtype.ext
    change (o v).val.map id = (o v).val
    simp
  mul_smul g h o := by
    funext v
    apply Subtype.ext
    change (o (h.val.symm (g.val.symm v))).val.map (g.val ∘ h.val) =
      ((o (h.val.symm (g.val.symm v))).val.map h.val).map g.val
    rw [List.map_map]

/-- Follow incoming arcs backwards from a pin. -/
inductive Covered (N : Network V) : V → Prop
  | anchor {v} : N.pin v → Covered N v
  | parent {v p} : Covered N v → p ∈ N.parents v → Covered N p

omit [DecidableEq V] in
/-- A decreasing height to the sinks proves coverage in any finite acyclic instance. -/
theorem covered_of_height (height : V → ℕ)
    (down : ∀ v, N.pin v ∨ ∃ w, v ∈ N.parents w ∧ height w < height v) :
    ∀ v, Covered N v := by
  intro v
  induction h : height v using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    obtain hp | ⟨w, hw, hlt⟩ := down v
    · exact .anchor hp
    · exact .parent (ih (height w) (hlt.trans_eq h) w rfl) hw

omit [DecidableEq V] in
/-- The bridge quotient is rooted, so each component has at most one parent.
    Fixing anchors fixes every ancestor of an anchor, even on unary chains. -/
theorem fixed_on_tree (single : ∀ v, (N.parents v).length ≤ 1)
    (g : aut N) {v : V} (hv : Covered N v) : g.val v = v := by
  induction hv with
  | anchor hp => exact g.property.2.2 _ hp
  | @parent w v _ hmem ih =>
    have hc := single w
    have hlist : N.parents w = [v] := by
      cases he : N.parents w with
      | nil => simp [he] at hmem
      | cons a tail =>
        rw [he] at hc hmem
        have hnil : tail = [] := List.length_eq_zero_iff.mp (by simpa using hc)
        subst tail
        simp [List.mem_singleton.mp hmem]
    have ha := g.property.1 w
    rw [ih, hlist] at ha
    simpa using ha

/-- Any two witnesses for the same ordered image agree at each covered vertex. -/
theorem agree_on_covered (g h : aut N) (o : Orders N)
    (same : g • o = h • o) {v : V} (hv : Covered N v) : g.val v = h.val v := by
  induction hv with
  | anchor hp => exact (g.property.2.2 _ hp).trans (h.property.2.2 _ hp).symm
  | @parent v p _ hp ih =>
    have hg : ((g • o) (g.val v)).val = (o v).val.map g.val := by
      change ((o (g.val.symm (g.val v))).val.map g.val) = _
      rw [Equiv.symm_apply_apply]
    have hh : ((h • o) (h.val v)).val = (o v).val.map h.val := by
      change ((o (h.val.symm (h.val v))).val.map h.val) = _
      rw [Equiv.symm_apply_apply]
    have eq : (o v).val.map g.val = (o v).val.map h.val := by rw [← hg, ← hh, same, ih]
    exact List.map_inj_left.mp eq p (((mem_choices N).mp (o v).property).1.mem_iff.mpr hp)

theorem ordered_free (covered : ∀ v, Covered N v) (o : Orders N) :
    Function.Injective (fun g : aut N => g • o) := by
  intro g h eq
  apply Subtype.ext
  ext v
  exact agree_on_covered N g h o eq (covered v)

/-- The matching assignments for one reference are in bijection with the group. -/
noncomputable def matchingOrders (covered : ∀ v, Covered N v) (o : Orders N) :
    aut N ≃ MulAction.orbit (aut N) o :=
  Equiv.ofBijective (fun g => ⟨g • o, g, rfl⟩)
    ⟨fun _ _ h => ordered_free N covered o (congrArg Subtype.val h),
     fun ⟨_, g, hg⟩ => ⟨g, Subtype.ext hg⟩⟩

theorem count_matching (covered : ∀ v, Covered N v) (o : Orders N) :
    Nat.card (MulAction.orbit (aut N) o) = Nat.card (aut N) :=
  Nat.card_congr (matchingOrders N covered o).symm

/-- An address follows a sequence of parent indices backwards from a pinned vertex. -/
def walk (o : Orders N) (start : V) : List ℕ → Option V
  | [] => some start
  | i :: rest => ((o start).val[i]?).bind (fun p => walk o p rest)

theorem walk_append (o : Orders N) (v : V) (as bs : List ℕ) :
    walk N o v (as ++ bs) = (walk N o v as).bind (fun p => walk N o p bs) := by
  induction as generalizing v with
  | nil => simp [walk]
  | cons i l ih =>
    simp only [List.cons_append, walk, Option.bind_assoc]
    cases h : (o v).val[i]? <;> simp [ih]

theorem exists_address (o : Orders N) {v : V} (h : Covered N v) :
    ∃ s word, N.pin s ∧ walk N o s word = some v := by
  induction h with
  | @anchor v hp => exact ⟨v, [], hp, rfl⟩
  | @parent v p _ hp ih =>
    obtain ⟨s, word, hs, hw⟩ := ih
    have hm := ((mem_choices N).mp (o v).property).1.mem_iff.mpr hp
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
    exact ⟨s, word ++ [i], hs, by simp [walk_append, hw, walk, hi]⟩

theorem walk_transport (g : aut N) (o : Orders N) (s : V) (word : List ℕ) :
    walk N (g • o) (g.val s) word = (walk N o s word).map g.val := by
  induction word generalizing s with
  | nil => rfl
  | cons i w ih =>
    have he : ((g • o) (g.val s)).val = (o s).val.map g.val := by
      change (o (g.val.symm (g.val s))).val.map g.val = _
      rw [Equiv.symm_apply_apply]
    simp only [walk, he, List.getElem?_map]
    cases h : (o s).val[i]? <;> simp [ih]

/-- A complete ordered-isomorphism test using one chosen reference address per
    vertex. The checks involve only the forced map and the input records. -/
theorem matches_iff_forced (o target : Orders N) (s : V → V) (word : V → List ℕ)
    (hs : ∀ v, N.pin (s v)) (hw : ∀ v, walk N o (s v) (word v) = some v) :
    target ∈ MulAction.orbit (aut N) o ↔
    ∃ f : V → V, (∀ v, walk N target (s v) (word v) = some (f v)) ∧
      Function.Bijective f ∧ (∀ v, N.pin v → f v = v) ∧
      (∀ v, N.color (f v) = N.color v) ∧
      ∀ v, (o v).val.map f = (target (f v)).val := by
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨g.val, fun v => ?_, g.val.bijective, g.property.2.2, g.property.2.1, fun v => ?_⟩
    · conv_lhs => arg 3; rw [← g.property.2.2 _ (hs v)]
      rw [walk_transport, hw]
      rfl
    · change _ = (o (g.val.symm (g.val v))).val.map g.val
      rw [Equiv.symm_apply_apply]
  · rintro ⟨f, _, hbij, hp, hc, hl⟩
    let e := Equiv.ofBijective f hbij
    have he : ∀ v, ((N.parents v).map e).Perm (N.parents (e v)) := by
      intro v
      have hh := (((mem_choices N).mp (o v).property).1.symm.map f)
      rw [hl v] at hh
      exact hh.trans ((mem_choices N).mp (target (f v)).property).1
    let g : aut N := ⟨e, he, hc, hp⟩
    refine ⟨g, ?_⟩
    funext v
    apply Subtype.ext
    change (o (e.symm v)).val.map f = (target v).val
    have eq := hl (e.symm v)
    change (o (e.symm v)).val.map f = (target (e (e.symm v))).val at eq
    rwa [e.apply_symm_apply] at eq

/-- The number of local orders is one per unambiguous vertex and two per tie. -/
def tied (v : V) : Bool := match N.parents v with
  | [a,b] => N.color a == N.color b
  | _ => false

theorem choices_card {v : V} (binary : (N.parents v).length ≤ 2)
    (simple : (N.parents v).Nodup) :
    (choices N v).card = if tied N v then 2 else 1 := by
  classical
  generalize he : N.parents v = l at *
  cases l with
  | nil =>
    have h : choices N v = {[]} := by ext l; simp +contextual [mem_choices, he, List.perm_nil]
    simp [h, tied, he]
  | cons a l =>
    cases l with
    | nil =>
      have h : choices N v = {[a]} := by ext l; simp +contextual [mem_choices, he, List.perm_singleton]
      simp [h, tied, he]
    | cons b l =>
      have hl : l = [] := List.length_eq_zero_iff.mp (by simpa using binary)
      subst l
      have hab : a ≠ b := by simpa using simple
      have hall : (N.parents v).permutations.toFinset = {[a,b], [b,a]} := by
        ext l
        simp [he, List.mem_permutations, List.perm_pair]
      rw [choices, hall]
      by_cases hc : N.color a = N.color b
      · simp [tied, he, Finset.filter_insert, Finset.filter_singleton, hc, hab]
      · rcases lt_or_gt_of_ne hc with h | h
        · simp [tied, he, Finset.filter_insert, Finset.filter_singleton, hc, h.le, not_le.mpr h]
        · simp [tied, he, Finset.filter_insert, Finset.filter_singleton, hc, h.le, not_le.mpr h]

theorem number_orders [Fintype V] (binary : ∀ v, (N.parents v).length ≤ 2)
    (simple : ∀ v, (N.parents v).Nodup) :
    Nat.card (Orders N) = 2 ^ (Finset.univ.filter (fun v => tied N v = true)).card := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_pi]
  simp_rw [Fintype.card_coe, choices_card N (binary _) (simple _)]
  simp [Finset.prod_ite]

theorem order_dvd_assignments [Fintype V] (covered : ∀ v, Covered N v)
    (binary : ∀ v, (N.parents v).length ≤ 2) (simple : ∀ v, (N.parents v).Nodup) :
    Nat.card (aut N) ∣ 2 ^ (Finset.univ.filter (fun v => tied N v = true)).card := by
  classical
  rw [← number_orders N binary simple]
  let Ω := Quotient (MulAction.orbitRel (aut N) (Orders N))
  let e : Orders N ≃ Ω × aut N :=
    (MulAction.selfEquivSigmaOrbits (aut N) (Orders N)).trans
      ((Equiv.sigmaCongrRight fun q => (matchingOrders N covered q.out).symm).trans
        (Equiv.sigmaEquivProd Ω (aut N)))
  rw [Nat.card_congr e, Nat.card_prod]
  exact dvd_mul_left _ _

section ProductCount

variable {I : Type*} [DecidableEq I] (B : V → I)

/-- Restrict the parent lists by retaining exactly the vertices of a fiber. -/
def pieceNetwork (i : I) : Network (Pieces.Fiber B i) where
  parents v := (N.parents v.val).filterMap
    (fun u => if h : B u = i then some ⟨u, h⟩ else none)
  color v := N.color v.val
  pin v := N.pin v.val

omit [DecidableEq V] in
theorem piece_edge (i : I) (u v : Pieces.Fiber B i) :
    u ∈ (pieceNetwork N B i).parents v ↔ u.val ∈ N.parents v.val := by
  rw [pieceNetwork, List.mem_filterMap]
  constructor
  · rintro ⟨w, hw, he⟩
    split at he
    · cases he
      exact hw
    · contradiction
  · intro h
    exact ⟨u.val, h, by simp [u.property]⟩

omit [DecidableEq V] in
theorem piece_simple (simple : ∀ v, (N.parents v).Nodup) (i : I) (v : Pieces.Fiber B i) :
    ((pieceNetwork N B i).parents v).Nodup := by
  apply List.Nodup.filterMap _ (simple v.val)
  intro a a' b hb hb'
  split at hb <;> split at hb' <;> simp_all
  exact congrArg Subtype.val (hb.trans hb'.symm)

/-- With a fixed partition and pinned crossings, the full adjacency-preserving
    group order is the product of matching ordered-assignment counts. -/
theorem count_by_piece_orders [Fintype I] [Finite V]
    (simple : ∀ v, (N.parents v).Nodup)
    (fixed : ∀ f : DirectedAut (fun u v => u ∈ N.parents v) N.color N.pin,
       ∀ v, B (f.val v) = B v)
    (cross : ∀ u v, u ∈ N.parents v → B u ≠ B v → N.pin u ∧ N.pin v)
    (covered : ∀ i v, Covered (pieceNetwork N B i) v)
    (reference : ∀ i, Orders (pieceNetwork N B i)) :
    Nat.card (DirectedAut (fun u v => u ∈ N.parents v) N.color N.pin) =
      ∏ i, Nat.card (MulAction.orbit (aut (pieceNetwork N B i)) (reference i)) := by
  rw [Pieces.count_product fixed cross]
  apply Finset.prod_congr rfl
  intro i _
  rw [count_matching _ (covered i), Nat.card_congr (graphAutEquiv _ (piece_simple N B simple i))]
  have eq : (fun u v => u ∈ (pieceNetwork N B i).parents v) =
      fun u v : Pieces.Fiber B i => u.val ∈ N.parents v.val := by
    funext u v
    exact propext (piece_edge N B i u v)
  rw [eq]
  rfl

end ProductCount

/-- When pins are exactly the leaves and colors are constant, the first parent
    at every reticulation specifies a support tree exactly when every unpinned
    vertex retains at least one outgoing arc. -/
def Supports (o : Orders N) : Prop :=
  ∀ v, N.pin v ∨ ∃ w, (o w).val.head? = some v

abbrev SupportsOrders := {o : Orders N // Supports N o}

/-- A switching chooses precisely one parent of each nonroot. -/
def Selects (v : V) : Option V → Prop
  | none => N.parents v = []
  | some p => p ∈ N.parents v

/-- The switching retains an outgoing arc at every unpinned vertex. -/
def SupportSelections :=
  {f : V → Option V // (∀ v, Selects N v (f v)) ∧
    ∀ v, N.pin v ∨ ∃ w, f w = some v}

omit [DecidableEq V] in
theorem selects_head {v : V} (l : List V) (hp : l.Perm (N.parents v)) :
    Selects N v l.head? := by
  cases l with
  | nil => exact List.perm_nil.mp hp.symm
  | cons a t => exact hp.mem_iff.mp (List.mem_cons_self ..)

omit [DecidableEq V] in
/-- For binary parent lists the head specifies the entire order. -/
theorem eq_of_head {a b : List V} (hp : a.Perm b) (hb : b.length ≤ 2)
    (hs : a.head? = b.head?) : a = b := by
  cases b with
  | nil => exact List.perm_nil.mp hp
  | cons x t =>
    cases t with
    | nil => exact List.perm_singleton.mp hp
    | cons y rest =>
      have hr : rest = [] := List.length_eq_zero_iff.mp (by simpa using hb)
      subst rest
      rcases List.perm_pair.mp hp with h | h
      · exact h
      · subst a
        rw [show y = x by simpa using hs]

theorem supports_equiv_selection (binary : ∀ v, (N.parents v).length ≤ 2)
    (constant : ∀ v, N.color v = 0) :
    Nonempty (SupportsOrders N ≃ SupportSelections N) := by
  classical
  let head : SupportsOrders N → SupportSelections N := fun o =>
    ⟨fun v => (o.val v).val.head?, fun v => selects_head N _ ((mem_choices N).mp (o.val v).property).1,
      o.property⟩
  refine ⟨Equiv.ofBijective head ⟨?_, ?_⟩⟩
  · intro x y h
    apply Subtype.ext
    funext v
    apply Subtype.ext
    have hx := ((mem_choices N).mp (x.val v).property).1
    have hy := ((mem_choices N).mp (y.val v).property).1
    apply eq_of_head (hx.trans hy.symm) (hy.length_eq.trans_le (binary v))
    exact congrFun (congrArg Subtype.val h) v
  · intro f
    let L : V → List V := fun v => match f.val v with
      | none => []
      | some p => p :: (N.parents v).erase p
    have choose : ∀ v, (L v).Perm (N.parents v) ∧ (L v).head? = f.val v := by
      intro v
      have h := f.property.1 v
      cases hv : f.val v with
      | none =>
        rw [hv] at h
        exact ⟨by simp [L, hv, show N.parents v = [] from h], by simp [L, hv]⟩
      | some p =>
        rw [hv] at h
        exact ⟨by simpa [L, hv] using (List.perm_cons_erase h).symm, by simp [L, hv]⟩
    have sort : ∀ l : List V, (l.map N.color).Pairwise (· ≤ ·) := by
      intro l
      induction l with
      | nil => simp
      | cons a t ih => simp [List.pairwise_cons, constant, ih]
    let o : Orders N := fun v => ⟨L v, (mem_choices N).mpr ⟨(choose v).1, sort _⟩⟩
    have ho : Supports N o := by
      intro v
      rcases f.property.2 v with h | ⟨w, hw⟩
      · exact .inl h
      · exact .inr ⟨w, (choose w).2.trans hw⟩
    exact ⟨⟨o, ho⟩, Subtype.ext (funext fun v => (choose v).2)⟩

theorem support_transport (g : aut N) {o : Orders N} (ho : Supports N o) :
    Supports N (g • o) := by
  intro v
  rcases ho (g.val.symm v) with hp | ⟨w, hw⟩
  · left
    have e := (g.property.2.2 _ hp).symm.trans (g.val.apply_symm_apply v)
    exact e ▸ hp
  · right
    refine ⟨g.val w, ?_⟩
    change ((o (g.val.symm (g.val w))).val.map g.val).head? = some v
    rw [g.val.symm_apply_apply, List.head?_map, hw]
    exact congrArg some (g.val.apply_symm_apply v)

instance : MulAction (aut N) (SupportsOrders N) where
  smul g o := ⟨g • o.val, support_transport N g o.property⟩
  one_smul o := Subtype.ext (one_smul (aut N) o.val)
  mul_smul g h o := Subtype.ext (mul_smul g h o.val)

theorem support_free (covered : ∀ v, Covered N v) (o : SupportsOrders N) :
    Function.Injective (fun g : aut N => g • o) := by
  intro g h he
  exact ordered_free N covered o.val (congrArg Subtype.val he)

noncomputable def support_orbit (covered : ∀ v, Covered N v) (o : SupportsOrders N) :
    aut N ≃ MulAction.orbit (aut N) o :=
  Equiv.ofBijective (fun g => ⟨g • o, g, rfl⟩)
    ⟨fun _ _ h => support_free N covered o (congrArg Subtype.val h),
     fun ⟨_, g, hg⟩ => ⟨g, Subtype.ext hg⟩⟩

theorem order_dvd_supports [Fintype V] (covered : ∀ v, Covered N v) :
    Nat.card (aut N) ∣ Nat.card (SupportsOrders N) := by
  classical
  let Ω := Quotient (MulAction.orbitRel (aut N) (SupportsOrders N))
  let e : SupportsOrders N ≃ Ω × aut N :=
    (MulAction.selfEquivSigmaOrbits (aut N) (SupportsOrders N)).trans
      ((Equiv.sigmaCongrRight fun q => (support_orbit N covered q.out).symm).trans
        (Equiv.sigmaEquivProd Ω (aut N)))
  rw [Nat.card_congr e, Nat.card_prod]
  exact dvd_mul_left _ _

theorem odd_supports_rigid [Fintype V] (covered : ∀ v, Covered N v)
    (binary : ∀ v, (N.parents v).length ≤ 2) (simple : ∀ v, (N.parents v).Nodup)
    (odd : Odd (Nat.card (SupportsOrders N))) : Nat.card (aut N) = 1 :=
  Nat.eq_one_of_dvd_coprimes (odd.coprime_two_left.pow_left _)
    (order_dvd_assignments N covered binary simple) (order_dvd_supports N covered)

theorem odd_selections_rigid [Fintype V] (covered : ∀ v, Covered N v)
    (binary : ∀ v, (N.parents v).length ≤ 2) (simple : ∀ v, (N.parents v).Nodup)
    (constant : ∀ v, N.color v = 0) (odd : Odd (Nat.card (SupportSelections N))) :
    Nat.card (DirectedAut (fun u v => u ∈ N.parents v) N.color N.pin) = 1 := by
  obtain ⟨e⟩ := supports_equiv_selection N binary constant
  rw [← Nat.card_congr (graphAutEquiv N simple)]
  apply odd_supports_rigid N covered binary simple
  rwa [Nat.card_congr e]

end SymmetryCounting
