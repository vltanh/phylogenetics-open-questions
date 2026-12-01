import Mathlib

/-!
Literal directed-edge operations for the hand graph bridge.  The graph is an
actual edge relation on a finite vertex type, not a record containing an assumed
normal-form correspondence.  Fresh subdivision vertices have type `Option V`.
The old reticulation vertex is removed, then the fresh vertex is renamed back.
-/

namespace HeadComponents.Literal

variable {V I : Type*}

abbrev Digraph (V : Type*) := V → V → Prop

def deleteArc (E : Digraph V) (a b : V) : Digraph V :=
  fun x y => E x y ∧ ¬ (x = a ∧ y = b)

/-- `none` is a genuinely fresh subdivision vertex. -/
def subdivide (E : Digraph V) (a b : V) : Digraph (Option V)
  | some x, some y => deleteArc E a b x y
  | some x, none => x = a
  | none, some y => y = b
  | none, none => False

def adjacent (E : Digraph V) (x y : V) : Prop := E x y ∨ E y x

def withinTwo (E : Digraph V) (x y : V) : Prop :=
  x = y ∨ adjacent E x y ∨ ∃ z, adjacent E x z ∧ adjacent E z y

@[simp] theorem adjacent_fresh (E : Digraph V) (a b x : V) :
    adjacent (subdivide E a b) (some x) none ↔ x = a ∨ x = b := by
  simp [adjacent, subdivide]

theorem adjacent_old (E : Digraph V) (a b x y : V)
    (hxa : x ≠ a) (hxb : x ≠ b) :
    adjacent (subdivide E a b) (some x) (some y) ↔ adjacent E x y := by
  simp [adjacent, subdivide, deleteArc, hxa, hxb]

/-- Exact radius criterion in a literal subdivided graph; no coordinate model is
    used in its hypotheses. -/
theorem radius_iff (E : Digraph V) (v p h a b : V)
    (hn : ∀ x, adjacent E v x ↔ x = p ∨ x = h) :
    withinTwo (subdivide E a b) (some v) none ↔
      v = a ∨ v = b ∨ p = a ∨ p = b ∨ h = a ∨ h = b := by
  by_cases hva : v = a
  · exact iff_of_true (Or.inr (Or.inl ((adjacent_fresh E a b v).mpr (Or.inl hva))))
      (Or.inl hva)
  by_cases hvb : v = b
  · exact iff_of_true (Or.inr (Or.inl ((adjacent_fresh E a b v).mpr (Or.inr hvb))))
      (Or.inr (Or.inl hvb))
  constructor
  · rintro (he | he | ⟨z, hvz, hzn⟩)
    · cases he
    · exact False.elim (((adjacent_fresh E a b v).mp he).elim hva hvb)
    · cases z with
      | none => exact False.elim (((adjacent_fresh E a b v).mp hvz).elim hva hvb)
      | some x =>
        have hx := (hn x).mp ((adjacent_old E a b v x hva hvb).mp hvz)
        have ht := (adjacent_fresh E a b x).mp hzn
        rcases hx with rfl | rfl <;> rcases ht with ht | ht <;> simp_all
  · intro he
    simp only [hva, hvb, false_or] at he
    rcases he with he | he | he | he
    · refine Or.inr (Or.inr ⟨some p, ?_, ?_⟩)
      · exact (adjacent_old E a b v p hva hvb).mpr ((hn p).mpr (Or.inl rfl))
      · exact (adjacent_fresh E a b p).mpr (Or.inl he)
    · refine Or.inr (Or.inr ⟨some p, ?_, ?_⟩)
      · exact (adjacent_old E a b v p hva hvb).mpr ((hn p).mpr (Or.inl rfl))
      · exact (adjacent_fresh E a b p).mpr (Or.inr he)
    · refine Or.inr (Or.inr ⟨some h, ?_, ?_⟩)
      · exact (adjacent_old E a b v h hva hvb).mpr ((hn h).mpr (Or.inr rfl))
      · exact (adjacent_fresh E a b h).mpr (Or.inl he)
    · refine Or.inr (Or.inr ⟨some h, ?_, ?_⟩)
      · exact (adjacent_old E a b v h hva hvb).mpr ((hn h).mpr (Or.inr rfl))
      · exact (adjacent_fresh E a b h).mpr (Or.inr he)

theorem deleted_neighbors (E : Digraph V) (u v p h : V)
    (huv : u ≠ v) (hpu : p ≠ u)
    (hin : ∀ x, E x v ↔ x = u ∨ x = p)
    (hout : ∀ y, E v y ↔ y = h) :
    ∀ x, adjacent (deleteArc E u v) v x ↔ x = p ∨ x = h := by
  intro x
  simp only [adjacent, deleteArc, hin, hout]
  constructor
  · rintro (⟨hx, _⟩ | ⟨hx, hxu⟩)
    · exact Or.inr hx
    · rcases hx with hx | hx
      · exact False.elim (hxu ⟨hx, rfl⟩)
      · exact Or.inl hx
  · rintro (rfl | hx)
    · exact Or.inr ⟨Or.inr rfl, fun he => hpu he.1⟩
    · exact Or.inl ⟨hx, fun he => huv he.1.symm⟩

/-- Definition 7's local-radius condition forces the target arc to meet the old
    head, its other parent, or its child.  The reticulation degrees imply this. -/
theorem head_target_exhaustion (E : Digraph V) (u v p h a b : V)
    (huv : u ≠ v) (hpu : p ≠ u)
    (hin : ∀ x, E x v ↔ x = u ∨ x = p)
    (hout : ∀ y, E v y ↔ y = h) :
    withinTwo (subdivide (deleteArc E u v) a b) (some v) none ↔
      v = a ∨ v = b ∨ p = a ∨ p = b ∨ h = a ∨ h = b :=
  radius_iff _ v p h a b (deleted_neighbors E u v p h huv hpu hin hout)

/-- Removing a degree-(1,1) vertex, including the vertex itself. -/
def suppress (E : Digraph V) (v p h : V) : Digraph V :=
  fun x y => x ≠ v ∧ y ≠ v ∧ (E x y ∨ (x = p ∧ y = h))

/-- The literal delete, subdivide, suppress, reattach sequence, with fresh head. -/
def finished (E : Digraph V) (u v p h a b : V) : Digraph (Option V) :=
  fun x y => suppress (subdivide (deleteArc E u v) a b) (some v) (some p) (some h) x y ∨
    (x = some u ∧ y = none)

def reuse [DecidableEq V] (v x : V) : Option V := if x = v then none else some x

/-- The usual three-arc head rewiring, keeping the old name for the fresh head. -/
def headRewire (E : Digraph V) (u v p h a b : V) : Digraph V :=
  fun x y => deleteArc (deleteArc (deleteArc (deleteArc E u v) p v) v h) a b x y ∨
    (x = p ∧ y = h) ∨ (x = u ∧ y = v) ∨
    (x = a ∧ y = v) ∨ (x = v ∧ y = b)

theorem reuse_injective [DecidableEq V] (v : V) : Function.Injective (reuse v) := by
  intro x y he
  by_cases hx : x = v <;> by_cases hy : y = v <;> simp_all [reuse]

theorem reuse_avoids_old [DecidableEq V] (v x : V) : reuse v x ≠ some v := by
  by_cases hx : x = v <;> simp [reuse, hx]

/-- Reuse covers exactly the vertices remaining after the old head is removed. -/
theorem reuse_range [DecidableEq V] (v : V) (z : Option V) :
    (∃ x, reuse v x = z) ↔ z ≠ some v := by
  constructor
  · rintro ⟨x, rfl⟩
    exact reuse_avoids_old v x
  · intro hz
    cases z with
    | none => exact ⟨v, by simp [reuse]⟩
    | some x =>
      have hx : x ≠ v := fun he => hz (congrArg some he)
      exact ⟨x, by simp [reuse, hx]⟩

/-- This is an identity of actual edge relations, proved from the local degrees;
    it is not a definition asserting that coordinates represent head moves. -/
theorem literal_rewire_eq [DecidableEq V] (E : Digraph V) (u v p h a b : V)
    (huv : u ≠ v) (hpv : p ≠ v) (hhv : h ≠ v) (hav : a ≠ v) (hbv : b ≠ v)
    (hin : ∀ x, E x v ↔ x = u ∨ x = p)
    (hout : ∀ y, E v y ↔ y = h) :
    (fun x y => finished E u v p h a b (reuse v x) (reuse v y)) =
      headRewire E u v p h a b := by
  funext x y
  apply propext
  by_cases hx : x = v <;> by_cases hy : y = v
  · subst x; subst y
    simp [finished, suppress, subdivide, deleteArc, reuse, headRewire,
      hin, hout, huv, hpv, hhv, hav, hbv, Ne.symm huv, Ne.symm hpv,
      Ne.symm hhv, Ne.symm hav, Ne.symm hbv] <;> tauto
  · subst x
    simp [finished, suppress, subdivide, deleteArc, reuse, headRewire,
      hy, hout, huv, hpv, hhv, hav, hbv, Ne.symm huv, Ne.symm hpv,
      Ne.symm hhv, Ne.symm hav, Ne.symm hbv] <;> tauto
  · subst y
    simp [finished, suppress, subdivide, deleteArc, reuse, headRewire,
      hx, hin, huv, hpv, hhv, hav, hbv, Ne.symm huv, Ne.symm hpv,
      Ne.symm hhv, Ne.symm hav, Ne.symm hbv] <;> tauto
  · simp [finished, suppress, subdivide, deleteArc, reuse, headRewire, hx, hy]

/-- Every edge whose source lies outside the edited source set is unchanged. -/
theorem exterior_unchanged (E : Digraph V) (u v p h a b x y : V)
    (hxu : x ≠ u) (hxp : x ≠ p) (hxv : x ≠ v) (hxa : x ≠ a) :
    headRewire E u v p h a b x y ↔ E x y := by
  simp [headRewire, deleteArc, hxu, hxp, hxv, hxa]

/-- Cardinalities of the actual finite incoming and outgoing neighbor sets. -/
noncomputable def inDegree (E : Digraph V) (x : V) : ℕ := Nat.card {y // E y x}
noncomputable def outDegree (E : Digraph V) (x : V) : ℕ := Nat.card {y // E x y}

theorem outDegree_transport (E F : Digraph V) (x : V) (e : V ≃ V)
    (he : ∀ y, F x y ↔ E x (e y)) : outDegree F x = outDegree E x :=
  Nat.card_congr (e.subtypeEquiv he)

theorem inDegree_transport (E F : Digraph V) (x : V) (e : V ≃ V)
    (he : ∀ y, F y x ↔ E (e y) x) : inDegree F x = inDegree E x :=
  Nat.card_congr (e.subtypeEquiv he)

/-- An increasing natural-number ranking is a concrete acyclicity witness. -/
def Ranked (E : Digraph V) : Prop := ∃ r : V → ℕ, ∀ x y, E x y → r x < r y

/-- The ranking excludes every nonempty directed closed walk. -/
theorem ranked_no_cycle (E : Digraph V) (hr : Ranked E) (x : V) :
    ¬ Relation.TransGen E x x := by
  obtain ⟨r, hr⟩ := hr
  have path_lt : ∀ {a b}, Relation.TransGen E a b → r a < r b := by
    intro a b hab
    induction hab with
    | single he => exact hr _ _ he
    | tail _ he ih => exact lt_trans ih (hr _ _ he)
  intro hx
  exact (Nat.lt_irrefl (r x)) (path_lt hx)

/-- Literal rooted graph data; our network statements use finite vertex types. -/
structure Rooted (V A : Type*) where
  edge : Digraph V
  root : V
  taxon : V → Option A

namespace Rooted

variable {A : Type*}

def withEdges (G : Rooted V A) (E : Digraph V) : Rooted V A :=
  ⟨E, G.root, G.taxon⟩

/-- Binary degrees and distinct leaf labels, with exactly the designated
    reticulation. No component or move correspondence is included here. -/
def Shape (G : Rooted V A) (v : V) : Prop :=
  G.root ≠ v ∧ G.taxon G.root = none ∧ G.taxon v = none ∧
  inDegree G.edge G.root = 0 ∧ outDegree G.edge G.root = 1 ∧
  inDegree G.edge v = 2 ∧ outDegree G.edge v = 1 ∧
  (∀ x, x ≠ G.root → x ≠ v → inDegree G.edge x = 1 ∧
    ((G.taxon x = none ∧ outDegree G.edge x = 2) ∨
      (G.taxon x ≠ none ∧ outDegree G.edge x = 0))) ∧
  (∀ x y a, G.taxon x = some a → G.taxon y = some a → x = y)

def IsTierOne (G : Rooted V A) (v : V) : Prop := Ranked G.edge ∧ G.Shape v

/-- The intrinsic ranking and binary degrees imply that every vertex is
    reached from the designated root; reachability is not an assumed field. -/
theorem root_reaches (G : Rooted V A) (v : V) (hG : G.IsTierOne v) (x : V) :
    Relation.ReflTransGen G.edge G.root x := by
  obtain ⟨⟨r, hr⟩, hs⟩ := hG
  rcases hs with ⟨hrv, hlabelRoot, hlabelV, hinRoot, houtRoot, hinV, houtV, hrest, hlabels⟩
  have predecessor : ∀ y, y ≠ G.root → ∃ z, G.edge z y := by
    intro y hy
    have hpos : 0 < inDegree G.edge y := by
      by_cases hyv : y = v
      · simpa [hyv, hinV]
      · rw [(hrest y hy hyv).1]
        decide
    have hcard : 0 < Nat.card {z // G.edge z y} := hpos
    obtain ⟨⟨z, hz⟩⟩ := (Nat.card_pos_iff.mp hcard).1
    exact ⟨z, hz⟩
  have reaches : ∀ n, ∀ y, r y = n → Relation.ReflTransGen G.edge G.root y := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro y hy
      by_cases hyr : y = G.root
      · subst y
        exact .refl
      · obtain ⟨z, hz⟩ := predecessor y hyr
        have hlt : r z < n := by simpa [hy] using hr z y hz
        exact (ih (r z) hlt z rfl).tail hz
  exact reaches (r x) x rfl

theorem shape_withEdges (G : Rooted V A) (F : Digraph V) (v : V)
    (hd : ∀ x, inDegree F x = inDegree G.edge x ∧ outDegree F x = outDegree G.edge x) :
    (G.withEdges F).Shape v ↔ G.Shape v := by
  have hi : ∀ x, inDegree F x = inDegree G.edge x := fun x => (hd x).1
  have ho : ∀ x, outDegree F x = outDegree G.edge x := fun x => (hd x).2
  simp [Shape, withEdges, hi, ho]

/-- A literal nontrivial distance-1 head operation between valid tier-one graphs.
    The output is defined by the fresh-vertex procedure, not by coordinate rules. -/
def HeadMove [DecidableEq V] (G H : Rooted V A) : Prop :=
  G.root = H.root ∧ G.taxon = H.taxon ∧
  ∃ u v p h a b,
    G.IsTierOne v ∧ H.IsTierOne v ∧ u ≠ p ∧ u ≠ v ∧ p ≠ v ∧ h ≠ v ∧
    a ≠ v ∧ b ≠ v ∧ deleteArc G.edge u v a b ∧
    (∀ x, G.edge x v ↔ x = u ∨ x = p) ∧
    (∀ y, G.edge v y ↔ y = h) ∧
    H.edge = (fun x y => finished G.edge u v p h a b (reuse v x) (reuse v y)) ∧
    withinTwo (subdivide (deleteArc G.edge u v) a b) (some v) none

end Rooted

/-- Concrete port vertices. `outside` can contain any finite remaining graph. -/
inductive Port (I : Type*) where
  | outside : I → Port I
  | u | p | v | h | a | b
  deriving DecidableEq, Fintype

namespace Port

variable (K : Digraph (Port I))

/-- The background contains neither of the two internal patch vertices. -/
def splitContext : Digraph (Port I) :=
  fun x y => K x y ∧ x ≠ v ∧ x ≠ h ∧ y ≠ v ∧ y ≠ h

def splitBefore : Digraph (Port I) := fun x y =>
  splitContext K x y ∨ (x = u ∧ y = v) ∨ (x = p ∧ y = v) ∨
    (x = v ∧ y = h) ∨ (x = h ∧ y = a) ∨ (x = h ∧ y = b)

def splitAfter : Digraph (Port I) := fun x y =>
  splitContext K x y ∨ (x = u ∧ y = v) ∨ (x = p ∧ y = h) ∨
    (x = h ∧ y = v) ∨ (x = h ∧ y = a) ∨ (x = v ∧ y = b)

/-- The side/focus interchange has no background edges out of p or at v. -/
def swapContext : Digraph (Port I) :=
  fun x y => K x y ∧ x ≠ p ∧ x ≠ v ∧ y ≠ v

def swapBefore : Digraph (Port I) := fun x y =>
  swapContext K x y ∨ (x = u ∧ y = v) ∨ (x = p ∧ y = v) ∨
    (x = p ∧ y = a) ∨ (x = v ∧ y = h)

def swapAfter : Digraph (Port I) := fun x y =>
  swapContext K x y ∨ (x = u ∧ y = v) ∨ (x = p ∧ y = v) ∨
    (x = p ∧ y = h) ∨ (x = v ∧ y = a)

/-- The split patch is extracted from four ordinary raw neighbor equations.
    No hypothesis equates the graph with a coordinate realization. -/
theorem split_extract (E : Digraph (Port I))
    (hinv : ∀ x, E x v ↔ x = u ∨ x = p)
    (houtv : ∀ y, E v y ↔ y = h)
    (hinh : ∀ x, E x h ↔ x = v)
    (houth : ∀ y, E h y ↔ y = a ∨ y = b) :
    E = splitBefore E := by
  funext x y
  apply propext
  cases x <;> cases y <;>
    simp [splitBefore, splitContext, hinv, houtv, hinh, houth]

/-- The swap patch is likewise extracted from the raw local neighborhoods. -/
theorem swap_extract (E : Digraph (Port I))
    (hinv : ∀ x, E x v ↔ x = u ∨ x = p)
    (houtv : ∀ y, E v y ↔ y = h)
    (houtp : ∀ y, E p y ↔ y = v ∨ y = a) :
    E = swapBefore E := by
  funext x y
  apply propext
  cases x <;> cases y <;>
    simp [swapBefore, swapContext, hinv, houtv, houtp]

/-- A focus split is exactly one literal head rewiring in arbitrary background. -/
theorem split_rewire :
    headRewire (splitBefore K) u v p h h b = splitAfter K := by
  funext x y
  apply propext
  cases x <;> cases y <;>
    simp [headRewire, deleteArc, splitBefore, splitAfter, splitContext]

/-- Interchanging the adjacent pendant and focus is exactly one head rewiring. -/
theorem swap_rewire :
    headRewire (swapBefore K) u v p h p a = swapAfter K := by
  funext x y
  apply propext
  cases x <;> cases y <;>
    simp [headRewire, deleteArc, swapBefore, swapAfter, swapContext]

theorem split_literal [DecidableEq I] :
    (fun x y => finished (splitBefore K) u v p h h b (reuse v x) (reuse v y)) =
      splitAfter K := by
  rw [literal_rewire_eq]
  · exact split_rewire K
  · simp
  · simp
  · simp
  · simp
  · simp
  · intro x; cases x <;> simp [splitBefore, splitContext]
  · intro y; cases y <;> simp [splitBefore, splitContext]

theorem swap_literal [DecidableEq I] :
    (fun x y => finished (swapBefore K) u v p h p a (reuse v x) (reuse v y)) =
      swapAfter K := by
  rw [literal_rewire_eq]
  · exact swap_rewire K
  · simp
  · simp
  · simp
  · simp
  · simp
  · intro x; cases x <;> simp [swapBefore, swapContext]
  · intro y; cases y <;> simp [swapBefore, swapContext]

theorem split_radius :
    withinTwo (subdivide (deleteArc (splitBefore K) u v) h b) (some v) none := by
  refine Or.inr (Or.inr ⟨some h, ?_, ?_⟩)
  · simp [adjacent, subdivide, deleteArc, splitBefore, splitContext]
  · simp

theorem swap_radius :
    withinTwo (subdivide (deleteArc (swapBefore K) u v) p a) (some v) none := by
  refine Or.inr (Or.inr ⟨some p, ?_, ?_⟩)
  · simp [adjacent, subdivide, deleteArc, swapBefore, swapContext]
  · simp

theorem split_ranked [DecidableEq I] (hr : Ranked (splitBefore K)) :
    Ranked (splitAfter K) := by
  obtain ⟨r, hr⟩ := hr
  have huv := hr u v (by simp [splitBefore])
  have hpv := hr p v (by simp [splitBefore])
  have hvh := hr v h (by simp [splitBefore])
  have hha := hr h a (by simp [splitBefore])
  have hhb := hr h b (by simp [splitBefore])
  let s := Equiv.swap (v : Port I) h
  refine ⟨fun x => r (s x), ?_⟩
  intro x y he
  rcases he with he | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hx : s x = x := Equiv.swap_apply_of_ne_of_ne he.2.1 he.2.2.1
    have hy : s y = y := Equiv.swap_apply_of_ne_of_ne he.2.2.2.1 he.2.2.2.2
    simpa [hx, hy] using hr x y (Or.inl he)
  · simpa [s, Equiv.swap_apply_def] using lt_trans huv hvh
  · simpa [s, Equiv.swap_apply_def] using hpv
  · simpa [s, Equiv.swap_apply_def] using hvh
  · simpa [s, Equiv.swap_apply_def] using lt_trans hvh hha
  · simpa [s, Equiv.swap_apply_def] using hhb

/-- The swap is acyclic under the natural pendant-frontier ranking condition.
    The condition is explicit; general DAG extraction is not silently assumed. -/
theorem swap_ranked (r : Port I → ℕ)
    (hr : ∀ x y, swapBefore K x y → r x < r y) (hva : r v < r a) :
    Ranked (swapAfter K) := by
  refine ⟨r, ?_⟩
  intro x y he
  rcases he with he | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hr x y (Or.inl he)
  · exact hr u v (by simp [swapBefore])
  · exact hr p v (by simp [swapBefore])
  · exact lt_trans (hr p v (by simp [swapBefore])) (hr v h (by simp [swapBefore]))
  · exact hva

def splitOutPerm [DecidableEq I] : Port I → Equiv.Perm (Port I)
  | p => Equiv.swap v h
  | v => Equiv.swap h b
  | h => Equiv.swap v b
  | _ => Equiv.refl _

def splitInPerm [DecidableEq I] : Port I → Equiv.Perm (Port I)
  | v => Equiv.swap p h
  | h => Equiv.swap v p
  | b => Equiv.swap h v
  | _ => Equiv.refl _

def swapOutPerm [DecidableEq I] : Port I → Equiv.Perm (Port I)
  | p => Equiv.swap a h
  | v => Equiv.swap a h
  | _ => Equiv.refl _

def swapInPerm [DecidableEq I] : Port I → Equiv.Perm (Port I)
  | a => Equiv.swap p v
  | h => Equiv.swap p v
  | _ => Equiv.refl _

theorem split_out_transport [DecidableEq I] (x y : Port I) :
    splitAfter K x y ↔ splitBefore K x (splitOutPerm x y) := by
  cases x <;> cases y <;>
    simp [splitAfter, splitBefore, splitContext, splitOutPerm, Equiv.swap_apply_def]

theorem split_in_transport [DecidableEq I] (x y : Port I) :
    splitAfter K y x ↔ splitBefore K (splitInPerm x y) x := by
  cases x <;> cases y <;>
    simp [splitAfter, splitBefore, splitContext, splitInPerm, Equiv.swap_apply_def]

theorem swap_out_transport [DecidableEq I] (x y : Port I) :
    swapAfter K x y ↔ swapBefore K x (swapOutPerm x y) := by
  cases x <;> cases y <;>
    simp [swapAfter, swapBefore, swapContext, swapOutPerm, Equiv.swap_apply_def]

theorem swap_in_transport [DecidableEq I] (x y : Port I) :
    swapAfter K y x ↔ swapBefore K (swapInPerm x y) x := by
  cases x <;> cases y <;>
    simp [swapAfter, swapBefore, swapContext, swapInPerm, Equiv.swap_apply_def]

/-- The realization preserves every vertex's incoming and outgoing degrees. -/
theorem split_degrees [DecidableEq I] (x : Port I) :
    inDegree (splitAfter K) x = inDegree (splitBefore K) x ∧
      outDegree (splitAfter K) x = outDegree (splitBefore K) x :=
  ⟨inDegree_transport _ _ x (splitInPerm x) (split_in_transport K x),
    outDegree_transport _ _ x (splitOutPerm x) (split_out_transport K x)⟩

theorem swap_degrees [DecidableEq I] (x : Port I) :
    inDegree (swapAfter K) x = inDegree (swapBefore K) x ∧
      outDegree (swapAfter K) x = outDegree (swapBefore K) x :=
  ⟨inDegree_transport _ _ x (swapInPerm x) (swap_in_transport K x),
    outDegree_transport _ _ x (swapOutPerm x) (swap_out_transport K x)⟩

theorem split_exterior (x y : Port I) (hxp : x ≠ p) (hxv : x ≠ v) (hxh : x ≠ h) :
    splitAfter K x y ↔ splitBefore K x y := by
  cases x <;> cases y <;> simp_all [splitAfter, splitBefore, splitContext]

theorem swap_exterior (x y : Port I) (hxp : x ≠ p) (hxv : x ≠ v) :
    swapAfter K x y ↔ swapBefore K x y := by
  cases x <;> cases y <;> simp_all [swapAfter, swapBefore, swapContext]

/-- A split realizes a legal literal distance-1 head move of actual finite
    binary rooted graphs, preserving the fixed root and every leaf label. -/
theorem split_headMove {A : Type*} [Fintype I] [DecidableEq I]
    (G : Rooted (Port I) A) (hE : G.edge = splitBefore K) (hG : G.IsTierOne v) :
    Rooted.HeadMove G (G.withEdges (splitAfter K)) := by
  have hd : ∀ x, inDegree (splitAfter K) x = inDegree G.edge x ∧
      outDegree (splitAfter K) x = outDegree G.edge x := by
    simpa [hE] using split_degrees K
  have hH : (G.withEdges (splitAfter K)).IsTierOne v := by
    refine ⟨split_ranked K ?_, (Rooted.shape_withEdges G _ v hd).mpr hG.2⟩
    simpa [hE] using hG.1
  refine ⟨rfl, rfl, u, v, p, h, h, b, hG, hH, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp [hE, deleteArc, splitBefore, splitContext]
  · intro x; cases x <;> simp [hE, splitBefore, splitContext]
  · intro y; cases y <;> simp [hE, splitBefore, splitContext]
  · simpa [Rooted.withEdges, hE] using (split_literal K).symm
  · simpa [hE] using split_radius K

/-- The adjacent-side swap realizes a legal move under an explicit increasing
    ranking that places both pendant roots below the reticulation. -/
theorem swap_headMove {A : Type*} [Fintype I] [DecidableEq I]
    (G : Rooted (Port I) A) (hE : G.edge = swapBefore K) (hG : G.IsTierOne v)
    (r : Port I → ℕ) (hr : ∀ x y, G.edge x y → r x < r y) (hva : r v < r a) :
    Rooted.HeadMove G (G.withEdges (swapAfter K)) := by
  have hd : ∀ x, inDegree (swapAfter K) x = inDegree G.edge x ∧
      outDegree (swapAfter K) x = outDegree G.edge x := by
    simpa [hE] using swap_degrees K
  have hH : (G.withEdges (swapAfter K)).IsTierOne v := by
    refine ⟨swap_ranked K r ?_ hva, (Rooted.shape_withEdges G _ v hd).mpr hG.2⟩
    simpa [hE] using hr
  refine ⟨rfl, rfl, u, v, p, h, p, a, hG, hH, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp [hE, deleteArc, swapBefore, swapContext]
  · intro x; cases x <;> simp [hE, swapBefore, swapContext]
  · intro y; cases y <;> simp [hE, swapBefore, swapContext]
  · simpa [Rooted.withEdges, hE] using (swap_literal K).symm
  · simpa [hE] using swap_radius K

/-- Raw-graph split soundness with neighborhood hypotheses, rather than an
    assumed normal-form/graph correspondence. -/
theorem split_from_neighborhood {A : Type*} [Fintype I] [DecidableEq I]
    (G : Rooted (Port I) A) (hG : G.IsTierOne v)
    (hinv : ∀ x, G.edge x v ↔ x = u ∨ x = p)
    (houtv : ∀ y, G.edge v y ↔ y = h)
    (hinh : ∀ x, G.edge x h ↔ x = v)
    (houth : ∀ y, G.edge h y ↔ y = a ∨ y = b) :
    Rooted.HeadMove G (G.withEdges (splitAfter G.edge)) :=
  split_headMove G.edge G (split_extract G.edge hinv houtv hinh houth) hG

/-- Raw-graph swap soundness with the explicit pendant-frontier ranking. -/
theorem swap_from_neighborhood {A : Type*} [Fintype I] [DecidableEq I]
    (G : Rooted (Port I) A) (hG : G.IsTierOne v)
    (hinv : ∀ x, G.edge x v ↔ x = u ∨ x = p)
    (houtv : ∀ y, G.edge v y ↔ y = h)
    (houtp : ∀ y, G.edge p y ↔ y = v ∨ y = a)
    (r : Port I → ℕ) (hr : ∀ x y, G.edge x y → r x < r y) (hva : r v < r a) :
    Rooted.HeadMove G (G.withEdges (swapAfter G.edge)) :=
  swap_headMove G.edge G (swap_extract G.edge hinv houtv houtp) hG r hr hva


end Port
end HeadComponents.Literal
