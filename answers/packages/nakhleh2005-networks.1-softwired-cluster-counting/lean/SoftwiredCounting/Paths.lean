module

public import SoftwiredCounting.Membership

@[expose] public section

namespace SoftwiredCounting

variable {n m : ℕ} (G : EdgeData n m) (a : Fin n → Bool) (q : Fin m → Bool)

/-- Successive arcs traverse every finite chain interval. -/
theorem finite_chain_paths {W : Type*} (R : W → W → Prop) (d : ℕ)
    (f : Fin (d + 1) → W)
    (next : ∀ i : Fin d, R (f i.castSucc) (f i.succ))
    (i j : Fin (d + 1)) (hij : i.val ≤ j.val) :
    Relation.ReflTransGen R (f i) (f j) := by
  have aux : ∀ t : ℕ, ∀ j : Fin (d + 1), j.val = t →
      ∀ i : Fin (d + 1), i.val ≤ j.val → Relation.ReflTransGen R (f i) (f j) := by
    intro t
    induction t with
    | zero =>
        intro j hj i hi
        have heq : i = j := Fin.ext (by omega)
        subst i
        exact .refl
    | succ t ih =>
        intro j hj i hi
        by_cases heq : i = j
        · subst i; exact .refl
        have hit : i.val ≤ t := by
          have hn : i.val ≠ j.val := fun h => heq (Fin.ext h)
          omega
        have htd : t < d := by have := j.isLt; omega
        let p : Fin d := ⟨t, htd⟩
        have hpath := ih p.castSucc rfl i hit
        have hsucc : p.succ = j := Fin.ext (by simp [p]; omega)
        simpa [hsucc] using hpath.tail (next p)
  exact aux j.val j rfl i hij

theorem top_chain (b : Bool) (i j : Fin (n + 1)) (h : i.val ≤ j.val) :
    Relation.ReflTransGen (Step G a q) (.top b i) (.top b j) :=
  finite_chain_paths _ n (Vertex.top b) (Step.topNext b) i j h

theorem track_chain (v : Fin n) (i j : Fin (m + 1)) (h : i.val ≤ j.val) :
    Relation.ReflTransGen (Step G a q) (.track v i) (.track v j) :=
  finite_chain_paths _ m (Vertex.track v) (Step.trackNext v) i j h

theorem desc_step {u v : Vertex n m} (h : Step G a q u v) (l : Label n m) :
    Desc G a q v l → Desc G a q u l := by
  cases h with
  | rootTop b => simp [Desc]
  | topNext b i =>
      cases l <;> simp only [Desc, Fin.val_succ, Fin.val_castSucc]
      · exact id
      all_goals exact fun h => ⟨le_trans (Nat.le_succ _) h.1, h.2⟩
  | topSelector i =>
      cases l with
      | anchor b => simp [Desc]
      | marker v => intro h; subst v; simp [Desc]
      | edge e =>
          intro h
          change selected G q e = i at h
          simp [Desc, h]
  | selectorTrack i =>
      cases l <;> simp [Desc]
  | trackNext i e =>
      cases l <;> simp only [Desc, Fin.val_succ, Fin.val_castSucc]
      · exact id
      · exact id
      · exact fun h => ⟨le_trans (Nat.le_succ _) h.1, h.2⟩
  | trackJoin e =>
      cases l with
      | anchor b => simp [Desc]
      | marker i => simp [Desc]
      | edge f => intro h; change f = e at h; subst f; simp [Desc]
  | joinLeaf e => cases l <;> simp [Desc]

theorem desc_along_path {u v : Vertex n m}
    (h : Relation.ReflTransGen (Step G a q) u v) (l : Label n m) :
    Desc G a q v l → Desc G a q u l := by
  induction h with
  | refl => exact id
  | @tail v w hpath hstep ih =>
      intro hl
      exact ih (desc_step G a q hstep l hl)

theorem leaf_desc_self (l : Label n m) : Desc G a q (leafVertex l) l := by
  cases l <;> simp [Desc, leafVertex]

theorem desc_of_reaches {v : Vertex n m} {l : Label n m} (h : Reaches G a q v l) :
    Desc G a q v l :=
  desc_along_path G a q h l (leaf_desc_self G a q l)

theorem top_reaches_anchor (b : Bool) (i : Fin (n + 1)) :
    Reaches G a q (.top b i) (.anchor b) := by
  exact top_chain G a q b i (Fin.last n) (Nat.le_of_lt_succ i.isLt)

theorem track_reaches_marker (v : Fin n) (j : Fin (m + 1)) :
    Reaches G a q (.track v j) (.marker v) := by
  exact track_chain G a q v j (Fin.last m) (Nat.le_of_lt_succ j.isLt)

theorem selector_reaches_marker (v : Fin n) :
    Reaches G a q (.selector v) (.marker v) :=
  (Relation.ReflTransGen.single (Step.selectorTrack v)).trans
    (track_reaches_marker G a q v 0)

theorem track_reaches_edge (v : Fin n) (j : Fin (m + 1)) (e : Fin m)
    (hje : j.val ≤ e.val) (hparent : selected G q e = v) :
    Reaches G a q (.track v j) (.edge e) := by
  have h := track_chain G a q v j e.castSucc hje
  have hj : Step G a q (.track v e.castSucc) (.join e) := by
    simpa [hparent] using (Step.trackJoin (G := G) (a := a) (q := q) e)
  exact (h.tail hj).tail (Step.joinLeaf e)

theorem selector_reaches_edge (v : Fin n) (e : Fin m)
    (hparent : selected G q e = v) : Reaches G a q (.selector v) (.edge e) :=
  (Relation.ReflTransGen.single (Step.selectorTrack v)).trans
    (track_reaches_edge G a q v 0 e (Nat.zero_le _) hparent)

theorem top_reaches_marker (b : Bool) (j : Fin (n + 1)) (v : Fin n)
    (hjv : j.val ≤ v.val) (hav : a v = b) :
    Reaches G a q (.top b j) (.marker v) := by
  have h := top_chain G a q b j v.castSucc hjv
  have hs : Step G a q (.top b v.castSucc) (.selector v) := by
    simpa [hav] using (Step.topSelector (G := G) (a := a) (q := q) v)
  exact (h.tail hs).trans (selector_reaches_marker G a q v)

theorem top_reaches_edge (b : Bool) (j : Fin (n + 1)) (e : Fin m)
    (hje : j.val ≤ (selected G q e).val) (hae : a (selected G q e) = b) :
    Reaches G a q (.top b j) (.edge e) := by
  let v := selected G q e
  have h := top_chain G a q b j v.castSucc hje
  have hs : Step G a q (.top b v.castSucc) (.selector v) := by
    simpa [v, hae] using (Step.topSelector (G := G) (a := a) (q := q) v)
  exact (h.tail hs).trans (selector_reaches_edge G a q v e rfl)

/-- Every clause of the explicit descendant relation is witnessed by an actual path. -/
theorem reaches_of_desc {v : Vertex n m} {l : Label n m} (h : Desc G a q v l) :
    Reaches G a q v l := by
  cases v with
  | root =>
      cases l with
      | anchor b =>
          exact (Relation.ReflTransGen.single (Step.rootTop b)).trans
            (top_reaches_anchor G a q b 0)
      | marker i =>
          exact (Relation.ReflTransGen.single (Step.rootTop (a i))).trans
            (top_reaches_marker G a q (a i) 0 i (Nat.zero_le _) rfl)
      | edge e =>
          exact (Relation.ReflTransGen.single (Step.rootTop (a (selected G q e)))).trans
            (top_reaches_edge G a q (a (selected G q e)) 0 e (Nat.zero_le _) rfl)
  | top b i =>
      cases l with
      | anchor c => change c = b at h; subst c; exact top_reaches_anchor G a q b i
      | marker v => exact top_reaches_marker G a q b i v h.1 h.2
      | edge e => exact top_reaches_edge G a q b i e h.1 h.2
  | selector i =>
      cases l with
      | anchor b => exact False.elim h
      | marker v => change v = i at h; subst v; exact selector_reaches_marker G a q i
      | edge e => exact selector_reaches_edge G a q i e h
  | track i j =>
      cases l with
      | anchor b => exact False.elim h
      | marker v => change v = i at h; subst v; exact track_reaches_marker G a q i j
      | edge e => exact track_reaches_edge G a q i j e h.1 h.2
  | join e =>
      cases l with
      | anchor b => exact False.elim h
      | marker v => exact False.elim h
      | edge f => change f = e at h; subst f; exact .single (Step.joinLeaf e)
  | edge e =>
      cases l with
      | anchor b => exact False.elim h
      | marker v => exact False.elim h
      | edge f => change f = e at h; subst f; exact .refl

/-- The literal graph interpretation used by every subsequent cluster theorem. -/
theorem reaches_iff_desc (v : Vertex n m) (l : Label n m) :
    Reaches G a q v l ↔ Desc G a q v l :=
  ⟨desc_of_reaches G a q, reaches_of_desc G a q⟩

theorem cluster_membership_iff_path (v : Vertex n m) (l : Label n m) :
    l ∈ cluster G a q v ↔ Reaches G a q v l := by
  rw [mem_cluster, reaches_iff_desc]

theorem cluster_nonempty (v : Vertex n m) : (cluster G a q v).Nonempty := by
  cases v with
  | root => exact ⟨.anchor false, by simp [Desc]⟩
  | top b i => exact ⟨.anchor b, by simp [Desc]⟩
  | selector i => exact ⟨.marker i, by simp [Desc]⟩
  | track i j => exact ⟨.marker i, by simp [Desc]⟩
  | join e => exact ⟨.edge e, by simp [Desc]⟩
  | edge e => exact ⟨.edge e, by simp [Desc]⟩

theorem root_cluster : cluster G a q .root = Finset.univ := by
  ext l
  simp [Desc]

/-- Subdividing an arc by a fresh unary vertex introduces no new leaf cluster.
This elementary relation lemma is the local suppression argument in the paper. -/
theorem unary_vertex_same_descendants {W L : Type*} (R : W → W → Prop)
    (leaf : L → W) (u v : W) (huv : R u v)
    (only : ∀ z, R u z → z = v) (notLeaf : ∀ l, u ≠ leaf l) :
    ∀ l, Relation.ReflTransGen R u (leaf l) ↔ Relation.ReflTransGen R v (leaf l) := by
  intro l
  constructor
  · intro h
    rcases h.cases_head with hzero | ⟨w, huw, hwl⟩
    · exact False.elim (notLeaf l hzero)
    · simpa [only w huw] using hwl
  · intro h
    exact (Relation.ReflTransGen.single huv).trans h

end SoftwiredCounting
