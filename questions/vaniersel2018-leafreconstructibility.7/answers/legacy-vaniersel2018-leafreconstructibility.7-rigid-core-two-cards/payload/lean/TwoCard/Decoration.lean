import TwoCard.Full

/-! Simultaneous labelled insertions on distinct literal generator edges.
The isomorphism descent is the already proved `insertionDescend`, not an
assumed extraction or reconstruction map. -/
namespace TwoCard
open scoped BigOperators

/-- Subdivide each selected generator edge once and attach its named leaf. -/
def decorate (C : Graph) (S : Finset ℕ) (a b p : ℕ → ℕ) : Graph where
  vertices := C.vertices ∪ S ∪ S.image p
  arc u v := C.arc u v + ∑ x ∈ S,
    (-edge (a x) (b x) u v + edge (a x) (p x) u v +
      edge (p x) (b x) u v + edge (p x) x u v)

/-- Primitive endpoint and name conditions. In particular, rigidity and
reconstruction of the decorated graphs are not hypotheses. -/
structure DecorationGeometry (C : Graph) (S : Finset ℕ) (a b p : ℕ → ℕ) : Prop where
  insertion : ∀ x ∈ S, EdgeInsertion C (a x) (b x) (p x) x
  parents_injective : ∀ x ∈ S, ∀ y ∈ S, p x=p y → x=y
  parents_labels : ∀ x ∈ S, ∀ y ∈ S, p x≠y
  edges_distinct : ∀ x ∈ S, ∀ y ∈ S, x≠y →
    ({a x,b x} : Finset ℕ) ≠ {a y,b y}

@[simp] theorem decorate_empty (C : Graph) (a b p : ℕ → ℕ) :
    decorate C ∅ a b p=C := by
  apply Graph.ext
  · simp [decorate]
  · intro u v
    simp [decorate]

theorem decorate_insert (C : Graph) (S : Finset ℕ) (a b p : ℕ → ℕ)
    (x : ℕ) (hx : x∉S) :
    decorate C (insert x S) a b p = insertEdge (decorate C S a b p) (a x) (b x) (p x) x := by
  apply Graph.ext
  · ext v
    simp [decorate, insertEdge]
    aesop
  · intro u v
    simp only [decorate, insertEdge, Finset.sum_insert hx]
    ring

theorem decorate_reinsert (C : Graph) (S : Finset ℕ) (a b p : ℕ → ℕ)
    (x : ℕ) (hx : x∈S) :
    decorate C S a b p = insertEdge (decorate C (S.erase x) a b p) (a x) (b x) (p x) x := by
  calc
    decorate C S a b p = decorate C (insert x (S.erase x)) a b p := by
      rw [Finset.insert_erase hx]
    _ = _ := decorate_insert C (S.erase x) a b p x (Finset.notMem_erase x S)

theorem mem_decorate (C : Graph) (S : Finset ℕ) (a b p : ℕ → ℕ) (v : ℕ) :
    v∈(decorate C S a b p).vertices ↔
      v∈C.vertices ∨ v∈S ∨ ∃ x∈S, p x=v := by
  simp [decorate, or_assoc]

theorem core_mem_decorate {C : Graph} {S : Finset ℕ} {a b p : ℕ → ℕ}
    {v : ℕ} (hv : v∈C.vertices) : v∈(decorate C S a b p).vertices :=
  (mem_decorate C S a b p v).mpr (Or.inl hv)

theorem labels_mem_decorate (C : Graph) (S : Finset ℕ) (a b p : ℕ → ℕ) :
    S ⊆ (decorate C S a b p).vertices := by
  intro x hx
  exact (mem_decorate C S a b p x).mpr (Or.inr (Or.inl hx))

theorem DecorationGeometry.restrict {C : Graph} {S T : Finset ℕ} {a b p : ℕ → ℕ}
    (g : DecorationGeometry C S a b p) (h : T⊆S) : DecorationGeometry C T a b p where
  insertion x hx := g.insertion x (h hx)
  parents_injective x hx y hy := g.parents_injective x (h hx) y (h hy)
  parents_labels x hx y hy := g.parents_labels x (h hx) y (h hy)
  edges_distinct x hx y hy := g.edges_distinct x (h hx) y (h hy)

/-- An unmarked original edge retains its exact multiplicity. -/
theorem unmarked_arc {C : Graph} {S : Finset ℕ} {a b p : ℕ → ℕ}
    (g : DecorationGeometry C S a b p) (T : Finset ℕ) (hT : T⊆S)
    (u v : ℕ) (hu : u∈C.vertices) (hv : v∈C.vertices) (huv : u≠v)
    (hmarks : ∀ x∈T, ({u,v} : Finset ℕ) ≠ {a x,b x}) :
    (decorate C T a b p).arc u v=C.arc u v := by
  have hz : ∀ x∈T,
      -edge (a x) (b x) u v + edge (a x) (p x) u v +
        edge (p x) (b x) u v + edge (p x) x u v = 0 := by
    intro x hx
    let gi := g.insertion x (hT hx)
    have hup : u≠p x := fun he => gi.p_fresh (he ▸ hu)
    have hvp : v≠p x := fun he => gi.p_fresh (he ▸ hv)
    have he := edge_off_pair huv gi.ends_ne (hmarks x hx)
    rw [he]
    simp [edge, delta, hup, hvp]
  simp only [decorate, Finset.sum_eq_zero hz, add_zero]

/-- A not-yet-inserted leaf and parent stay fresh in every subdecoration. -/
theorem fresh_in_subdecoration {C : Graph} {S : Finset ℕ} {a b p : ℕ → ℕ}
    (g : DecorationGeometry C S a b p) (T : Finset ℕ) (hT : T⊆S)
    (x : ℕ) (hx : x∈S) (hn : x∉T) :
    p x∉(decorate C T a b p).vertices ∧ x∉(decorate C T a b p).vertices := by
  constructor
  · intro h
    rcases (mem_decorate C T a b p (p x)).mp h with h | h | ⟨y,hy,he⟩
    · exact (g.insertion x hx).p_fresh h
    · exact g.parents_labels x hx (p x) (hT h) rfl
    · have hxy : x=y := g.parents_injective x hx y (hT hy) he.symm
      exact hn (hxy.symm ▸ hy)
  · intro h
    rcases (mem_decorate C T a b p x).mp h with h | h | ⟨y,hy,he⟩
    · exact (g.insertion x hx).x_fresh h
    · exact hn h
    · exact g.parents_labels y (hT hy) x hx he

theorem remaining_insertion {C : Graph} {S : Finset ℕ} {a b p : ℕ → ℕ}
    (g : DecorationGeometry C S a b p) (T : Finset ℕ) (hT : T⊆S)
    (x : ℕ) (hx : x∈S) (hn : x∉T) :
    EdgeInsertion (decorate C T a b p) (a x) (b x) (p x) x := by
  let gi := g.insertion x hx
  have hf := fresh_in_subdecoration g T hT x hx hn
  refine ⟨core_mem_decorate gi.a_mem, core_mem_decorate gi.b_mem, ?_,
    gi.ends_ne, hf.1, hf.2, gi.px_ne⟩
  rw [unmarked_arc g T hT (a x) (b x) gi.a_mem gi.b_mem gi.ends_ne]
  · exact gi.edge_present
  · intro y hy
    exact g.edges_distinct x hx y (hT hy) (fun he => hn (he.symm ▸ hy))

/-- Every literal isomorphism descends to the old graph and fixes the new
parent. Hence insertion of a fixed labelled leaf preserves rigidity. -/
theorem insertion_rigid {X : Finset ℕ} {C : Graph} {a b p x : ℕ}
    (hc : Supported C) (hr : Rigid X C) (g : EdgeInsertion C a b p x) :
    Rigid (insert x X) (insertEdge C a b p x) := by
  intro f v hv
  rcases Finset.mem_union.mp hv with hv | hv
  · exact hr (insertionDescend hc hc g g f) v hv
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact insertion_parent_map hc hc g g f
    · exact f.fix x (by simp)

theorem decoration_simple {C : Graph} {S : Finset ℕ} {a b p : ℕ → ℕ}
    (hc : Simple C) (g : DecorationGeometry C S a b p) :
    ∀ T : Finset ℕ, T⊆S → Simple (decorate C T a b p) := by
  intro T
  induction T using Finset.induction_on with
  | empty => intro hT; simpa using hc
  | @insert x T hn ih =>
      intro hT
      have hs : T⊆S := fun y hy => hT (Finset.mem_insert_of_mem hy)
      have hx : x∈S := hT (Finset.mem_insert_self x T)
      rw [decorate_insert C T a b p x hn]
      exact insertion_simple (ih hs) (remaining_insertion g T hs x hx hn)

/-- Asymmetry of the original generator forces rigidity of every decorated
subcore. Nothing about automorphisms of the subcore is assumed. -/
theorem decoration_rigid {C : Graph} {S : Finset ℕ} {a b p : ℕ → ℕ}
    (hc : Simple C) (hr : Rigid ∅ C) (g : DecorationGeometry C S a b p) :
    ∀ T : Finset ℕ, T⊆S → Rigid T (decorate C T a b p) := by
  intro T
  induction T using Finset.induction_on with
  | empty => intro hT; simpa using hr
  | @insert x T hn ih =>
      intro hT
      have hs : T⊆S := fun y hy => hT (Finset.mem_insert_of_mem hy)
      have hx : x∈S := hT (Finset.mem_insert_self x T)
      rw [decorate_insert C T a b p x hn]
      exact insertion_rigid (decoration_simple hc g T hs).1 (ih hs)
        (remaining_insertion g T hs x hx hn)

/-- The card of a selected leaf is the literal decoration with that leaf
removed. This constructs the primitive neighbourhood/deletion witness. -/
def decorationDeletion {C : Graph} {S : Finset ℕ} {a b p : ℕ → ℕ}
    (hc : Simple C) (g : DecorationGeometry C S a b p) (x : ℕ) (hx : x∈S) :
    LeafDeletion (decorate C S a b p) x (decorate C (S.erase x) a b p) := by
  rw [decorate_reinsert C S a b p x hx]
  exact insertionDeletion (decoration_simple hc g (S.erase x) (Finset.erase_subset x S)).1
    (remaining_insertion g (S.erase x) (Finset.erase_subset x S) x hx (Finset.notMem_erase x S))

end TwoCard
