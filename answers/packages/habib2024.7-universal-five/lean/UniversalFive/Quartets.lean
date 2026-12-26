module
public import UniversalFive.Defs
@[expose] public noncomputable section
namespace UniversalFive
open scoped Classical
open Finset

variable {n : ℕ} {T : Profile n} {a b c d x y z : Fin n}

theorem binary.dist (h : binary T) (q : T a b c d) : distinct a b c d := h.1 _ _ _ _ q
theorem binary.left (h : binary T) (q : T a b c d) : T b a c d := (h.2.1 _ _ _ _).mp q
theorem binary.swap (h : binary T) (q : T a b c d) : T c d a b := (h.2.2.1 _ _ _ _).mp q
theorem binary.right (h : binary T) (q : T a b c d) : T a b d c :=
  h.swap (h.left (h.swap q))

theorem binary.resolve (h : binary T) (q : distinct a b c d) :
    T a b c d ∨ T a c b d ∨ T a d b c := h.2.2.2.1 _ _ _ _ q

theorem binary.thin (h : binary T) (q : T a b c d) : ¬T a c b d :=
  (h.2.2.2.2.1 _ _ _ _ q).1

theorem binary.sat (h : binary T) (q : T a b c d) (xa : x ≠ a) (xb : x ≠ b)
    (xc : x ≠ c) (xd : x ≠ d) : T a x c d ∨ T a b c x :=
  h.2.2.2.2.2 _ _ _ _ _ q xa xb xc xd

theorem binary.transitive (h : binary T) (q : T a b c d) (u : T a x c d)
    (ne : b ≠ x) : T b x c d := by
  have qa := h.dist q
  have ua := h.dist u
  unfold distinct at qa ua
  rcases h.sat (h.left q) (x := x) ne.symm (by tauto) (by tauto) (by tauto) with e|e
  · exact e
  rcases h.sat (h.left u) (x := b) ne (by tauto) (by tauto) (by tauto) with f|f
  · exact h.left f
  exact (h.thin (h.right (h.left e)) (h.right (h.left f))).elim

theorem binary.slide (h : binary T) (q : T a b c d) (u : T c x a d) (ne : b ≠ x) :
    T a b x d := by
  have qa := h.dist q
  have ua := h.dist u
  unfold distinct at qa ua
  rcases h.sat (h.right q) (x := x) (by tauto) ne.symm (by tauto) (by tauto) with e|e
  · exact (h.thin (h.left u) (h.right (h.left e))).elim
  exact h.right e

def Cluster (T : Profile n) (X : Finset (Fin n)) :=
  ∀ ⦃a b c d⦄, a ∈ X → b ∈ X → c ∉ X → d ∉ X → a ≠ b → c ≠ d → T a b c d

def Clade (T : Profile n) (r : Fin n) (X : Finset (Fin n)) :=
  r ∉ X ∧ ∀ ⦃a b c⦄, a ∈ X → b ∈ X → c ∉ X → a ≠ b → c ≠ r → T a b c r

variable {r : Fin n} {X : Finset (Fin n)}

theorem Clade.cluster (u : Clade T r X) (h : binary T) : Cluster T X := by
  intro a b c d ha hb hc hd ne neq
  by_cases e : d = r
  · subst d; exact u.2 ha hb hc ne neq
  by_cases f : c = r
  · subst c; exact h.right (u.2 ha hb hd ne e)
  exact h.swap (h.transitive (h.left (h.swap (u.2 ha hb hc ne f)))
    (h.left (h.swap (u.2 ha hb hd ne e))) neq)

def side (T : Profile n) (X : Finset (Fin n)) (r a b : Fin n) :=
  X.filter fun i => i = a ∨ T a i b r

theorem side_base (ha : a ∈ X) (T : Profile n) (r b : Fin n) : a ∈ side T X r a b :=
  mem_filter.mpr ⟨ha, Or.inl rfl⟩

theorem separate (h : binary T) (ha : a ∈ X) (hb : b ∈ X) (hr : r ∉ X)
    (ne : a ≠ b) (sep : ∀ c ∈ X, ¬T a b c r) (i : Fin n) (hi : i ∈ X) :
    i ∈ side T X r a b ↔ i ∉ side T X r b a := by
  simp only [side,mem_filter,hi,true_and]
  by_cases e : i = a
  · subst i
    have nq : ¬T b a a r := fun t => (h.dist t).2.2.2.1 rfl
    tauto
  by_cases f : i = b
  · subst i
    have nq : ¬T a b b r := fun t => (h.dist t).2.2.2.1 rfl
    tauto
  have w : T a i b r ∨ T b i a r := by
    rcases h.resolve (show distinct a b i r by unfold distinct; grind) with q|q|q
    · exact (sep i hi q).elim
    · exact Or.inl q
    · exact Or.inr (h.swap q)
  have u : T a i b r → ¬T b i a r := fun q t => h.thin (h.left q) (h.left t)
  tauto

theorem side_clade (h : binary T) (hx : Clade T r X)
    (ha : a ∈ X) (hb : b ∈ X) (ne : a ≠ b) (sep : ∀ c ∈ X, ¬T a b c r) :
    Clade T r (side T X r a b) := by
  have sub : side T X r a b ⊆ X := filter_subset _ _
  refine ⟨fun hr => hx.1 (sub hr),?_⟩
  intro i j k hi hj hk ij kr
  by_cases kin : k ∈ X
  · have ko := (not_iff_not.mpr (separate h ha hb hx.1 ne sep k kin)).mp hk
    have kb := (mem_filter.mp (not_not.mp ko)).2
    have rel {v} (hv : v ∈ side T X r a b) (nv : v ≠ a) : T a v k r := by
      have q := (mem_filter.mp hv).2.resolve_left nv
      rcases kb with e|t
      · rwa [e]
      exact h.slide q t (by rintro rfl; contradiction)
    by_cases x : i = a
    · subst i; exact rel hj ij.symm
    by_cases y : j = a
    · subst j; exact h.left (rel hi ij)
    exact h.transitive (rel hi x) (rel hj y) ij
  · exact hx.2 (sub hi) (sub hj) kin ij kr

theorem farthest (h : binary T) (r : Fin n) (ha : a ∈ X)
    (card : 1 < X.card) : ∃ b ∈ X, a ≠ b ∧ ∀ c ∈ X, ¬T a b c r := by
  have pos : (X.erase a).Nonempty := by
    rw [← card_pos,card_erase_of_mem ha]; omega
  obtain ⟨b,hb,best⟩ := exists_max_image (X.erase a) (fun b => (side T X r a b).card) pos
  obtain ⟨ne,hb⟩ := mem_erase.mp hb
  refine ⟨b,hb,ne.symm,?_⟩
  intro c hc q
  have d := h.dist q
  unfold distinct at d
  have sub : side T X r a b ⊂ side T X r a c := by
    constructor
    · intro i hi
      obtain ⟨v,e|e⟩ := mem_filter.mp hi
      · exact mem_filter.mpr ⟨v,Or.inl e⟩
      have e' := h.dist e
      unfold distinct at e'
      have nc : c ≠ i := by
        rintro rfl
        exact h.thin q e
      rcases h.sat (h.right e) (x := c) (by tauto) nc (by tauto) (by tauto) with u|u
      · exact (h.thin q (h.right u)).elim
      exact mem_filter.mpr ⟨v,Or.inr (h.right u)⟩
    · intro box
      have u := ((mem_filter.mp (box (mem_filter.mpr ⟨hb,Or.inr q⟩))).2).resolve_left ne
      exact (h.dist u).2.2.2.1 rfl
  exact (not_lt_of_ge (best c (mem_erase.mpr ⟨by tauto,hc⟩))) (card_lt_card sub)

theorem divide (h : binary T) (hx : Clade T r X) (card : 1 < X.card) :
    ∃ A B, Clade T r A ∧ Clade T r B ∧ A.Nonempty ∧ B.Nonempty ∧
      Disjoint A B ∧ X = A ∪ B := by
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < X.card)
  obtain ⟨b,hb,ne,sep⟩ := farthest h r ha card
  refine ⟨_,_,side_clade h hx ha hb ne sep,
    side_clade h hx hb ha ne.symm (fun c hc q => sep c hc (h.left q)),
    ⟨a,side_base ha _ _ _⟩,⟨b,side_base hb _ _ _⟩,?_,?_⟩
  · exact disjoint_left.mpr fun i hi =>
      (separate h ha hb hx.1 ne sep i (mem_filter.mp hi).1).mp hi
  · ext i
    rw [mem_union]
    by_cases e : i ∈ X
    · have v := separate h ha hb hx.1 ne sep i e
      tauto
    simp [side,e]

end UniversalFive
