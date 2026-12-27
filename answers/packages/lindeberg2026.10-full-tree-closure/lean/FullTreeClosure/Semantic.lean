module

public import FullTreeClosure.Shallow
public import FullTreeClosure.Cover

set_option autoImplicit false

@[expose] public section

namespace FullTreeClosureDraft.Proof
open Finset Relation

variable {X : Type*} [DecidableEq X] [Fintype X] {P : Profile X}

variable {A : Finset (Comparison X)} {p q : Label X} {x : X}

lemma pred_mem : x ∈ predecessorSet A p ↔ Seen (Plus A) x p := by
  classical
  simp [predecessorSet]

lemma plus_ends (h : Supported A p) : p.val ⊆ predecessorSet A p :=
  fun _ hx => pred_mem.mpr (seen_self h hx)

lemma plus_closed (hp : Supported A p) (k : p.val ⊆ predecessorSet A q) :
    predecessorSet A p ⊆ predecessorSet A q :=
  fun _ hx => pred_mem.mpr (seen_push (pred_mem.mp hx)
    (plus_cross hp (fun _ hy => pred_mem.mp (k hy))))

lemma plus_fixed (h : Realizable A) (x : X) : predecessorSet A (diagonal x) = {x} := by
  obtain ⟨_,_,G,g⟩ := h
  apply Subset.antisymm _ (plus_ends (diag_support _ _))
  intro y hy
  obtain ⟨_,e,t⟩ := pred_mem.mp hy
  exact mem_singleton.mpr (leaf_point (below_ancestor (plus_sound g e)
    (leaf_least G _) y t)).symm

noncomputable def closureProfile (h : Realizable A) : Profile X where
  used := Supported A
  span := predecessorSet A
  leaves := diag_support A
  fixed := plus_fixed h
  ends _ := plus_ends
  closed _ _ hp _ := plus_closed hp

lemma generated_profile (h : Realizable A) : (closureProfile h).rel = Plus A := by
  funext p q
  apply propext
  constructor
  · intro k
    exact plus_cross k.1 (fun _ hx => pred_mem.mp (k.2.2 hx))
  intro g
  exact ⟨(plus_support g).1,(plus_support g).2,fun _ hx => pred_mem.mpr ⟨p,g,hx⟩⟩

omit [Fintype X] in
lemma faithful_plus (h : Realizable A) : Faithful (Plus A) A := by
  obtain ⟨_,_,_,g⟩ := h
  exact plus_faithful g

variable [Nonempty X]

/-- `lem:semantic` The classical closure agrees with saturation on realizable inputs. -/
theorem classical_iff_plus (A : Finset (Comparison X)) (h : Realizable A)
    (p q : Label X) : ClassicalClosure A p q ↔ Plus A p q := by
  constructor
  · intro k
    obtain ⟨_,f,G,_,_,e⟩ := profile_network (closureProfile h)
    rw [generated_profile] at e
    have g : G.Realizes A := from_faithful (by rw [e];exact faithful_plus h)
    rw [←e]
    exact k _ f G g
  intro k _ _ _ g
  exact plus_sound g k

/-- `lem:semantic` A set of constraints generates the full order precisely when
it has that plus closure and respects the strict comparisons of each raw component. -/
theorem represents_iff (F : OrderOf X) (A : Finset (Comparison X)) (hf : NetworkOrder F) :
    Represents F A ↔ Generates F A := by
  constructor
  · rintro ⟨_,h,k⟩
    have s : Same F A := fun p q => (classical_iff_plus A h p q).symm.trans (k p q)
    exact ⟨fun p q e => ⟨same_restricted s _ _ e,
      ((faithful_plus h p q e).2.trans (s q p))⟩,s⟩
  rintro ⟨t,s⟩
  obtain ⟨_,f,G,_,_,e⟩ := hf
  have g : Realizable A := ⟨_,f,G,from_faithful (by rw [e];exact t)⟩
  exact ⟨same_restricted s,g,fun p q => (classical_iff_plus A g p q).trans (s _ _)⟩

lemma minimum_of_optimum {F : OrderOf X} (hf : NetworkOrder F) {n : ℕ}
    (h : Optimum F n) : Minimum F n := by
  obtain ⟨lo,A,t,k⟩ := h
  exact ⟨fun B b => lo B ((represents_iff F B hf).mp b).2,A,
    (represents_iff F A hf).mpr t,k⟩

omit [DecidableEq X] [Fintype X] [Nonempty X] in
lemma rooted_of_shallow {F : OrderOf X} (h : ShallowOrder F) : NetworkOrder F := by
  obtain ⟨V,f,G,r,n,_,e⟩ := h
  exact ⟨V,f,G,r,n,e⟩

/-- `thm:hard` The threshold equivalence uses the intersection over realizing DAGs. -/
theorem full_cubic {V : Type*} [DecidableEq V] [Fintype V] [Nonempty V]
    (G : Cubic V) (k : ℕ) :
    ShallowOrder G.order ∧ ((∃ B, G.Cover B ∧ B.card ≤ k) ↔
    ∃ A, Represents G.order A ∧ A.card ≤ 4 * Fintype.card V + k) := by
  have h : ShallowOrder G.order := circuit_shallow G.circuit
  refine ⟨h,?_⟩
  simp only [represents_iff G.order _ (rooted_of_shallow h),cubic_reduction]

end FullTreeClosureDraft.Proof
