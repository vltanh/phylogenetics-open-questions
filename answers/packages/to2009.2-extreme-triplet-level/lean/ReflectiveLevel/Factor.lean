module

public import ReflectiveLevel.Uniform
public import ReflectiveLevel.Assembly
public import ReflectiveLevel.Universal

set_option autoImplicit false

@[expose] public section

namespace ReflectiveLevel

open Finset Relation

variable {V X Y : Type} {E F R S : V → V → Prop} {a b c x y z u v w ρ : V}
    {L : X → V} {T : Profile X} {k r s : ℕ} {N : Network X s}
variable {H : Hierarchy X} {A B C : Finset X} {i j l : Fin (H.arity A)}
variable {e : Bool}

lemma pull_wf (wf : WellFormed T) (f : Y → X) : WellFormed (Pull T f) := by
  refine ⟨fun _ _ _ => wf.1 _ _ _,?_⟩
  intro i j l t
  have h := wf.2 _ _ _ t
  exact ⟨fun e => h.1 (congrArg f e),fun e => h.2.1 (congrArg f e),fun e => h.2.2 (congrArg f e)⟩

abbrev view (T : Profile X) (A : Finset X) := Pull T (@Subtype.val X (· ∈ A))

namespace Node
variable (n : Node T H A)
include n

noncomputable def idx (x : ↥A) := (n.cover x.property).choose

lemma idx_mem (x : ↥A) : x.val ∈ H.child A (n.idx x) := (n.cover x.property).choose_spec

lemma onto : Function.Surjective n.idx := by
  intro i
  let x : ↥A := ⟨n.rep i,(n.child i).2.1.1 (n.mem i)⟩
  exact ⟨x,n.unique (n.idx_mem x) (n.mem i)⟩

lemma cross (uniform : UniformQuotients T H) :
    Across (view T A) (Quotient T H A) n.idx := by
  intro x y z dt diff
  have wx := n.idx_mem x
  have wy := n.idx_mem y
  have wz := n.idx_mem z
  have val : DistinctTriple x.val y.val z.val := by
    exact ⟨fun t => dt.1 (Subtype.ext t),fun t => dt.2.1 (Subtype.ext t),
      fun t => dt.2.2 (Subtype.ext t)⟩
  by_cases xy : n.idx x = n.idx y
  · have in_y : y.val ∈ H.child A (n.idx x) := xy.symm ▸ wy
    have out_z : z.val ∉ H.child A (n.idx x) := fun t => diff ⟨xy,n.unique t wz⟩
    have p := (n.child _).2.2.1 _ _ _ wx in_y out_z
    exact ⟨fun _ => .inl xy,fun _ => (n.dense _ _ _ val).resolve_right
      (fun t => t.elim p.1 p.2)⟩
  by_cases xz : n.idx x = n.idx z
  · have in_z : z.val ∈ H.child A (n.idx x) := xz.symm ▸ wz
    have out_y : y.val ∉ H.child A (n.idx x) := fun t => xy (n.unique t wy)
    have p := (n.child _).2.2.1 _ _ _ wx in_z out_y
    exact ⟨fun t => (p.1 t).elim,fun t => (t.elim xy (fun q => q.1.2.1 xz)).elim⟩
  by_cases yz : n.idx y = n.idx z
  · have in_z : z.val ∈ H.child A (n.idx y) := yz.symm ▸ wz
    have out_x : x.val ∉ H.child A (n.idx y) := fun t => xy (n.unique wx t)
    have p := (n.child _).2.2.1 _ _ _ wy in_z out_x
    exact ⟨fun t => (p.1 ((n.wf.1 _ _ _).mp t)).elim,
      fun t => (t.elim xy (fun q => q.1.2.2 yz)).elim⟩
  exact (uniform _ n.sn n.big _ _ _ ⟨xy,xz,yz⟩ _ wx _ wy _ wz).symm.trans
    (or_iff_right xy).symm

lemma piece [Fintype X] (i) (h : Goal e (view T (H.child A i)) k) :
    Goal e (view (view T A) (fiber n.idx i)) k := by
  have : Nonempty ↥(fiber n.idx i) := by
    obtain ⟨x,t⟩ := n.onto i
    exact ⟨x,mem_fiber.mpr t⟩
  have member {x : ↥A} (q : n.idx x = i) : x.val ∈ H.child A i := by
    rw [← q];exact n.idx_mem x
  let f : ↥(fiber n.idx i) → ↥(H.child A i) :=
    fun x => ⟨x.val.val,member (mem_fiber.mp x.property)⟩
  exact h.pull (f:=f) (fun _ _ t => Subtype.ext (Subtype.ext (congrArg (fun b : ↥(H.child A i) => b.val) t)))

end Node

lemma factor_upper [Fintype X] [Nonempty X] (wf : WellFormed T) (dense : Dense T)
    (valid : ValidHierarchy T H) (uniform : UniformQuotients T H)
    (pieces : ∀ A, SNSet T A → 2 ≤ A.card → Goal e (Quotient T H A) k) :
    Goal e T k := by
  have within (A : Finset X) (ne : A.Nonempty) (sn : SNSet T A) : Goal e (view T A) k := by
    induction eq : A.card using Nat.strong_induction_on generalizing A with
    | ind m ih =>
      have : Nonempty ↥A := ne.to_subtype
      have w : WellFormed (view T A) := pull_wf wf _
      by_cases big : 2 ≤ A.card
      · have n : Node T H A := ⟨wf,dense,valid,sn,big⟩
        refine assemble w n.onto (n.cross uniform) (pieces A sn big) (fun i => n.piece i ?_)
        have h := n.child i
        exact ih _ ((card_lt_card h.2.1).trans_eq eq) _ h.1 h.2.2.1 rfl
      exact Goal.of_reflect (subsingleton_reflect w (by rw [Fintype.card_coe];omega) k)
  let f : X → ↥(univ : Finset X) := fun x => ⟨x,mem_univ x⟩
  exact (within univ univ_nonempty (sn_univ T)).pull (f:=f) (fun _ _ t => congrArg Subtype.val t)

lemma factor_lower (wf : WellFormed T) (dense : Dense T) (valid : ValidHierarchy T H)
    (uniform : UniformQuotients T H) (h : Goal e T k) :
    ∀ A, SNSet T A → 2 ≤ A.card → Goal e (Quotient T H A) k := by
  intro A sn big
  have n : Node T H A := ⟨wf,dense,valid,sn,big⟩
  have := n.nonempty
  rw [n.quotient_eq uniform]
  exact h.pull n.injective

lemma factor_exact [Fintype X] (wf : WellFormed T) (dense : Dense T)
    (valid : ValidHierarchy T H) (uniform : UniformQuotients T H) :
    Goal e T k ↔ Nonempty X ∧ ∀ A, SNSet T A → 2 ≤ A.card → Goal e (Quotient T H A) k := by
  constructor
  · intro h
    refine ⟨?_,factor_lower wf dense valid uniform h⟩
    obtain ⟨_,_,b,_⟩ := h
    exact b.nonempty
  rintro ⟨_,h⟩
  exact factor_upper wf dense valid uniform h

theorem factor_with_nonempty {X : Type} [Fintype X] (T : Profile X)
    (wf : WellFormed T) (dense : Dense T) (H : Hierarchy X)
    (canonical : ValidHierarchy T H) (uniform : UniformQuotients T H) (k : ℕ) :
    ConsistentCap T k ↔ Nonempty X ∧
      ∀ A, SNSet T A → 2 ≤ A.card → ConsistentCap (Quotient T H A) k := by
  simpa only [Goal.consistent] using
    (factor_exact (e:=false) (k:=k) wf dense canonical uniform)

theorem factor_reflection {X : Type} [Fintype X] (T : Profile X)
    (wf : WellFormed T) (dense : Dense T) (H : Hierarchy X)
    (canonical : ValidHierarchy T H) (uniform : UniformQuotients T H) (k : ℕ) :
    ReflectCap T k ↔ Nonempty X ∧
      ∀ A, SNSet T A → 2 ≤ A.card → ReflectCap (Quotient T H A) k := by
  simpa only [Goal.reflect] using (factor_exact (e:=true) (k:=k) wf dense canonical uniform)

theorem empty_taxon_counterexample (k : ℕ) :
    ∃ (T : Profile Empty) (H : Hierarchy Empty),
      WellFormed T ∧ Dense T ∧ ValidHierarchy T H ∧ UniformQuotients T H ∧
      ¬ ConsistentCap T k ∧
      ∀ A, SNSet T A → 2 ≤ A.card → ConsistentCap (Quotient T H A) k := by
  let T : Profile Empty := fun _ _ _ => False
  obtain ⟨H,h⟩ := hierarchy_exists T
  have small (A : Finset Empty) : ¬ 2 ≤ A.card := by
    have eq : A = ∅ := eq_empty_of_forall_notMem fun a => nomatch a
    rw [eq,card_empty];decide
  refine ⟨T,H,⟨fun x => x.elim,fun x => x.elim⟩,fun x => x.elim,h,
    fun A _ big => (small A big).elim,?_,fun A _ big => (small A big).elim⟩
  rintro ⟨_,_,b,_⟩
  exact b.nonempty.elim fun a => nomatch a

end ReflectiveLevel
