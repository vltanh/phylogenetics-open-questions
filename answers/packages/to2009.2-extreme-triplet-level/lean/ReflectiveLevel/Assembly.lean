module

public import ReflectiveLevel.Contract

set_option autoImplicit false

@[expose] public section

namespace ReflectiveLevel

open Finset Relation

variable {V X Y : Type} {E F R S : V → V → Prop} {a b c x y z u v w ρ : V}
    {L : X → V} {T : Profile X} {k r s : ℕ} {N : Network X s}
variable {f : X → Y} {Q : Profile Y} {e : Bool} {U : Finset Y} {i : Y}

noncomputable def fiber [Fintype X] (f : X → Y) (i : Y) := region (fun x => f x = i)

@[simp] lemma mem_fiber [Fintype X] {a} : a ∈ fiber f i ↔ f a = i := mem_region

structure Stage (e : Bool) (T : Profile X) (k : ℕ) (f : X → Y) (U : Finset Y)
    [Fintype V] (E : V → V → Prop) (ρ : V) (L : X → V) : Prop extends Ports E ρ L where
  c : Cap E k
  fibers : ∀ a b, L a = L b ↔ a = b ∨ f a = f b ∧ f a ∉ U
  fit : ∀ a b c, DistinctTriple a b c → (f a = f b → f a = f c → f a ∈ U) →
    Covers e (T a b c) (Shown E L a b c)

lemma initial_stage (cross : Across T Q f) {s} {N : Network Y s} (b : Binary N)
    (h : LevelAtMost N k) (t : Fits e Q (Displays N)) :
    Stage e T k f ∅ N.Arc N.root (N.label ∘ f) := by
  have g := graph b
  rw [display_eq b] at t
  refine ⟨⟨g.toFrame,fun _ => g.route _,fun _ => g.leaf _,fun _ => g.tip _⟩,
    (cap_iff b).mpr h,?_,?_⟩
  · intro i j
    simp only [Function.comp_apply,g.inj.eq_iff,notMem_empty,not_false_eq_true,and_true]
    exact ⟨Or.inr,fun h => h.elim (congrArg f) id⟩
  intro i j l dt diff
  exact cross.ports g t dt (fun h => notMem_empty _ (diff h.1 h.2))

lemma Stage.socket [Fintype X] [Fintype V] (p : Stage e T k f U E ρ L)
    {a} (ai : f a = i) (ni : i ∉ U) : Socket E L (L a) (fiber f i) := by
  refine ⟨p.leaf a,?_⟩
  intro b
  rw [p.fibers,mem_fiber,ai]
  exact ⟨fun q => q.elim (fun r => r.symm ▸ ai) And.left,fun q => .inr ⟨q,q.symm ▸ ni⟩⟩

lemma Stage.step [Fintype X] [DecidableEq Y] [Fintype V] (p : Stage e T k f U E ρ L)
    {a} (ai : f a = i) (ni : i ∉ U)
    {s} {N : Network ↥(fiber f i) s} (b : Binary N)
    (h : LevelAtMost N k) (t : Fits e (Pull T Subtype.val) (Displays N)) :
    Stage e T k f (insert i U) (Connect E N.Arc (L a) N.root)
      (Sum.inl ρ) (attach L N.label) := by
  have port := p.socket ai ni
  have d := graph b
  rw [display_eq b] at t
  refine ⟨attach_ports p.toPorts d port (p.route a),
    cap_connect d.toFrame p.c ((cap_iff b).mpr h),?_,?_⟩
  · intro u v
    constructor
    · intro q
      rcases attach_inj d q with eq|⟨nu,_,x⟩
      · exact .inl eq
      rcases (p.fibers _ _).mp x with eq|⟨r,z⟩
      · exact .inl eq
      exact .inr ⟨r,fun e => (mem_insert.mp e).elim (fun m => nu (mem_fiber.mpr m)) z⟩
    rintro (rfl|⟨r,z⟩)
    · rfl
    have nu : u ∉ fiber f i := fun x => z (mem_insert.mpr (.inl (mem_fiber.mp x)))
    have nv : v ∉ fiber f i := fun x => nu (mem_fiber.mpr (r.trans (mem_fiber.mp x)))
    rw [attach_left nu,attach_left nv]
    exact congrArg Sum.inl ((p.fibers _ _).mpr (.inr ⟨r,fun x => z (mem_insert.mpr (.inr x))⟩))
  intro u v w dt ok
  by_cases inside : u ∈ fiber f i ∧ v ∈ fiber f i ∧ w ∈ fiber f i
  · obtain ⟨fu,fv,fw⟩ := inside
    rw [attach_internal d fu fv fw]
    exact t ⟨u,fu⟩ ⟨v,fv⟩ ⟨w,fw⟩
  rw [attach_external d port inside]
  refine p.fit u v w dt ?_
  intro x y
  rcases mem_insert.mp (ok x y) with eq|done
  · exact (inside ⟨mem_fiber.mpr eq,mem_fiber.mpr (x.symm.trans eq),
      mem_fiber.mpr (y.symm.trans eq)⟩).elim
  exact done

lemma assemble [Fintype X] [Fintype Y] [Nonempty X] (wf : WellFormed T)
    (surj : Function.Surjective f) (cross : Across T Q f) (base : Goal e Q k)
    (children : ∀ i : Y, Goal e (Pull T (@Subtype.val X (· ∈ fiber f i))) k) :
    Goal e T k := by
  classical
  have partials : ∀ U : Finset Y, ∃ (V : Type) (_ : Fintype V), ∃ E ρ L,
      Stage e T k f U (V:=V) E ρ L := by
    intro U
    induction U using Finset.induction_on with
    | empty =>
      obtain ⟨s,N,b,h,t⟩ := base
      exact ⟨_,inferInstance,_,_,_,initial_stage cross b h t⟩
    | @insert i U ni ih =>
      obtain ⟨V,_,E,ρ,L,p⟩ := ih
      obtain ⟨a,ai⟩ := surj i
      obtain ⟨s,N,b,h,t⟩ := children i
      exact ⟨_,inferInstance,_,_,_,p.step ai ni b h t⟩
  obtain ⟨V,_,E,ρ,L,p⟩ := partials univ
  have g : Real E ρ L := by
    refine ⟨p.toFrame,p.route,p.leaf,p.tip,?_⟩
    exact fun a b h => ((p.fibers _ _).mp h).resolve_right (fun t => t.2 (mem_univ _))
  apply Goal.of_real g p.c
  intro a b c
  by_cases dt : DistinctTriple a b c
  · exact p.fit _ _ _ dt (fun _ _ => mem_univ _)
  exact ⟨fun h => (dt (wf.2 _ _ _ h)).elim,fun _ t => (dt t.1).elim⟩

end ReflectiveLevel
