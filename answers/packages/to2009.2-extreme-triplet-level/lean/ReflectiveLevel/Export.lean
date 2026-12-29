module

public import ReflectiveLevel.Index
public import ReflectiveLevel.Slim
public import ReflectiveLevel.Blocks
public import ReflectiveLevel.Display

set_option autoImplicit false

@[expose] public section

namespace ReflectiveLevel

open Finset Relation

variable {V X Y : Type} {E F R S : V → V → Prop} {a b c x y z u v w ρ : V}
    {L : X → V} {T : Profile X} {k r s : ℕ} {N : Network X s}
variable {f : Fin s → V}

lemma indexing [Fintype V] (g : Real E ρ L) :
    ∃ d, ∃ N : Network X d, ∃ f : Fin d → V, ModelMap E ρ N.Arc f ∧
      f N.root = ρ ∧ ∀ i, f (N.label i) = L i := by
  classical
  let A := {v // v ∈ live E ρ}
  let h := (Fintype.equivFin A).symm
  let d := Fintype.card A
  let f (w : Fin d) := (h w).val
  have full (v : V) : Path E ρ v ↔ ∃ w, f w = v := by
    constructor
    · intro p
      let z : A := ⟨v,mem_region.mpr p⟩
      exact ⟨h.symm z,by simp [f,z]⟩
    rintro ⟨w,rfl⟩
    exact mem_region.mp (h w).property
  obtain ⟨root,r⟩ := (full ρ).mp .refl
  choose label tag using fun i => (full _).mp (g.route i)
  let net : Network X d := ⟨root,label,region fun z => E (f z.1) (f z.2)⟩
  exact ⟨d,net,f,⟨fun _ _ e => h.injective (Subtype.ext e),full,fun _ _ => mem_region⟩,r,tag⟩

lemma zero_region [Fintype V] {P : V → Prop} (h : ∀ v, ¬ P v) :
    (region P).card = 0 := by
  exact card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun _ t => h _ (mem_region.mp t))

lemma binary_index [Fintype V] (g : Real E ρ L) (sm : Slim E ρ L)
    (m : ModelMap E ρ N.Arc f) (root : f N.root = ρ) (h : ∀ i, f (N.label i) = L i) :
    Binary N := by
  have paths (v : Fin s) := (m.full _).mpr ⟨v,rfl⟩
  have leaf {v} (d : Drop E (f v)) : (region (E (f v))).card = 0 ∧ One (Inp E (f v)) := by
    obtain ⟨i,t⟩ := sm _ (paths v) d
    rw [← t]
    exact ⟨zero_region (g.leaf i),g.tip i⟩
  refine ⟨fun i j e => g.inj ((h i).symm.trans ((congrArg f e).trans (h j))),?_,?_,?_,?_⟩
  · intro v
    rw [outdeg_pred,m.out_card g.toFrame]
    constructor
    · intro zero
      have none : ∀ x, ¬ E (f v) x := fun x e =>
        notMem_empty _ ((card_eq_zero.mp zero) ▸ mem_region.mpr e)
      obtain ⟨i,eq⟩ := sm _ (paths v)
        ⟨fun _ _ e => (none _ e).elim,fun _ e => (none _ e).elim⟩
      exact ⟨i,m.inj ((h _).trans eq)⟩
    rintro ⟨i,rfl⟩
    rw [h i]
    exact zero_region (g.leaf i)
  · intro v
    apply m.lift g.toFrame
    rw [root]
    exact paths v
  · intro v p
    apply g.dag (f v)
    exact TransGen.lift (p:=E) f (fun a b e => (m.arc a b).mp e) _ _ p
  split
  · trivial
  next ne =>
    have no : ∀ w, ¬ Inp E (f N.root) w := by
      rw [root]
      exact fun _ e => no_root g.toFrame e
    rw [indeg_pred,outdeg_pred,m.in_card g.toFrame,m.out_card g.toFrame]
    refine ⟨zero_region no,card_of_two (g.pout _) ?_,?_⟩
    · intro p
      have small := (leaf (v:=N.root) ⟨p,fun _ _ _ _ e => (no _ e).elim⟩).1
      have one : Fintype.card (Fin s) = 1 := by
        refine Fintype.card_eq_one_iff.mpr ⟨N.root,?_⟩
        intro y
        have ay := paths y
        rw [← root] at ay
        rcases ay.cases_head with eq|⟨z,e,_⟩
        · exact m.inj eq.symm
        exact (notMem_empty _ ((card_eq_zero.mp small) ▸ mem_region.mpr e)).elim
      exact ne (by simpa using one)
    intro v vr
    rw [indeg_pred,outdeg_pred,m.in_card g.toFrame,m.out_card g.toFrame]
    rcases (paths v).cases_tail with eq|⟨w,_,e⟩
    · exact (vr (m.inj (eq.trans root.symm))).elim
    by_cases d : Drop E (f v)
    · exact .inl ⟨singleton_count (leaf d).2 (show Inp E (f v) w from e),.inl (leaf d).1⟩
    by_cases j : Join E (f v)
    · have out : ∃ z, E (f v) z := by
        by_contra! none
        exact d ⟨g.thin j,fun _ t => (none _ t).elim⟩
      obtain ⟨z,ez⟩ := out
      exact .inr ⟨card_of_two (g.pin _) j,singleton_count (g.thin j) ez⟩
    have one : One (Inp E (f v)) := not_not.mp j
    exact .inl ⟨singleton_count one e,
      .inr (card_of_two (g.pout _) (fun p => d ⟨p,fun _ _ => one⟩))⟩

lemma sel_pullback {W : Type} {D H : W → W → Prop} {f : W → V}
    (m : ModelMap E ρ D f) (g : Frame E ρ) (h : Sel D H) :
    ∃ R, Sel E R ∧ H = fun x y => R (f x) (f y) := by
  let R (x y : V) := ∃ a b, f a = x ∧ f b = y ∧ H a b
  refine ⟨R,⟨?_,?_,?_⟩,?_⟩
  · rintro _ _ ⟨a,b,rfl,rfl,e⟩
    exact (m.arc _ _).mp (h.sub e)
  · intro u v e
    obtain ⟨a,rfl⟩ := (m.full _).mp (g.start e)
    obtain ⟨b,rfl⟩ := (m.full _).mp ((g.start e).tail e)
    obtain ⟨c,t⟩ := h.enter ((m.arc _ _).mpr e)
    exact ⟨f c,c,b,rfl,rfl,t⟩
  · rintro _ _ _ ⟨a,b,rfl,rfl,p⟩ ⟨c,d,rfl,eq,q⟩
    exact congrArg f (h.one p (m.inj eq ▸ q))
  funext a b
  apply propext
  refine ⟨fun p => ⟨a,b,rfl,rfl,p⟩,?_⟩
  rintro ⟨i,j,t,u,e⟩
  exact m.inj t ▸ m.inj u ▸ e

lemma displays_index (m : ModelMap E ρ N.Arc f) (g : Real E ρ L)
    (h : ∀ i, f (N.label i) = L i) (bin : Binary N) : Displays N = Shown E L := by
  rw [display_eq bin]
  funext i j l
  apply propext
  have back {S} (sub : Part S E) {u v : Fin s} (p : Path S (f u) (f v)) :
      Path (fun a b => S (f a) (f b)) u v := by
    obtain ⟨a,eq,q⟩ := m.back g.toFrame sub p
    exact m.inj eq ▸ q
  constructor
  · rintro ⟨dt,H,t,c⟩
    obtain ⟨S,s,eq⟩ := sel_pullback m g.toFrame t
    subst H
    obtain ⟨w,a,b,r⟩ := c
    refine ⟨dt,S,s,f w,?_,?_,?_⟩
    · rw [← h]
      exact path_map (fun _ _ e => .single e) a
    · rw [← h]
      exact path_map (fun _ _ e => .single e) b
    rw [← h]
    exact fun p => r (back s.sub p)
  rintro ⟨dt,S,s,u,a,b,c⟩
  rw [← h] at a b c
  obtain ⟨w,rfl,p⟩ := m.back g.toFrame s.sub a
  exact ⟨dt,_,m.sel g.toFrame s,w,p,back s.sub b,fun q => c (path_map (fun _ _ e => .single e) q)⟩

lemma realize [Fintype V] [Nonempty X] (g : Real E ρ L) (c : Cap E k) :
    ∃ t, ∃ M : Network X t, Binary M ∧ LevelAtMost M k ∧ ReticulationCount M ≤ mass E ∧
      Displays M = Shown E L := by
  obtain ⟨F,σ,d,sm,h,cap,r⟩ := slim_witness g rfl c le_rfl
  obtain ⟨n,N,f,m,root,tag⟩ := indexing d
  have b := binary_index d sm m root tag
  refine ⟨n,N,b,(cap_iff b).mp (cap_transfer cap m.inj (fun _ j => m.join j)
    (fun _ _ t => .single (m.ring t))),?_,(displays_index m d tag b).trans h⟩
  rw [← mass_eq b]
  exact (mass_transfer m.inj (fun _ j => m.join j)).trans r

def Pull (T : Profile X) (f : Y → X) : Profile Y := fun i j l => T (f i) (f j) (f l)

lemma Real.pull (g : Real E ρ L) {f : Y → X} (inj : Function.Injective f) :
    Real E ρ (L ∘ f) :=
  ⟨g.toFrame,fun _ => g.route _,fun _ => g.leaf _,fun _ => g.tip _,g.inj.comp inj⟩

lemma shown_pull (E : V → V → Prop) (L : X → V) {f : Y → X} (inj : Function.Injective f) :
    Shown E (L ∘ f) = Pull (Shown E L) f := by
  funext a b c
  simp only [Shown,Pull,DistinctTriple,inj.ne_iff,Function.comp_apply]

lemma restriction [Nonempty Y] (b : Binary N) (c : LevelAtMost N k)
    {f : Y → X} (inj : Function.Injective f) :
    ∃ t, ∃ M : Network Y t, Binary M ∧ LevelAtMost M k ∧ Displays M = Pull (Displays N) f := by
  obtain ⟨t,M,bm,cm,_,p⟩ := realize ((graph b).pull inj) ((cap_iff b).mpr c)
  rw [shown_pull _ _ inj,← display_eq b] at p
  exact ⟨t,M,bm,cm,p⟩

lemma ReflectCap.pull [Nonempty Y] (h : ReflectCap T k) {f : Y → X} (inj : Function.Injective f) :
    ReflectCap (Pull T f) k := by
  obtain ⟨s,N,b,c,rfl⟩ := h
  exact restriction b c inj

lemma ReflectCap.contains (h : ReflectCap T k) : ConsistentCap T k := by
  obtain ⟨s,N,b,c,rfl⟩ := h
  exact ⟨s,N,b,c,fun _ _ _ t => t⟩

lemma ConsistentCap.pull [Nonempty Y] (h : ConsistentCap T k)
    {f : Y → X} (inj : Function.Injective f) : ConsistentCap (Pull T f) k := by
  obtain ⟨s,N,b,c,t⟩ := h
  obtain ⟨n,M,bm,cm,p⟩ := restriction b c inj
  exact ⟨n,M,bm,cm,p.symm ▸ (show Contains (Pull T f) (Pull (Displays N) f) from
    fun _ _ _ a => t _ _ _ a)⟩

lemma Reflective.data (h : Reflective T) :
    Nonempty X ∧ WellFormed T ∧ Dense T := by
  obtain ⟨k,s,N,b,_,rfl⟩ := h
  rw [display_eq b]
  exact ⟨b.nonempty,shown_wf _ _,shown_dense (graph b)⟩

end ReflectiveLevel
