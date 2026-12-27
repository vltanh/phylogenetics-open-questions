module

public import HybridBudget.Index

set_option autoImplicit false

@[expose] public section

namespace HybridBudget

open Finset Relation

variable {V : Type} {E F R S : V → V → Prop} {a b c x y z u v w ρ : V}
    {L : ℕ → V} {X Y : Finset ℕ} {T : Table} {k r : ℕ} {t : Triplet}
variable {N : Network} {f : Fin N.size → V}

def Tags (N : Network) (L : ℕ → V) (X : Finset ℕ) (f : Fin N.size → V) :=
  ∀ i v, N.taxon v = some i ↔ i ∈ X ∧ L i = f v

lemma indexing [Fintype V] (g : Real E ρ L X) :
    ∃ N : Network, ∃ f : Fin N.size → V, ModelMap E ρ (Arc N) f ∧
      f N.root = ρ ∧ Tags N L X f := by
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
  let label (v : Fin d) := if q : ∃ i ∈ X, L i = f v then some (Classical.choose q) else none
  let net : Network := ⟨d,root,region fun z => E (f z.1) (f z.2),label⟩
  refine ⟨net,f,⟨?_,full,fun _ _ => mem_region⟩,r,?_⟩
  · intro a b e
    exact h.injective (Subtype.ext e)
  intro i v
  change label v = some i ↔ _
  unfold label
  split
  next q =>
    obtain ⟨x,y⟩ := Classical.choose_spec q
    exact ⟨fun a => Option.some.inj a ▸ And.intro x y, fun a => congrArg some (g.inj x a.1 (y.trans a.2.symm))⟩
  next q =>
    exact ⟨by simp,fun a => (q ⟨i,a⟩).elim⟩

lemma labels_routed (m : ModelMap E ρ (Arc N) f) (g : Real E ρ L X)
    (h : Tags N L X f) (a : ℕ) : a ∈ X ↔ ∃ v, N.taxon v = some a := by
  constructor
  · intro ha
    obtain ⟨v,vx⟩ := (m.full _).mp (g.route ha)
    exact ⟨v,(h a v).mpr ⟨ha,vx.symm⟩⟩
  rintro ⟨v,t⟩
  exact ((h a v).mp t).1

lemma zero_region [Fintype V] {P : V → Prop} (h : ∀ v, ¬ P v) :
    (region P).card = 0 := by
  exact card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun _ t => h _ (mem_region.mp t))

lemma label_iff (m : ModelMap E ρ (Arc N) f) (g : Real E ρ L X)
    (sm : Slim E ρ L X) (h : Tags N L X f) (v : Fin N.size) :
    N.taxon v ≠ none ↔ Drop E (f v) := by
  constructor
  · intro no
    cases hv : N.taxon v with
    | none => exact (no hv).elim
    | some i =>
      obtain ⟨hi,hv⟩ := (h _ _).mp hv
      rw [← hv]
      exact ⟨fun _ _ e => (g.leaf hi e).elim,fun _ e => (g.leaf hi e).elim⟩
  intro d
  obtain ⟨i,hi,e⟩ := sm _ ((m.full _).mpr ⟨v,rfl⟩) d
  rw [(h i v).mpr ⟨hi,e⟩]
  simp

lemma binary_index [Fintype V] (g : Real E ρ L X) (sm : Slim E ρ L X)
    (m : ModelMap E ρ (Arc N) f) (root : f N.root = ρ) (h : Tags N L X f) :
    BinaryOn N X := by
  refine ⟨?_,?_,labels_routed m g h,?_,?_⟩
  · intro v p
    apply g.dag (f v)
    exact TransGen.lift (p:=E) f (fun a b e => (m.arc a b).mp e) _ _ p
  · intro v
    apply m.lift g.toFrame
    rw [root]
    exact (m.full _).mpr ⟨v,rfl⟩
  · intro a u v p q
    exact m.inj (((h a u).mp p).2.symm.trans ((h a v).mp q).2)
  intro v
  rw [indeg_pred,outdeg_pred,m.in_card g.toFrame,m.out_card g.toFrame]
  have tag := label_iff m g sm h v
  have path := (m.full _).mpr ⟨v,rfl⟩
  have leaf (d : Drop E (f v)) : (region (E (f v))).card = 0 ∧ One (Inp E (f v)) := by
    obtain ⟨i,hi,t⟩ := sm _ path d
    rw [← t]
    exact ⟨zero_region (fun _ => g.leaf hi),g.tip hi⟩
  by_cases vr : v = N.root
  · rw [ite_eq_left vr]
    have no : ∀ w, ¬ Inp E (f v) w := by
      rw [vr,root]
      exact fun _ e => no_root g.toFrame e
    refine ⟨zero_region no,?_⟩
    by_cases d : Drop E (f v)
    · refine .inl ⟨?_,(leaf d).1,tag.mpr d⟩
      have one : Fintype.card (Fin N.size) = 1 := by
        refine Fintype.card_eq_one_iff.mpr ⟨v,?_⟩
        intro y
        have ay := (m.full _).mpr ⟨y,rfl⟩
        rw [← root,← vr] at ay
        rcases ay.cases_head with eq|⟨z,e,_⟩
        · exact m.inj eq.symm
        have small := (leaf d).1
        exact (notMem_empty _ ((card_eq_zero.mp small) ▸ mem_region.mpr e)).elim
      simpa using one
    exact .inr ⟨card_of_two (g.pout _) (fun p => d ⟨p,fun _ _ _ _ e => (no _ e).elim⟩),
      not_not.mp (mt tag.mp d)⟩
  rw [ite_eq_right vr]
  rcases path.cases_tail with eq|⟨w,_,e⟩
  · exact (vr (m.inj (eq.trans root.symm))).elim
  by_cases d : Drop E (f v)
  · exact .inl ⟨singleton_count (leaf d).2 (show Inp E (f v) w from e),
      (leaf d).1,tag.mpr d⟩
  have no := not_not.mp (mt tag.mp d)
  by_cases j : Join E (f v)
  · have out : ∃ z, E (f v) z := by
      by_contra! none
      exact d ⟨g.thin j,fun _ t => (none _ t).elim⟩
    obtain ⟨z,ez⟩ := out
    exact .inr (.inr ⟨card_of_two (g.pin _) j,singleton_count (g.thin j) ez,no⟩)
  have one : One (Inp E (f v)) := not_not.mp j
  exact .inr (.inl ⟨singleton_count one e,
    card_of_two (g.pout _) (fun p => d ⟨p,fun _ _ => one⟩),no⟩)

lemma displays_index (m : ModelMap E ρ (Arc N) f) (g : Real E ρ L X)
    (h : Tags N L X f) (bin : BinaryOn N X) (valid : t.valid X) (seen : Seen E L t) :
    Displays N t := by
  obtain ⟨R,s,u,a,b,c⟩ := seen
  obtain ⟨i,hi⟩ := (labels_routed m g h _).mp valid.1
  obtain ⟨j,hj⟩ := (labels_routed m g h _).mp valid.2.1
  obtain ⟨w,hw⟩ := (labels_routed m g h _).mp valid.2.2.1
  rw [((h _ _).mp hi).2] at a
  rw [((h _ _).mp hj).2] at b
  rw [((h _ _).mp hw).2] at c
  obtain ⟨p,rfl,pa⟩ := m.back g.toFrame s.sub a
  obtain ⟨q,e,pb⟩ := m.back g.toFrame s.sub b
  have qp := m.inj e
  subst q
  obtain ⟨A,hA,eq⟩ := sel_switching bin (m.sel g.toFrame s)
  refine ⟨A,hA,i,j,w,p,hi,hj,hw,?_⟩
  change Path (Under (N:=N) A) p i ∧ Path (Under (N:=N) A) p j ∧ ¬ Path (Under (N:=N) A) p w
  rw [eq]
  exact ⟨pa,pb,fun d => c (path_map (fun _ _ e => .single e) d)⟩

lemma realize [Fintype V] (g : Real E ρ L X) (hn : X.Nonempty) (table : TableOn T X)
    (h : Meets E L T) (c : Cap E k) (budget : mass E ≤ r) :
    Feasible X T k r := by
  obtain ⟨F,σ,d,sm,p,cap,q⟩ := slim_witness g hn table h c budget
  obtain ⟨N,f,m,root,ht⟩ := indexing d
  have b := binary_index d sm m root ht
  exact ⟨N,b,fun t e => displays_index m d ht b (table t e) (p t e),
    (cap_iff b).mp (cap_transfer cap m.inj (fun _ j => m.join j) (fun _ _ e => .single (m.ring e))),
    (mass_eq b).symm ▸ ((mass_transfer m.inj (fun _ j => m.join j)).trans q)⟩

lemma Real.restrict (g : Real E ρ L X) (sub : Y ⊆ X) : Real E ρ L Y :=
  ⟨g.toFrame,fun _ h => g.route (sub h),fun _ _ h => g.leaf (sub h),
    fun _ h => g.tip (sub h),fun _ _ a b => g.inj (sub a) (sub b)⟩

@[simp] lemma mem_restrict : t ∈ restrictTable T X ↔ t ∈ T ∧ t.valid X := by
  classical
  simp [restrictTable]

lemma restricted (T : Table) (X : Finset ℕ) : TableOn (restrictTable T X) X :=
  fun _ h => (mem_restrict.mp h).2

theorem restrictWitness {X Y : Finset ℕ} {T : Table} {k r : ℕ}
    (hT : TableOn T X) (hY : Y ⊆ X) (hn : Y.Nonempty) :
    Feasible X T k r → Feasible Y (restrictTable T Y) k r := by
  intro h
  obtain ⟨N,L,g,p,c,q,_⟩ := to_raw h
  refine realize (g.restrict hY) hn ?_ (fun t ht => p t (mem_restrict.mp ht).1) c q
  intro t ht
  obtain ⟨a,l,r,o,_⟩ := mem_restrict.mp ht
  exact ⟨l,r,o,(hT t a).2.2.2⟩

lemma Feasible.mono {a b : ℕ} (h : Feasible X T k r) (hk : k ≤ a) (hr : r ≤ b) :
    Feasible X T a b := by
  obtain ⟨N,L,g,t,l⟩ := h
  exact ⟨N,L,g,(cap_iff L).mp (((cap_iff L).mpr t).mono hk),l.trans hr⟩

end HybridBudget
