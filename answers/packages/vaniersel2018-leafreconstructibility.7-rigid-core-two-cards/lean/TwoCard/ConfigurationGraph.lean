import TwoCard.ConfigurationCount
import TwoCard.Decoration

/-! Pairings grouped into actual multigraph vertices. The incidence
identity below proves that original pairing suppression is the same
graph operation as simultaneous edge subdivision and leaf attachment. -/

namespace TwoCard
open scoped BigOperators

-- BEGIN CONFIGURATION GRAPH SHARED DEFINITIONS
noncomputable def pairingGraph {Stub : Type*} [Fintype Stub]
    (P : Pairing Stub) (owner : Stub→ℕ) : Graph := by
  classical
  exact
    { vertices := Finset.univ.image owner
      arc u v := ∑ s : Stub, delta u (owner s)*delta v (owner (P.mate s)) }

def spliceOwner {Core Label : Type*}
    (owner : Core→ℕ) (parent leaf : Label→ℕ) : Core⊕(Label×Fin 4) → ℕ
  | .inl c => owner c
  | .inr (i,k) => if k=3 then leaf i else parent i

noncomputable def markedName {Core : Type*} (S : Finset ℕ)
    (M : MarkedPairing Core S) (owner : Core→ℕ) (b : Bool) (x : ℕ) : ℕ := by
  classical
  exact if h : x∈S then owner (M.ends (⟨x,h⟩,b)) else 0

noncomputable def parentName {Internal : Type*} (S : Finset ℕ)
    (p : S↪Internal) (internalName : Internal→ℕ) (x : ℕ) : ℕ := by
  classical
  exact if h : x∈S then internalName (p ⟨x,h⟩) else 0

def originalOwner {Internal Label : Type*}
    (internalName : Internal→ℕ) (leafName : Label→ℕ) :
    OriginalStubs Internal Label → ℕ
  | .inl i => leafName i
  | .inr (v,_) => internalName v

def MarkedDefect {Core Label : Type*} [Fintype Core]
    (M : MarkedPairing Core Label) (owner : Core→ℕ) (i : Label) : Prop :=
  owner (M.ends (i,false))=owner (M.ends (i,true)) ∨
    2≤(pairingGraph M.pairing owner).arc
      (owner (M.ends (i,false))) (owner (M.ends (i,true)))
-- END CONFIGURATION GRAPH SHARED DEFINITIONS

private theorem pairing_delta_nonneg (u v : ℕ) : 0≤delta u v := by
  simp only [delta]
  split_ifs <;> norm_num

theorem pairingGraph_nonnegative {Stub : Type*} [Fintype Stub]
    (P : Pairing Stub) (owner : Stub→ℕ) : Nonnegative (pairingGraph P owner) := by
  intro u v
  apply Finset.sum_nonneg
  intro s _
  exact mul_nonneg (pairing_delta_nonneg _ _) (pairing_delta_nonneg _ _)

theorem pairingGraph_supported {Stub : Type*} [Fintype Stub]
    (P : Pairing Stub) (owner : Stub→ℕ) : Supported (pairingGraph P owner) := by
  classical
  intro u v h
  apply Finset.sum_eq_zero
  intro s _
  rcases h with hu | hv
  · have hn : u≠owner s := by
      intro he
      apply hu
      exact Finset.mem_image.mpr ⟨s,Finset.mem_univ _,he.symm⟩
    simp [delta,hn]
  · have hn : v≠owner (P.mate s) := by
      intro he
      apply hv
      exact Finset.mem_image.mpr ⟨P.mate s,Finset.mem_univ _,he.symm⟩
    simp [delta,hn]

theorem pairingGraph_symmetric {Stub : Type*} [Fintype Stub]
    (P : Pairing Stub) (owner : Stub→ℕ) : Symmetric (pairingGraph P owner) := by
  intro u v
  let e : Stub≃Stub := ⟨P.mate,P.mate,P.involutive,P.involutive⟩
  apply Fintype.sum_equiv e
  intro s
  change delta u (owner s)*delta v (owner (P.mate s)) =
    delta v (owner (P.mate s))*delta u (owner (P.mate (P.mate s)))
  rw [P.involutive]
  ring

theorem pairingGraph_transport {S T : Type*} [Fintype S] [Fintype T]
    (P : Pairing S) (e : S≃T) (owner : T→ℕ) :
    pairingGraph (P.transport e) owner=pairingGraph P (owner∘e) := by
  classical
  apply Graph.ext
  · ext v
    simp only [pairingGraph,Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨t,ht⟩
      exact ⟨e.symm t,by simpa using ht⟩
    · rintro ⟨s,hs⟩
      exact ⟨e s,hs⟩
  · intro u v
    symm
    apply Fintype.sum_equiv e
    intro s
    simp only [Pairing.transport,Equiv.symm_apply_apply,Function.comp_apply]

theorem pairingGraph_arc_one_le {Stub : Type*} [Fintype Stub]
    (P : Pairing Stub) (owner : Stub→ℕ) (s : Stub) :
    1≤(pairingGraph P owner).arc (owner s) (owner (P.mate s)) := by
  classical
  have h := Finset.single_le_sum
    (fun t (_ : t∈(Finset.univ : Finset Stub)) =>
      mul_nonneg (pairing_delta_nonneg (owner s) (owner t))
        (pairing_delta_nonneg (owner (P.mate s)) (owner (P.mate t))))
    (Finset.mem_univ s)
  simp only [delta_self,one_mul] at h
  exact h

private theorem sum_supported_on_embedding {A B : Type*} [Fintype A] [Fintype B]
    (E : A↪B) (f : B→ℤ) (hzero : ∀ b, (¬∃ a,E a=b) → f b=0) :
    (∑ b : B, f b)=∑ a : A, f (E a) := by
  classical
  calc
    (∑ b : B, f b)=∑ b∈Finset.univ.image E, f b := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro b _ hb
      apply hzero b
      intro h
      apply hb
      obtain ⟨a,ha⟩ := h
      exact Finset.mem_image.mpr ⟨a,Finset.mem_univ _,ha⟩
    _ = ∑ a : A, f (E a) := Finset.sum_image (fun _ _ _ _ h => E.injective h)

@[simp] theorem spliceOwner_outer {Core Label : Type*}
    (owner : Core→ℕ) (parent leaf : Label→ℕ) (t : Label×Bool) :
    spliceOwner owner parent leaf (outer t)=parent t.1 := by
  rcases t with ⟨i,b⟩
  cases b <;> norm_num [spliceOwner,outer,outerPort]

private theorem core_arc_difference {Core Label : Type*} [Fintype Core] [Fintype Label]
    (M : MarkedPairing Core Label) (owner : Core→ℕ) (parent leaf : Label→ℕ) (u v : ℕ) :
    (∑ c : Core, delta u (owner c)*
      delta v (spliceOwner owner parent leaf (M.splice.pairing.mate (.inl c)))) -
      (pairingGraph M.pairing owner).arc u v =
    ∑ t : Label×Bool, delta u (owner (M.ends t))*
      (delta v (parent t.1)-delta v (owner (M.ends (flip t)))) := by
  classical
  let f : Core→ℤ := fun c =>
    delta u (owner c)*delta v (spliceOwner owner parent leaf (M.spliceMate (.inl c)))-
      delta u (owner c)*delta v (owner (M.pairing.mate c))
  have hzero : ∀ c, (¬∃ t,M.ends t=c) → f c=0 := by
    intro c hc
    dsimp [f]
    rw [M.spliceMate_core_unmarked hc]
    simp only [spliceOwner,sub_self]
  have he := sum_supported_on_embedding M.ends f hzero
  change (∑ c : Core, _) - (∑ c : Core, _)=_
  rw [← Finset.sum_sub_distrib]
  change (∑ c : Core, f c)=_
  rw [he]
  apply Finset.sum_congr rfl
  intro t _
  dsimp [f]
  rw [M.spliceMate_core_endpoint,spliceOwner_outer,M.mate_endpoint]
  ring

/-- The complete incidence identity, including the factor two for loops.
No simplicity, injective vertex naming, or geometric premise is used. -/
theorem splice_arc_identity {Core Label : Type*} [Fintype Core] [Fintype Label]
    (M : MarkedPairing Core Label) (owner : Core→ℕ) (parent leaf : Label→ℕ) (u v : ℕ) :
    (pairingGraph M.splice.pairing (spliceOwner owner parent leaf)).arc u v =
    (pairingGraph M.pairing owner).arc u v +
      ∑ i : Label,
        (-edge (owner (M.ends (i,false))) (owner (M.ends (i,true))) u v+
          edge (owner (M.ends (i,false))) (parent i) u v+
          edge (parent i) (owner (M.ends (i,true))) u v+
          edge (parent i) (leaf i) u v) := by
  classical
  have hcore := core_arc_difference M owner parent leaf u v
  have hports :
      (∑ t : Label×Fin 4, delta u (spliceOwner owner parent leaf (.inr t))*
        delta v (spliceOwner owner parent leaf (M.splice.pairing.mate (.inr t)))) =
      ∑ i : Label,
        (delta u (parent i)*delta v (owner (M.ends (i,false)))+
          delta u (parent i)*delta v (owner (M.ends (i,true)))+
          delta u (parent i)*delta v (leaf i)+delta u (leaf i)*delta v (parent i)) := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    rw [Fin.sum_univ_four]
    change
      delta u (parent i)*delta v (spliceOwner owner parent leaf (M.spliceMate (outer (i,false))))+
      delta u (parent i)*delta v (spliceOwner owner parent leaf (M.spliceMate (outer (i,true))))+
      delta u (parent i)*delta v (spliceOwner owner parent leaf (M.spliceMate (.inr (i,2))))+
      delta u (leaf i)*delta v (spliceOwner owner parent leaf (M.spliceMate (.inr (i,3))))=_
    rw [M.spliceMate_outer,M.spliceMate_outer,M.spliceMate_two,M.spliceMate_three]
    norm_num [spliceOwner]
  have hsplit :
      (pairingGraph M.splice.pairing (spliceOwner owner parent leaf)).arc u v =
        (∑ c : Core, delta u (owner c)*
          delta v (spliceOwner owner parent leaf (M.splice.pairing.mate (.inl c))))+
        ∑ t : Label×Fin 4, delta u (spliceOwner owner parent leaf (.inr t))*
          delta v (spliceOwner owner parent leaf (M.splice.pairing.mate (.inr t))) := by
    exact Fintype.sum_sum_type _
  rw [hports] at hsplit
  rw [Fintype.sum_prod_type] at hcore
  simp only [Fintype.sum_bool,flip, Bool.not_false, Bool.not_true] at hcore
  have hcombine :
      (∑ i : Label,
        (delta u (owner (M.ends (i,true)))*(delta v (parent i)-delta v (owner (M.ends (i,false))))+
          delta u (owner (M.ends (i,false)))*(delta v (parent i)-delta v (owner (M.ends (i,true))))))+
      (∑ i : Label,
        (delta u (parent i)*delta v (owner (M.ends (i,false)))+
          delta u (parent i)*delta v (owner (M.ends (i,true)))+
          delta u (parent i)*delta v (leaf i)+delta u (leaf i)*delta v (parent i))) =
      ∑ i : Label,
        (-edge (owner (M.ends (i,false))) (owner (M.ends (i,true))) u v+
          edge (owner (M.ends (i,false))) (parent i) u v+
          edge (parent i) (owner (M.ends (i,true))) u v+
          edge (parent i) (leaf i) u v) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold edge
    ring
  linarith only [hcore,hsplit,hcombine]

@[simp] theorem markedName_at {Core : Type*} (S : Finset ℕ)
    (M : MarkedPairing Core S) (owner : Core→ℕ) (b : Bool) (i : S) :
    markedName S M owner b i.1=owner (M.ends (i,b)) := by
  simp [markedName,i.2]

/-- The grouped splice pairing is literally the decorated multigraph. -/
theorem splice_graph_eq_decorate {Core : Type*} [Fintype Core]
    (S : Finset ℕ) (M : MarkedPairing Core S) (owner : Core→ℕ) (p : ℕ→ℕ) :
    pairingGraph M.splice.pairing
      (spliceOwner owner (fun i => p i.1) (fun i => i.1)) =
      decorate (pairingGraph M.pairing owner) S
        (markedName S M owner false) (markedName S M owner true) p := by
  classical
  apply Graph.ext
  · ext v
    simp only [pairingGraph,decorate,Finset.mem_union,Finset.mem_image,
      Finset.mem_univ,true_and]
    constructor
    · rintro ⟨s,hs⟩
      cases s with
      | inl c => exact Or.inl (Or.inl ⟨c,hs⟩)
      | inr t =>
        rcases t with ⟨i,k⟩
        by_cases hk : k=3
        · have hv : i.1=v := by simpa [spliceOwner,hk] using hs
          exact Or.inl (Or.inr (hv ▸ i.2))
        · have hv : p i.1=v := by simpa [spliceOwner,hk] using hs
          exact Or.inr ⟨i.1,i.2,hv⟩
    · intro h
      rcases h with ((⟨c,hc⟩ | hv) | ⟨x,hx,hp⟩)
      · exact ⟨.inl c,hc⟩
      · exact ⟨.inr (⟨v,hv⟩,3),by simp [spliceOwner]⟩
      · exact ⟨.inr (⟨x,hx⟩,0),by simpa [spliceOwner] using hp⟩
  · intro u v
    rw [splice_arc_identity]
    change _ = (pairingGraph M.pairing owner).arc u v+_
    congr 1
    rw [← Finset.sum_coe_sort S]
    apply Finset.sum_congr rfl
    intro i _
    simp only [markedName_at]

theorem portChart_parent_ne_three (k j : Fin 3) :
    portChart k (.inr j)≠3 := by
  fin_cases k <;> fin_cases j <;> decide

theorem original_owner_chart {Internal Label : Type*}
    (p : Label↪Internal) (κ : Label→Fin 3)
    (internalName : Internal→ℕ) (leafName : Label→ℕ)
    (s : OriginalStubs Internal Label) :
    spliceOwner (fun c : StubCore p => internalName c.1.1)
      (fun i => internalName (p i)) leafName (stubChart p κ s)=
      originalOwner internalName leafName s := by
  classical
  cases s with
  | inl i => simp [stubChart_leaf,spliceOwner,originalOwner]
  | inr t =>
    rcases t with ⟨v,k⟩
    by_cases hv : v∈Set.range p
    · obtain ⟨i,rfl⟩ := hv
      rw [stubChart_parent]
      simp [spliceOwner,originalOwner,portChart_parent_ne_three]
    · have hc : (Sum.inr (v,k) : OriginalStubs Internal Label)=
          coreStub (p:=p) (⟨v,hv⟩,k) := rfl
      rw [hc,stubChart_core]
      rfl

/-- Original pairing transport respects the actual grouping into graph
vertices, rather than only its abstract set of stubs. -/
theorem original_graph_transport {Internal Label : Type*}
    [Fintype Internal] [Fintype Label] [DecidableEq Internal]
    {p : Label↪Internal} {κ : Label→Fin 3} (A : OriginalAt p κ)
    (internalName : Internal→ℕ) (leafName : Label→ℕ) :
    pairingGraph A.pairing (originalOwner internalName leafName) =
      pairingGraph A.toRegular.pairing
        (spliceOwner (fun c : StubCore p => internalName c.1.1)
          (fun i => internalName (p i)) leafName) := by
  classical
  change _ = pairingGraph (A.pairing.transport (stubChart p κ)) _
  rw [pairingGraph_transport]
  have howner :
      (spliceOwner (fun c : StubCore p => internalName c.1.1)
        (fun i => internalName (p i)) leafName)∘(stubChart p κ)=
        originalOwner internalName leafName := by
    funext s
    exact original_owner_chart p κ internalName leafName s
  rw [howner]

@[simp] theorem parentName_at {Internal : Type*} (S : Finset ℕ)
    (p : S↪Internal) (internalName : Internal→ℕ) (i : S) :
    parentName S p internalName i.1=internalName (p i) := by
  simp [parentName,i.2]

/-- The full original-stub graph identity.  The reduced pairing and
endpoints are extracted from the original pairing, not supplied as a
geometric reconstruction premise. -/
theorem original_graph_eq_decorate {Internal : Type*} [Fintype Internal]
    [DecidableEq Internal] (S : Finset ℕ)
    {p : S↪Internal} {κ : S→Fin 3} (A : OriginalAt p κ)
    (internalName : Internal→ℕ) :
    pairingGraph A.pairing (originalOwner internalName (fun i : S => i.1)) =
      decorate
        (pairingGraph A.toRegular.reduce.pairing
          (fun c : StubCore p => internalName c.1.1)) S
        (markedName S A.toRegular.reduce (fun c : StubCore p => internalName c.1.1) false)
        (markedName S A.toRegular.reduce (fun c : StubCore p => internalName c.1.1) true)
        (parentName S p internalName) := by
  classical
  let owner := fun c : StubCore p => internalName c.1.1
  let parent := fun i : S => internalName (p i)
  let leaf := fun i : S => i.1
  calc
    _ = pairingGraph A.toRegular.pairing (spliceOwner owner parent leaf) :=
      original_graph_transport A internalName leaf
    _ = pairingGraph A.toRegular.reduce.splice.pairing (spliceOwner owner parent leaf) :=
      congrArg (fun R : RegularSplice (StubCore p) S =>
        pairingGraph R.pairing (spliceOwner owner parent leaf)) A.toRegular.splice_reduce.symm
    _ = _ := by
      have hparent : (fun i : S => parentName S p internalName i.1)=parent := by
        funext i
        exact parentName_at S p internalName i
      have h := splice_graph_eq_decorate S A.toRegular.reduce owner (parentName S p internalName)
      rw [hparent] at h
      exact h

/-- On old vertices all added incidences vanish; only the selected core
edges are removed. Parallel multiplicity is retained in the equation. -/
theorem splice_arc_on_core {Core Label : Type*} [Fintype Core] [Fintype Label]
    (M : MarkedPairing Core Label) (owner : Core→ℕ) (parent leaf : Label→ℕ)
    (hf : ∀ i, parent i∉(pairingGraph M.pairing owner).vertices)
    (u v : ℕ) (hu : u∈(pairingGraph M.pairing owner).vertices)
    (hv : v∈(pairingGraph M.pairing owner).vertices) :
    (pairingGraph M.splice.pairing (spliceOwner owner parent leaf)).arc u v =
      (pairingGraph M.pairing owner).arc u v-
        ∑ i : Label, edge (owner (M.ends (i,false))) (owner (M.ends (i,true))) u v := by
  have hup : ∀ i, u≠parent i := fun i h => hf i (h ▸ hu)
  have hvp : ∀ i, v≠parent i := fun i h => hf i (h ▸ hv)
  rw [splice_arc_identity]
  have hterm : ∀ i,
      (-edge (owner (M.ends (i,false))) (owner (M.ends (i,true))) u v+
        edge (owner (M.ends (i,false))) (parent i) u v+
        edge (parent i) (owner (M.ends (i,true))) u v+
        edge (parent i) (leaf i) u v) =
      -edge (owner (M.ends (i,false))) (owner (M.ends (i,true))) u v := by
    intro i
    simp [edge,delta,hup i,hvp i]
  simp_rw [hterm]
  rw [Finset.sum_neg_distrib]
  ring

private theorem nonloop_edge_diagonal (a b u : ℕ) (hab : a≠b) : edge a b u u=0 := by
  by_cases ha : u=a <;> by_cases hb : u=b <;> simp_all [edge,delta]

private theorem safe_edge_off_bad_pair {C : Graph} (hs : Symmetric C)
    (a b u v : ℕ) (hab : a≠b) (hsafe : C.arc a b≤1) (hbad : 2≤C.arc u v) :
    edge a b u v=0 := by
  by_cases hua : u=a <;> by_cases hub : u=b <;>
    by_cases hva : v=a <;> by_cases hvb : v=b
  all_goals
    simp_all [edge,delta]
    <;> linarith [hs a b]

/-- Any defect removed by a simple splice must have been among the marked
core edges: a loop, or an edge in a parallel family. -/
theorem nonsimple_core_has_marked_defect {Core Label : Type*}
    [Fintype Core] [Fintype Label]
    (M : MarkedPairing Core Label) (owner : Core→ℕ) (parent leaf : Label→ℕ)
    (hf : ∀ i, parent i∉(pairingGraph M.pairing owner).vertices)
    (hs : Simple (pairingGraph M.splice.pairing (spliceOwner owner parent leaf)))
    (hn : ¬Simple (pairingGraph M.pairing owner)) : ∃ i, MarkedDefect M owner i := by
  classical
  by_contra hnone
  have hsafe : ∀ i, owner (M.ends (i,false))≠owner (M.ends (i,true)) ∧
      (pairingGraph M.pairing owner).arc
        (owner (M.ends (i,false))) (owner (M.ends (i,true)))≤1 := by
    intro i
    have hi : ¬MarkedDefect M owner i := fun h => hnone ⟨i,h⟩
    unfold MarkedDefect at hi
    push Not at hi
    exact ⟨hi.1,by omega⟩
  have hcS := pairingGraph_supported M.pairing owner
  have hcY := pairingGraph_symmetric M.pairing owner
  have hcN := pairingGraph_nonnegative M.pairing owner
  apply hn
  refine ⟨hcS,hcY,?_,?_⟩
  · intro u v
    refine ⟨hcN u v,?_⟩
    by_cases hu : u∈(pairingGraph M.pairing owner).vertices
    · by_cases hv : v∈(pairingGraph M.pairing owner).vertices
      · by_contra hb
        have hbad : 2≤(pairingGraph M.pairing owner).arc u v := by omega
        have hz : (∑ i : Label,
            edge (owner (M.ends (i,false))) (owner (M.ends (i,true))) u v)=0 := by
          apply Finset.sum_eq_zero
          intro i _
          exact safe_edge_off_bad_pair hcY _ _ _ _ (hsafe i).1 (hsafe i).2 hbad
        have h := splice_arc_on_core M owner parent leaf hf u v hu hv
        rw [hz,sub_zero] at h
        have hbnd := (hs.2.2.1 u v).2
        linarith
      · rw [hcS u v (Or.inr hv)]
        norm_num
    · rw [hcS u v (Or.inl hu)]
      norm_num
  · intro u
    by_cases hu : u∈(pairingGraph M.pairing owner).vertices
    · have hz : (∑ i : Label,
          edge (owner (M.ends (i,false))) (owner (M.ends (i,true))) u u)=0 := by
        apply Finset.sum_eq_zero
        intro i _
        exact nonloop_edge_diagonal _ _ _ (hsafe i).1
      have h := splice_arc_on_core M owner parent leaf hf u u hu hu
      rw [hz,sub_zero,hs.2.2.2] at h
      exact h.symm
    · exact hcS u u (Or.inl hu)

theorem parent_name_fresh {Internal Label : Type*}
    [Fintype Internal] [Fintype Label] [DecidableEq Internal]
    (p : Label↪Internal) (Q : Pairing (StubCore p))
    (internalName : Internal↪ℕ) (i : Label) :
    internalName (p i)∉
      (pairingGraph Q (fun c : StubCore p => internalName c.1.1)).vertices := by
  classical
  intro h
  obtain ⟨c,_,hc⟩ := Finset.mem_image.mp h
  have he : c.1.1=p i := internalName.injective hc
  exact c.1.2 ⟨i,he.symm⟩

/-- The finite simplicity defect statement for literal original stubs. -/
theorem original_nonsimple_core_has_marked_defect {Internal Label : Type*}
    [Fintype Internal] [Fintype Label] [DecidableEq Internal]
    {p : Label↪Internal} {κ : Label→Fin 3} (A : OriginalAt p κ)
    (internalName : Internal↪ℕ) (leafName : Label→ℕ)
    (hs : Simple (pairingGraph A.pairing (originalOwner internalName leafName)))
    (hn : ¬Simple (pairingGraph A.toRegular.reduce.pairing
      (fun c : StubCore p => internalName c.1.1))) :
    ∃ i, MarkedDefect A.toRegular.reduce
      (fun c : StubCore p => internalName c.1.1) i := by
  classical
  let owner := fun c : StubCore p => internalName c.1.1
  let parent := fun i => internalName (p i)
  have he := original_graph_transport A internalName leafName
  rw [he] at hs
  have hs' : Simple (pairingGraph A.toRegular.reduce.splice.pairing
      (spliceOwner owner parent leafName)) := by
    rw [A.toRegular.splice_reduce]
    exact hs
  exact nonsimple_core_has_marked_defect A.toRegular.reduce owner parent leafName
    (fun i => parent_name_fresh p A.toRegular.reduce.pairing internalName i) hs' hn

end TwoCard
