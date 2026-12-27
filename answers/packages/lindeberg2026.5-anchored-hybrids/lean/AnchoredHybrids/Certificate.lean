module

public import AnchoredHybrids.Records

set_option autoImplicit false

@[expose] public section

namespace AnchoredHybridsDraft

open Finset Relation

namespace Proof

variable {Y V U : Type*} [DecidableEq V] {g : DAG V} {leaf : Y ↪ V}

open scoped Classical

variable [Fintype Y] [Fintype V]

lemma RecordsMap.realize [DecidableEq U] {h : DAG U} {l : Y ↪ U} {f : U ↪ V}
    {R S : Sym2 Y → Sym2 Y → Prop} (m : RecordsMap g leaf h l f)
    (hg : Paired R S g leaf) : Paired R S h l := by
  refine ⟨⟨m.leaves hg.1.1,?_⟩,?_⟩
  · intro p q e
    obtain ⟨a,b,ha,hb,lt,eq⟩ := hg.1.2 _ _ e
    obtain ⟨i,hi,rfl⟩ := m.lca ha
    obtain ⟨j,hj,rfl⟩ := m.lca hb
    refine ⟨i,j,hi,hj,?_,fun hp => f.injective (eq hp)⟩
    intro neg
    obtain ⟨below,ne⟩ := lt neg
    exact ⟨(m.paths _ _).mpr below,fun he => ne (congrArg f he)⟩
  intro p q e
  obtain ⟨a,b,ha,hb,n₁,n₂⟩ := hg.2 _ _ e
  obtain ⟨i,hi,rfl⟩ := m.lca ha
  obtain ⟨j,hj,rfl⟩ := m.lca hb
  exact ⟨i,j,hi,hj,fun h => n₁ ((m.paths _ _).mp h),fun h => n₂ ((m.paths _ _).mp h)⟩

omit [Fintype V] in
lemma make_map [DecidableEq U] {h : DAG U} {f : U ↪ V}
    (lifts : ∀ z ∈ records g leaf, ∃ i, f i = z)
    (paths : ∀ i j, Descends h i j ↔ Descends g (f i) (f j)) :
    ∃ l : Y ↪ U, RecordsMap g leaf h l f := by
  have pick (x : Y) := lifts _ (record_leaf x)
  choose a ha using pick
  have hia : Function.Injective a := by
    intro x y he
    exact leaf.injective ((ha x).symm.trans ((congrArg f he).trans (ha y)))
  exact ⟨⟨a,hia⟩,lifts,ha,paths⟩

/-- `thm:small` -/
theorem small_model (R S : Sym2 Y → Sym2 Y → Prop) (g : DAG V)
    (leaf : Y ↪ V) (hg : Paired R S g leaf) :
    ∃ n ≤ certificateLimit (Fintype.card Y),
      ∃ (h : DAG (Fin n)) (l : Y ↪ Fin n), Paired R S h l ∧ (Rooted g → Rooted h) ∧
        Slimmer h g := by
  obtain ⟨T,hT,_,cost,bound⟩ := small_core g (records g leaf)
  obtain ⟨h,f,onto,paths,cost'⟩ := number_subset g T
  obtain ⟨l,m⟩ := make_map (g:=g) (leaf:=leaf) (fun _ hw => (onto _).mp (hT hw)) paths
  exact ⟨T.card,bound.trans (site_mono (record_count g leaf)),h,l,m.realize hg,m.rooted,
    cost'.1.trans cost.1,cost'.2.trans cost.2⟩

/-- `thm:small` -/
theorem budget_certificate (R S : Sym2 Y → Sym2 Y → Prop) (network perBlock : Bool) (k : ℕ) :
    Budget R S network perBlock k ↔
      ∃ n ≤ certificateLimit (Fintype.card Y), ∃ (g : DAG (Fin n)) (leaf : Y ↪ Fin n),
        (network = true → Rooted g) ∧ Paired R S g leaf ∧
        (if perBlock then Level g else HybridCount g) ≤ k := by
  constructor
  · rintro ⟨_,g,leaf,hr,hg,hk⟩
    obtain ⟨n,hn,h,l,hl,root,cost⟩ := small_model R S g leaf hg
    refine ⟨n,hn,h,l,fun e => root (hr e),hl,?_⟩
    cases perBlock
    · exact cost.1.trans hk
    exact cost.2.trans hk
  rintro ⟨n,_,g,leaf,h⟩
  exact ⟨n,g,leaf,h⟩

end Proof

end AnchoredHybridsDraft
