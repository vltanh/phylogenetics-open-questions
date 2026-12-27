module

public import CharacterAnchors.Paths

set_option autoImplicit false

@[expose] public section

namespace CharacterAnchors

open Finset Relation

variable {n : ℕ} {N : Network n} {i : ℕ} {u v x a : Fin n}

@[simp] lemma mem_support : a ∈ support N i ↔ a ∈ N.observed ∧ i ∈ N.mutated a :=
  mem_filter

lemma origin_unique (h : SimpleHomoplasy N) (one : i ∈ N.origin u)
    (two : i ∈ N.origin v) : u = v := by
  by_contra ne
  exact disjoint_left.mp (h.2.2.1 _ _ ne) one two

lemma fallback (h : SimpleHomoplasy N) (hi : i ∈ N.mutated v) :
    i ∈ N.origin v ∨ ∃ u, Arc N u v ∧ i ∈ N.mutated u := by
  by_cases hv : Normal N v
  · rcases (h.1.1 v).1.cases_tail with eq | ⟨u,_,uv⟩
    · rw [eq,h.2.2.2.1] at hi
      exact (notMem_empty _ hi).elim
    rw [h.2.2.2.2.2.1 _ _ uv hv] at hi
    exact (mem_union.mp hi).elim (fun z => .inr ⟨u,uv,z⟩) .inl
  have q : Hybrid N v := Nat.lt_of_not_ge hv
  rw [(h.2.2.2.2.2.2 v q).1] at hi
  rcases mem_union.mp hi with z | z
  · exact .inl z
  obtain ⟨u,hu,ha⟩ := mem_biUnion.mp z
  exact .inr ⟨u,parent_iff.mp hu,(mem_inter.mp ha).2⟩

lemma trace_site (h : SimpleHomoplasy N) (hi : i ∈ N.mutated v) :
    ∃ u, i ∈ N.origin u ∧ Anc N u v := by
  induction heq : (depthSet N v).card using Nat.strong_induction_on generalizing v with
  | ind k ih =>
    rcases fallback h hi with z | ⟨u,e,hu⟩
    · exact ⟨v,z,.refl⟩
    have lt := depth_grows h.1 e
    rw [heq] at lt
    obtain ⟨w,hw,p⟩ := ih _ lt hu rfl
    exact ⟨w,hw,p.tail e⟩

lemma origin_ancestor (h : SimpleHomoplasy N) (o : i ∈ N.origin u)
    (pv : i ∈ N.mutated v) : Anc N u v := by
  obtain ⟨w,q,r⟩ := trace_site h pv
  rwa [origin_unique h o q]

lemma immediate (h : SimpleHomoplasy N) (o : i ∈ N.origin u) (uv : Arc N u v) :
    i ∈ N.mutated v := by
  by_cases hv : Normal N v
  · rw [h.2.2.2.2.2.1 _ _ uv hv]
    exact mem_union_left _ (h.2.1 _ o)
  exact (h.2.2.2.2.2.2 v (Nat.lt_of_not_ge hv)).2 u uv o

lemma passed (h : SimpleHomoplasy N) (p : NormalPath N u v) :
    N.mutated u ⊆ N.mutated v := by
  induction p with
  | refl => exact le_rfl
  | tail _ e ih =>
    rw [h.2.2.2.2.2.1 _ _ e.1 e.2]
    exact fun _ hi => mem_union_left _ (ih hi)

lemma transmitted (h : SimpleHomoplasy N) (o : i ∈ N.origin u) (uv : Arc N u v)
    (ha : a ∈ N.observed) (p : NormalPath N v a) : a ∈ support N i :=
  mem_support.mpr ⟨ha, passed h p (immediate h o uv)⟩

lemma visible (h : SimpleHomoplasy N) (hi : i ∈ N.mutated v) :
    (support N i).Nonempty := by
  obtain ⟨x,hx,p⟩ := h.1.2.2.2.2 v
  exact ⟨x,mem_support.mpr ⟨hx, passed h p hi⟩⟩

lemma origin_meet (h : SimpleHomoplasy N) (o : i ∈ N.origin v) :
    LastCommon N (support N i) v := by
  refine ⟨fun _ hx => origin_ancestor h o (mem_support.mp hx).2, ?_⟩
  intro z hz
  by_cases hv : v ∈ N.observed
  · exact hz _ (mem_support.mpr ⟨hv,h.2.1 _ o⟩)
  obtain ⟨x,y,a,b,vx,vy,nx,ne,ha,hb,p,q⟩ := hidden_fork h.1 hv
  exact branch_meet h.1 vx vy nx ne p q (hz _ (transmitted h o vx ha p))
    (hz _ (transmitted h o vy hb q))

theorem observedOrigin {n : ℕ} {N : Network n} {v : Fin n} {i : ℕ}
    (h : SimpleHomoplasy N) :
    i ∈ N.origin v ↔ (support N i).Nonempty ∧ LastCommon N (support N i) v := by
  refine ⟨fun o => ⟨visible h (h.2.1 _ o),origin_meet h o⟩, ?_⟩
  rintro ⟨⟨x,hx⟩,mv⟩
  obtain ⟨u,hu,_⟩ := trace_site h (mem_support.mp hx).2
  have mu := origin_meet h hu
  rwa [antisymmetric h.1 (mu.2 _ mv.1) (mv.2 _ mu.1)]

lemma origin_exclusive (h : SimpleHomoplasy N) (o : i ∈ N.origin v) (uv : Arc N u v) :
    i ∉ N.mutated u := fun hu => backward h.1 uv (origin_ancestor h o hu)

theorem originDifference {n : ℕ} {N : Network n} {v : Fin n} (h : SimpleHomoplasy N) :
    N.origin v = N.mutated v \ (Parents N v).biUnion N.mutated := by
  ext i
  rw [mem_sdiff]
  constructor
  · intro o
    refine ⟨h.2.1 _ o, ?_⟩
    intro claim
    obtain ⟨u,e,hi⟩ := mem_biUnion.mp claim
    exact origin_exclusive h o (parent_iff.mp e) hi
  rintro ⟨hi,m⟩
  rcases fallback h hi with z | ⟨u,uv,hu⟩
  · exact z
  exact (m (mem_biUnion.mpr ⟨u,parent_iff.mpr uv,hu⟩)).elim

lemma pull_back (h : SimpleHomoplasy N) (o : i ∈ N.origin u) (uv : Anc N u v)
    (p : NormalPath N v x) (hx : i ∈ N.mutated x) : i ∈ N.mutated v := by
  induction p with
  | refl => exact hx
  | tail r e ih =>
    rw [h.2.2.2.2.2.1 _ _ e.1 e.2] at hx
    rcases mem_union.mp hx with hi | hi
    · exact ih hi
    have eq := origin_unique h o hi
    subst u
    exact (backward h.1 e.1 (uv.trans (normal_path_anc r))).elim

theorem observedGenome {n : ℕ} {N : Network n} {v : Fin n} {i : ℕ}
    (h : SimpleHomoplasy N) :
    i ∈ N.mutated v ↔ ∃ u, LastCommon N (support N i) u ∧ Anc N u v ∧
      ∃ a ∈ support N i, NormalPath N v a := by
  constructor
  · intro hi
    obtain ⟨u,o,uv⟩ := trace_site h hi
    obtain ⟨a,ha,p⟩ := h.1.2.2.2.2 v
    exact ⟨u,origin_meet h o,uv,a,mem_support.mpr ⟨ha,passed h p hi⟩,p⟩
  rintro ⟨u,l,uv,a,ha,p⟩
  exact pull_back h ((observedOrigin h).mpr ⟨⟨a,ha⟩,l⟩) uv p (mem_support.mp ha).2

end CharacterAnchors
