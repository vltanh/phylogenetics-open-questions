module

public import CharacterAnchors.SearchDefs
public import CharacterAnchors.Fork

set_option autoImplicit false

@[expose] public section

namespace CharacterAnchors

open Finset Relation

variable {n : ℕ} {N : Network n} {x a b p q u v : Fin n} {i j : ℕ}

lemma overlap_has_hybrid (h : SimpleHomoplasy N)
    (c : Cross (support N i) (support N j)) : ∃ w, Hybrid N w := by
  by_contra absent
  have normal (z : Fin n) : Normal N z := by
    by_contra nz
    exact absent ⟨z,Nat.lt_of_not_ge nz⟩
  have paths {u v : Fin n} (p : Anc N u v) : NormalPath N u v := by
    induction p with
    | refl => exact .refl
    | tail _ e ih => exact ReflTransGen.tail ih ⟨e,normal _⟩
  obtain ⟨⟨z,zi,zj⟩,ij,ji⟩ := c
  obtain ⟨o,oi,oz⟩ := trace_site h (mem_support.mp zi).2
  obtain ⟨r,rj,rz⟩ := trace_site h (mem_support.mp zj).2
  rcases normal_cut (paths oz) rz with ro | ⟨or',_⟩
  · apply ij
    intro a ai
    have oa := origin_ancestor h oi (mem_support.mp ai).2
    exact mem_support.mpr ⟨(mem_support.mp ai).1,passed h (paths (ro.trans oa)) (h.2.1 _ rj)⟩
  apply ji
  intro a aj
  have ra := origin_ancestor h rj (mem_support.mp aj).2
  exact mem_support.mpr ⟨(mem_support.mp aj).1,
    passed h (or'.trans (paths ra)) (h.2.1 _ oi)⟩

lemma earliest (g : GraphAxioms N) (hx : Hybrid N x) :
    ∃ y, Hybrid N y ∧ ∀ z, Arc N z y → Normal N z := by
  induction eq : (depthSet N x).card using Nat.strong_induction_on generalizing x with
  | ind d ih =>
    by_cases ok : ∀ z, Arc N z x → Normal N z
    · exact ⟨x,hx,ok⟩
    have ex : ∃ z, ¬ (Arc N z x → Normal N z) := not_forall.mp ok
    obtain ⟨z,bad⟩ := ex
    have zx := (not_imp.mp bad).1
    have small := depth_grows g zx
    rw [eq] at small
    exact ih _ small (x:=z) (Nat.lt_of_not_ge (not_imp.mp bad).2) rfl

lemma missing_parent_site (h : SimpleHomoplasy N)
    (ux : Arc N u x) (vx : Arc N v x) (ne : u ≠ v)
    (o : i ∈ N.origin u) (r : NormalPath N v a) : i ∉ N.mutated a := by
  intro hi
  rcases normal_cut r (origin_ancestor h o hi) with uv|⟨vu,_⟩
  · exact distinct_parents h.1 ux vx ne uv
  exact distinct_parents h.1 vx ux ne.symm (normal_path_anc vu)

lemma parent_site_cross (h : SimpleHomoplasy N) (ux : Arc N u x) (vx : Arc N v x)
    (ne : u ≠ v) (o : i ∈ N.origin u) (z : j ∈ N.origin v) :
    Cross (support N i) (support N j) := by
  obtain ⟨a,ha,ua⟩ := h.1.2.2.2.2 u
  obtain ⟨b,hb,vb⟩ := h.1.2.2.2.2 v
  obtain ⟨w,hw,xw⟩ := h.1.2.2.2.2 x
  refine ⟨⟨w,transmitted h o ux hw xw,transmitted h z vx hw xw⟩,?_,?_⟩
  · intro sub
    have m := sub (mem_support.mpr ⟨ha,passed h ua (h.2.1 _ o)⟩)
    exact missing_parent_site h vx ux ne.symm z ua (mem_support.mp m).2
  intro sub
  have m := sub (mem_support.mpr ⟨hb,passed h vb (h.2.1 _ z)⟩)
  exact missing_parent_site h ux vx ne o vb (mem_support.mp m).2

theorem crossingCharacterization {n : ℕ} {N : Network n} (h : SimpleHomoplasy N)
    (pos : PositiveNormals N) :
    (∃ x, Hybrid N x) ↔ ∃ i j, Cross (support N i) (support N j) := by
  refine ⟨?_,by rintro ⟨_,_,c⟩;exact overlap_has_hybrid h c⟩
  rintro ⟨x,hx⟩
  obtain ⟨y,hy,normal⟩ := earliest h.1 hx
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp hy
  have ay := parent_iff.mp ha
  have by' := parent_iff.mp hb
  obtain ⟨i,o⟩ := pos _ (nonroot_parent h.1 ay hy) (normal a ay)
  obtain ⟨j,z⟩ := pos _ (nonroot_parent h.1 by' hy) (normal b by')
  exact ⟨i,j,parent_site_cross h ay by' ne o z⟩

lemma no_private_other (obs : p ∈ N.observed) (none : privateSites N p = ∅)
    (hi : i ∈ N.mutated p) : ∃ v ∈ support N i, v ≠ p := by
  by_contra absent
  have eq : support N i = {p} := eq_singleton_iff_unique_mem.mpr
    ⟨mem_support.mpr ⟨obs,hi⟩,fun v hv => by_contra fun ne => absent ⟨v,hv,ne⟩⟩
  have mem : i ∈ privateSites N p := mem_filter.mpr ⟨hi,eq⟩
  rw [none] at mem
  exact notMem_empty _ mem

lemma isolated_parent_subset (iso : Isolated N x p q) (pi : support N i = {x,p})
    (none : privateSites N p = ∅) : N.mutated p ⊆ N.mutated x := by
  intro j jp
  have mem := mem_support.mpr ⟨(pair_mem pi).2.1,jp⟩
  by_contra xj
  obtain ⟨v,hv,ne⟩ := no_private_other (pair_mem pi).2.1 none jp
  have xx : x ∉ support N j := fun z => xj (mem_support.mp z).2
  have c : Cross (support N j) (support N i) := by
    refine ⟨⟨p,mem,by simp [pi]⟩,?_,fun sub => xx (sub (by simp [pi]))⟩
    intro sub
    have vv := sub hv
    rw [pi,mem_insert,mem_singleton] at vv
    exact xx ((vv.resolve_right ne) ▸ hv)
  rcases iso _ _ c with ⟨a,_⟩|⟨a,_⟩ <;> exact xx (by simp [a])

lemma isolated_child_cover (iso : Isolated N x p q) (pi : support N i = {x,p})
    (none : privateSites N x = ∅) : N.mutated x ⊆ N.mutated p ∪ N.mutated q := by
  intro j jx
  have mem := mem_support.mpr ⟨(pair_mem pi).1.1,jx⟩
  by_contra miss
  obtain ⟨v,hv,ne⟩ := no_private_other (pair_mem pi).1.1 none jx
  have np : p ∉ support N j := fun m => miss (mem_union_left _ (mem_support.mp m).2)
  have nq : q ∉ support N j := fun m => miss (mem_union_right _ (mem_support.mp m).2)
  have c : Cross (support N j) (support N i) := by
    refine ⟨⟨x,mem,by simp [pi]⟩,?_,fun sub => np (sub (by simp [pi]))⟩
    intro sub
    have vv := sub hv
    rw [pi,mem_insert,mem_singleton] at vv
    exact np ((vv.resolve_left ne) ▸ hv)
  rcases iso _ _ c with ⟨a,_⟩|⟨a,_⟩
  · exact np (by simp [a])
  exact nq (by simp [a])

end CharacterAnchors
