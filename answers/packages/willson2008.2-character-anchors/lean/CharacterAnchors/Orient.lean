module

public import CharacterAnchors.Pools

set_option autoImplicit false

@[expose] public section

namespace CharacterAnchors

open Finset Relation

variable {n : ℕ} {N : Network n} {x p q u c d : Fin n} {i j : ℕ}

lemma nonroot_parent (g : GraphAxioms N) (e : Arc N p x) (hx : Hybrid N x) : p ≠ N.root := by
  obtain ⟨q,qx,ne⟩ := parent_pair hx e
  rintro rfl
  exact distinct_parents g e qx ne.symm (g.1 q).1

theorem separationActive {n : ℕ} {N : Network n} (g : GraphAxioms N)
    (pos : PositiveNormals N) (sep : SeparatedParents N) : ActiveParents N :=
  fun _ _ e hh => pos _ (nonroot_parent g e hh) (sep _ _ e hh).1

lemma active_obstruction (h : SimpleHomoplasy N) (act : ActiveParents N)
    (e : Arc N u d) (hd : Hybrid N d) (path : NormalPath N d p)
    (ux : NormalPath N u x) (sub : N.mutated p ⊆ N.mutated x) : False := by
  obtain ⟨v,vd,ne⟩ := parent_pair hd e
  obtain ⟨k,o⟩ := act _ _ vd hd
  have vx := origin_ancestor h o (sub (passed h path (immediate h o vd)))
  rcases normal_cut ux vx with vu | ⟨uv,_⟩
  · exact distinct_parents h.1 vd e ne vu
  exact distinct_parents h.1 e vd ne.symm (normal_path_anc uv)

theorem orientPair {n : ℕ} {N : Network n} {x p : Fin n} {i : ℕ}
    (h : SimpleHomoplasy N) (pos : PositiveNormals N) (act : ActiveParents N)
    (hs : support N i = {x,p}) (sub : N.mutated p ⊂ N.mutated x) :
    i ∈ N.origin p := by
  have ne : x ≠ p := by rintro rfl; exact sub.2 le_rfl
  obtain ⟨u,o,_⟩ := trace_site h (pair_mem hs).1.2
  by_cases obs : u ∈ N.observed
  · have mem := mem_support.mpr ⟨obs,h.2.1 _ o⟩
    rw [hs,mem_insert,mem_singleton] at mem
    rcases mem with eq | eq
    · subst u
      obtain ⟨d,_,xd,path⟩ := pair_child h ne.symm (swap_pair hs) o
      by_cases hd : Normal N d
      · exact (sub.2 (passed h (.head ⟨xd,hd⟩ path))).elim
      exact (active_obstruction h act xd (Nat.lt_of_not_ge hd) path .refl sub.1).elim
    exact eq ▸ o
  obtain ⟨c,d,uc,ud,cd,r,s,norm⟩ := hidden_pair h hs o obs
  by_cases hd : Normal N d
  · have np : Normal N p := by
      by_cases dp : d = p
      · exact dp ▸ hd
      exact normal_last s dp
    have pr : p ≠ N.root := by
      intro eq
      exact backward h.1 ud ((normal_path_anc s).trans (by rw [eq];exact (h.1.1 u).1))
    obtain ⟨k,ok⟩ := pos _ pr np
    have px := origin_ancestor h ok (sub.1 (h.2.1 _ ok))
    exact (separate_branch h.1 ud uc cd.symm r ((normal_path_anc s).trans px)).elim
  exact (active_obstruction h act ud (Nat.lt_of_not_ge hd) s
    (.head ⟨uc,norm.resolve_right hd⟩ r) sub.1).elim

lemma other_missing (pi : support N i = {x,p}) (qj : support N j = {x,q})
    (xp : x ≠ p) (pq : p ≠ q) : j ∉ N.mutated p := by
  intro jp
  have mem := mem_support.mpr ⟨(pair_mem pi).2.1,jp⟩
  rw [qj,mem_insert,mem_singleton] at mem
  exact pq (mem.resolve_left xp.symm)

lemma unique_double (pi : support N i = {x,p}) (qj : support N j = {x,q})
    (pq : p ≠ q) (hu : u ∈ N.observed) (iu : i ∈ N.mutated u) (ju : j ∈ N.mutated u) :
    u = x := by
  have a := mem_support.mpr ⟨hu,iu⟩
  have b := mem_support.mpr ⟨hu,ju⟩
  rw [pi,mem_insert,mem_singleton] at a
  rw [qj,mem_insert,mem_singleton] at b
  by_contra ne
  exact pq ((a.resolve_left ne).symm.trans (b.resolve_left ne))

lemma origin_carriers (h : SimpleHomoplasy N) (px : Anc N p x)
    (xp : x ≠ p) (o : i ∈ N.origin x) : i ∉ N.mutated p :=
  fun mem => xp (antisymmetric h.1 (origin_ancestor h o mem) px)

lemma resolved_pair (h : SimpleHomoplasy N) (pos : PositiveNormals N)
    (act : ActiveParents N) (xp : x ≠ p) (pq : p ≠ q)
    (pi : support N i = {x,p}) (qj : support N j = {x,q})
    (sub : N.mutated p ⊆ inherited N x) :
    i ∈ N.origin p ∧ Anc N p x := by
  have less : N.mutated p ⊂ N.mutated x := by
    refine ⟨fun _ t => (mem_sdiff.mp (sub t)).1,?_⟩
    exact fun bad => other_missing pi qj xp pq (bad (pair_mem qj).1.2)
  have o := orientPair h pos act pi less
  exact ⟨o,origin_ancestor h o (pair_mem pi).1.2⟩

lemma cannot_branch (h : SimpleHomoplasy N) (act : ActiveParents N)
    (pi : support N i = {x,p}) (qj : support N j = {x,q}) (pq : p ≠ q)
    (e : Arc N u d) (no : ¬ (N.origin u).Nonempty)
    (iu : i ∈ N.mutated u) (ju : j ∈ N.mutated u) : Anc N d x := by
  have nd : Normal N d := by
    by_contra hd
    exact no (act _ _ e (Nat.lt_of_not_ge hd))
  obtain ⟨a,ha,r⟩ := h.1.2.2.2.2 d
  have ua : NormalPath N u a := .head ⟨e,nd⟩ r
  have eq := unique_double pi qj pq ha (passed h ua iu) (passed h ua ju)
  exact eq ▸ normal_path_anc r

lemma parent_forced_hybrid (h : SimpleHomoplasy N) (act : ActiveParents N)
    (xp : x ≠ p) (xq : x ≠ q) (pq : p ≠ q)
    (pi : support N i = {x,p}) (qj : support N j = {x,q})
    (o : i ∈ N.origin p) (z : j ∈ N.origin q)
    (cover : inherited N x ⊆ N.mutated p ∪ N.mutated q) : Hybrid N x := by
  have px := origin_ancestor h o (pair_mem pi).1.2
  have qx := origin_ancestor h z (pair_mem qj).1.2
  rcases px.cases_tail with eq | ⟨t,pt,tx⟩
  · exact (xp eq).elim
  by_contra neg
  have nx : Normal N x := Nat.le_of_lt_succ (Nat.lt_of_not_ge neg)
  have all := h.2.2.2.2.2.1 _ _ tx nx
  have it := (mem_union.mp (all ▸ (pair_mem pi).1.2 : i ∈ N.mutated t ∪ N.origin x)).resolve_right
    (fun bad => xp (origin_unique h bad o))
  have jt := (mem_union.mp (all ▸ (pair_mem qj).1.2 : j ∈ N.mutated t ∪ N.origin x)).resolve_right
    (fun bad => xq (origin_unique h bad z))
  have qt := origin_ancestor h z jt
  have tp : t ≠ p := by
    intro eq
    exact other_missing pi qj xp pq (eq ▸ jt)
  have tq : t ≠ q := by
    intro eq
    exact other_missing qj pi xq pq.symm (eq ▸ it)
  have no : ¬ (N.origin t).Nonempty := by
    rintro ⟨k,ok⟩
    have old : k ∈ inherited N x := by
      refine mem_sdiff.mpr ⟨immediate h ok tx,?_⟩
      intro priv
      have fromX := ((privateAtLeaf h (pair_mem pi).1.1).mp (mem_filter.mp priv).2).2
      exact edge_ne h.1 tx (origin_unique h ok fromX)
    rcases mem_union.mp (cover old) with l | r
    · exact origin_carriers h pt tp ok l
    exact origin_carriers h qt tq ok r
  have hidden : t ∉ N.observed := fun ht => edge_ne h.1 tx (unique_double pi qj pq ht it jt)
  obtain ⟨d,hd,ne⟩ := exists_mem_ne (two_children h.1 hidden) x
  exact distinct_children h.1 (child_iff.mp hd) tx ne
    (cannot_branch h act pi qj pq (child_iff.mp hd) no it jt)

end CharacterAnchors
