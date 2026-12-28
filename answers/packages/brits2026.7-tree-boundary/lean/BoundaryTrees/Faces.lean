module

public import BoundaryTrees.Classes
public import BoundaryTrees.Support

set_option autoImplicit false

@[expose] public section

namespace BoundaryTrees
noncomputable section
open Finset

variable {X : Type} {N M : Network X} {D : Law} {p : Bool}
    {c : N.Core} {d : M.Core} {r t : X → Character} {i j : Fin N.count}

variable [Fintype X] [DecidableEq X] {s : Finset X} {Q : Signal X}
    {a b : Finset X → Spectrum} {E F : Finset (Finset X)}

lemma blind_split (u : N.valid D p c) (m : N.blind s) :
    splitSpectrum (N.core c) s = identity := by
  rw [← split_one s,split_eq]
  intro h z
  rw [Proof.scores _ _ _ _ u]
  have q : atom s h ∉ N.profiles := by
    rw [in_profiles]
    rintro ⟨i,f,b⟩
    obtain ⟨x,l,y,n,e⟩ := m i
    have j : atom s h x = atom s h y := by rw [← b,Function.comp_apply,Function.comp_apply,e]
    exact z (by simpa [atom,l,n] using j)
  rw [missed q]
  simp [index,walsh,one]

/-- `lem:blind` A split exclusive to one model and invisible to both block systems
must have identity channel. -/
theorem Proof.blind {X : Type} [Fintype X] [DecidableEq X]
    (N M : Network X) (D : Law) (p : Bool) (c : N.Core) (d : M.Core)
    (u : N.valid D p c) (v : M.valid D p d) (a b : Finset X → Spectrum)
    (ha : D.channels N.free a) (hb : D.channels M.free b)
    (k : N.mixture c a = M.mixture d b) (s : Finset X) (h : s ∈ N.free \ M.free)
    (i : N.blind s) (j : M.blind s) : a s = identity := by
  rw [Proof.mix,Proof.mix] at k
  have e := ((Proof.contrast _ _ u.healthy_core v.healthy_core _ _ _ _ (ha.trimmed N.proper)
    (hb.trimmed M.proper)).mp k).2 s (mem_union_left _ (mem_sdiff.mp h).1)
  funext t
  rw [e,correction,blind_split u i,blind_split v j,(hb s).out (mem_sdiff.mp h).2]
  simp [identity]

lemma prune_iff (z : D.strict = false) :
    Q ∈ (N.prune E).image D p ↔ ∃ c a, N.valid D p c ∧ D.channels N.free a ∧
      (∀ s ∈ E, a s = identity) ∧ Q = N.mixture c a := by
  have e (c : N.Core) (a : Finset X → Spectrum) (m : ∀ s ∈ E, a s = identity) :
      (N.prune E).mixture c a = N.mixture c a := by
    erw [Proof.mix (N.prune E),Proof.mix N]
    funext g
    change extend (N.core c) (N.free \ E) a g = _
    rw [extend,extend]
    congr 1
    refine prod_subset sdiff_subset (fun s hs q => ?_)
    rw [m _ (by by_contra f;exact q (mem_sdiff.mpr ⟨hs,f⟩))]
    rfl
  constructor
  · rintro ⟨c,a,v,h,rfl⟩
    change D.channels (N.free \ E) a at h
    have u (s) (f : s ∈ E) := (h s).out (fun g => (mem_sdiff.mp g).2 f)
    refine ⟨c,a,v,fun s => ?_,u,e c a u⟩
    by_cases q : s ∈ E
    · rw [u _ q,Law.admits]
      split
      · exact Law.accept_id z
      rfl
    simpa [Law.admits,q] using h s
  rintro ⟨c,a,v,h,m,rfl⟩
  refine ⟨c,a,v,fun s => ?_,(e c a m).symm⟩
  change D.admits (N.free \ E) s (a s)
  by_cases q : s ∈ E
  · simp [Law.admits,q,m _ q]
  simpa [Law.admits,q] using h s

lemma prune_inter (z : D.strict = false) (e : E ⊆ N.free \ M.free)
    (f : ∀ s ∈ E, N.blind s ∧ M.blind s)
    (u : Q ∈ N.image D p) (v : Q ∈ M.image D p) : Q ∈ (N.prune E).image D p := by
  obtain ⟨c,a,k,l,j⟩ := u
  obtain ⟨d,b,w,m,y⟩ := v
  exact (prune_iff z).mpr ⟨c,a,k,l,fun s hs =>
    Proof.blind N M _ _ c d k w a b l m (j.symm.trans y) s (e hs) (f _ hs).1 (f _ hs).2,j⟩

/-- `thm:faces` Exclusive invisible splits can be erased from both network models
without changing their boundary intersection. -/
theorem Proof.faces {X : Type} [Fintype X] [DecidableEq X] (N M : Network X)
    (D : Law) (p : Bool) (E F : Finset (Finset X))
    (e : E ⊆ N.free \ M.free) (f : F ⊆ M.free \ N.free)
    (h : ∀ s ∈ E ∪ F, N.blind s ∧ M.blind s) (z : D.strict = false) :
    N.image D p ∩ M.image D p = (N.prune E).image D p ∩ (M.prune F).image D p := by
  ext Q
  constructor
  · rintro ⟨u,v⟩
    exact ⟨prune_inter z e (fun s l => h s (mem_union_left _ l)) u v,
      prune_inter z f (fun s l => (h s (mem_union_right _ l)).symm) v u⟩
  rintro ⟨u,v⟩
  obtain ⟨c,a,k,l,_,j⟩ := (prune_iff z).mp u
  obtain ⟨d,b,w,m,_,y⟩ := (prune_iff z).mp v
  exact ⟨⟨c,a,k,l,j⟩,d,b,w,m,y⟩

/-- `cor:newface` With such a split present, the entire intersection is new. -/
theorem Proof.new_face {X : Type} [Fintype X] [DecidableEq X]
    (N M : Network X) (D : Law) (p : Bool) (s : Finset X)
    (h : s ∈ N.free \ M.free) (i : N.blind s) (j : M.blind s) :
    N.additional M D p = N.image D.boundary p ∩ M.image D.boundary p := by
  have dis : N.image D.interior p ∩ M.image D.interior p = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro Q ⟨⟨c,a,u,k,rfl⟩,d,b,v,l,m⟩
    have g := ((k s).in (mem_sdiff.mp h).1).2 rfl 1 char_ne
    rw [Proof.blind N M _ _ c d u v a b k l m s h i j] at g
    exact g.ne rfl
  rw [Network.additional,dis,Set.sdiff_empty]

end
end BoundaryTrees
