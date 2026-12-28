module

public import AllLevelsAPX.Plan

@[expose] public section

noncomputable section
namespace AllLevelsAPX
open Finset
open scoped Classical BigOperators

variable {N : Network} {k n a x i j p c m : ℕ} {f r : ℕ → ℕ} {S : Arcs}

theorem Bud.preserve (w : Bud N n k p) (h : reaches S a c) :
    reaches (w.refineEdges S) a c := by
  induction h with
  | refl => exact .refl
  | @tail x y _ e ih =>
    by_cases eq : (x,y) = (w.u,p)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact (ih.tail (mem_insert_self ..)).tail w.bp_mem
    · exact ih.tail (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
        (mem_erase.mpr ⟨eq,e⟩))))

theorem Stage.project_grow (A : Stage k n f r N) (assign : Assignment k n f)
    (w : Bud N n k p) (hj : j < n) (fj : f j = f n)
    (at_j : p = N.leaf j ∨ f j = slotZ k ∧ p = A.port j) :
    ClusterMap k (n+1) f w.grow := by
  intro S sw
  obtain ⟨R,sr,proj⟩ := A.projects S sw
  refine ⟨w.refineEdges R,w.sw_refine sr,?_⟩
  intro y hy two
  obtain ⟨v,hv,reach⟩ := proj y hy two
  refine ⟨w.site v,w.site_live hv,?_⟩
  intro i hi
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h|eq
  · rw [w.old_label h,w.reaches_old sr hv (label_tip A.valid h).1]
    exact reach i h
  · rw [eq,w.new_label,w.reaches_new sr hv,← fj,← reach j hj]
    rcases at_j with e | ⟨rail,e⟩
    · rw [e]
    rw [e]
    have not_tip : v ≠ N.leaf j := by
      obtain ⟨a,ha,b,hb,ne,va,vb⟩ := two
      obtain ⟨u,hu,fu⟩ := assign.2 a ha
      obtain ⟨t,ht,ft⟩ := assign.2 b hb
      have pu := (reach u hu).mpr (fu ▸ va)
      have pt := (reach t ht).mpr (ft ▸ vb)
      intro eq
      rw [eq] at pu pt
      have ju := A.valid.2.2.2.2.1 (mem_range.mpr hj) (mem_range.mpr hu)
        (tip_stop A.valid hj (sr.path pu))
      have jt := A.valid.2.2.2.2.1 (mem_range.mpr hj) (mem_range.mpr ht)
        (tip_stop A.valid hj (sr.path pt))
      exact ne (fu.symm.trans ((congrArg f (ju.symm.trans jt)).trans ft))
    have edge := (A.exit j hj rail).2.2
    have arc : Rail N (A.port j) (N.leaf j) := .single ⟨edge,A.tip hj⟩
    constructor
    · exact fun h => h.trans (arc.on_switch A.valid.1 sr)
    · intro h
      obtain ⟨x,hx,xj⟩ := h.cases_tail.resolve_left not_tip.symm
      rwa [only_source (A.tip hj) (sr.edge xj) edge] at hx

theorem Stage.branch_off (A : Stage k n f r N) (assign : Assignment k n f)
    (hj : j < n) (fj : f j = f n) (away : f n ≠ slotZ k) :
    ∃ N, Nonempty (Stage k (n+1) f r N) := by
  obtain ⟨w⟩ := bud_exists A.valid (label_tip A.valid hj).1 (A.tip hj)
  have old (i : ℕ) (hi : i < n+1) (fi : f i = slotZ k) : i < n := by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h|eq
    · exact h
    · exact (away (eq ▸ fi)).elim
  refine ⟨w.grow,⟨⟨A.port,w.extended A.B,w.valid_grow A.core,w.core A.core,
    ?_,?_,?_,?_,A.project_grow assign w hj fj (Or.inl rfl)⟩⟩⟩
  · intro i hi fi
    have h := old i hi fi
    obtain ⟨live,deg,edge⟩ := A.exit i h fi
    refine ⟨w.extends_set live,(w.old_degrees (A.core.blob.2.1 live)).1.trans deg,?_⟩
    rw [w.old_label h]
    apply w.keep edge
    intro eq
    have e := A.valid.2.2.2.2.1 (mem_range.mpr h) (mem_range.mpr hj) (Prod.mk.inj eq).2
    exact away (fj.symm.trans ((congrArg f e.symm).trans fi))
  · obtain ⟨i,hi,fi,first⟩ := A.first
    exact ⟨i,by omega,fi,fun a ha fa => w.rail (first _ (old a ha fa) fa)⟩
  · intro i hi a ha fi fa lt
    obtain ⟨path,ne⟩ := A.serial i (old i hi fi) a (old a ha fa) fi fa lt
    exact ⟨w.rail path,ne⟩
  · obtain ⟨S,sw,enter⟩ := A.enters
    refine ⟨w.refineEdges S,w.sw_refine sw,?_⟩
    intro i hi x hx fi fx
    have h := old i hi fi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hx with g|eq
    · rw [w.old_label g]
      exact w.preserve (enter i h _ g fi fx)
    · rw [eq,w.new_label]
      have ne : A.port i ≠ N.leaf j := fun e =>
        A.core.excludes_tip A.valid hj (e ▸ (A.exit i h fi).1)
      have hv := A.core.blob.2.1 (A.exit i h fi).1
      have hit := (w.reaches_new sw hv).mpr (enter i h _ hj fi (fj.trans (eq ▸ fx)))
      simpa only [Bud.site,ite_eq_right ne] using hit

theorem Stage.branch_rail (A : Stage k n f r N) (assign : Assignment k n f)
    (fn : f n = slotZ k) (first : ∀ i < n, f i = slotZ k → r n ≤ r i) :
    ∃ N, Nonempty (Stage k (n+1) f r N) := by
  obtain ⟨j,hj,fj,head⟩ := A.first
  obtain ⟨pos,deg,_⟩ := A.exit j hj fj
  obtain ⟨w⟩ := bud_exists A.valid (A.core.blob.2.1 pos) deg
  let port := fun i => if i = n then w.b else A.port i
  have pp (i : ℕ) (h : i < n) : port i = A.port i := by simp [port,h.ne]
  have atn : port n = w.b := by simp [port]
  have span (i : ℕ) (hi : i < n) (fi : f i = slotZ k) :
      Rail w.grow w.b (A.port i) :=
    .head ⟨w.bp,(w.old_degrees w.dest).1.trans deg⟩ (w.rail (head i hi fi))
  refine ⟨w.grow,⟨⟨port,w.extended A.B,w.valid_grow A.core,w.core A.core,?_,?_,?_,?_,
    A.project_grow assign w hj (fj.trans fn.symm) (Or.inr ⟨fj,rfl⟩)⟩⟩⟩
  · intro i hi fi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h|eq
    · obtain ⟨live,d,edge⟩ := A.exit i h fi
      rw [pp _ h,w.old_label h]
      exact ⟨w.extends_set live,(w.old_degrees (A.core.blob.2.1 live)).1.trans d,
        w.keep edge (fun e => A.core.excludes_tip A.valid h ((Prod.mk.inj e).2.symm ▸ pos))⟩
    · rw [eq,atn,w.new_label]
      exact ⟨w.b_mem pos,w.fresh_degrees.1,w.bt⟩
  · refine ⟨n,by omega,fn,?_⟩
    intro i hi fi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h|eq
    · rw [atn,pp _ h]; exact span i h fi
    · rw [eq]; exact .refl
  · intro i hi a ha fi fa lt
    have l : a < n := by
      rcases Nat.lt_succ_iff_lt_or_eq.mp ha with h|eq
      · exact h
      rw [eq] at lt
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with g|e
      · exact (lt.not_ge (first i g fi)).elim
      · exact (lt.ne (congrArg r e)).elim
    rw [pp _ l]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h|eq
    · obtain ⟨path,ne⟩ := A.serial i h a l fi fa lt
      rw [pp _ h]; exact ⟨w.rail path,ne⟩
    · rw [eq,atn]
      exact ⟨span a l fa,w.nb (A.core.blob.2.1 (A.exit a l fa).1)⟩
  · obtain ⟨S,sw,enter⟩ := A.enters
    refine ⟨w.refineEdges S,w.sw_refine sw,?_⟩
    intro i hi x hx fi fx
    have l : x < n := by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hx with h|eq
      · exact h
      subst x
      have ne : slotX k ≠ slotZ k := by
        by_cases hk : 1 ≤ k
        · exact (slots hk).2.2.2.2.2
        · have : k = 0 := by omega
          subst k
          decide
      exact (ne (fx.symm.trans fn)).elim
    rw [w.old_label l]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h|eq
    · rw [pp _ h]
      exact w.preserve (enter i h x l fi fx)
    · rw [eq,atn]
      exact .head w.bp_mem (w.preserve (enter j hj x l fj fx))

end AllLevelsAPX
