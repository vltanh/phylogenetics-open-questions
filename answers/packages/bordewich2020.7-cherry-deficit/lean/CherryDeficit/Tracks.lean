module
public import CherryDeficit.Balance
@[expose] public noncomputable section
namespace CherryDeficit
open Finset

structure Tracks (X : Finset ℕ) (N : Network) where
  height : ℕ → ℕ
  next : ℕ → ℕ
  tip : ℕ → ℕ
  top : ℕ → ℕ
  rises : ∀ u v, (u,v) ∈ N.arcs → height u < height v
  stay : ∀ u ∈ N.verts, u ∉ X → (u,next u) ∈ N.arcs ∧ (before N.arcs (next u)).card = 1
  onTip : ∀ u ∈ N.verts, tip u ∈ X
  fixed : ∀ x ∈ X, tip x = x
  follows : ∀ u ∈ N.verts, tip (next u) = tip u
  rank : ∀ u ∈ N.verts, height (top (tip u)) ≤ height u
  starts : ∀ u v, (u,v) ∈ N.arcs → v ≠ next u → top (tip v) = v

theorem stabilize {V : Finset ℕ} (f w : ℕ → ℕ)
    (down : ∀ v ∈ V, f v ∈ V ∧ (f v = v ∨ w (f v) < w v)) :
    ∃ tip : ℕ → ℕ, (∀ v ∈ V, tip v ∈ V ∧ f (tip v) = tip v ∧ w (tip v) ≤ w v) ∧
      (∀ v ∈ V, tip (f v) = tip v) ∧
      (∀ v ∈ V, f v = v → tip v = v) ∧
      ∀ g : ℕ → ℕ, (∀ v ∈ V, g (f v) = g v) → ∀ v ∈ V, g (tip v) = g v := by
  let n := V.sup w
  have iter (k v : ℕ) (m : v ∈ V) :
      f^[k] v ∈ V ∧ w (f^[k] v) ≤ w v ∧ (f (f^[k] v) = f^[k] v ∨ w (f^[k] v)+k ≤ w v) := by
    induction k with
    | zero => simp [m]
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨p,b,e⟩ := ih
      obtain ⟨a,d⟩ := down _ p
      refine ⟨a,?_,?_⟩
      · rcases d with h|h
        · rwa [h]
        exact h.le.trans b
      rcases d with h|h
      · exact .inl (by rw [h];exact h)
      exact .inr (by have := e.resolve_left (fun e => h.ne (congrArg w e));omega)
  have fin (v) (m : v ∈ V) : f (f^[n+1] v) = f^[n+1] v :=
    (iter (n+1) v m).2.2.resolve_right (by have z : w v ≤ n := le_sup m;omega)
  refine ⟨f^[n+1],fun v m => ⟨(iter _ _ m).1,fin v m,(iter _ _ m).2.1⟩,?_,?_,?_⟩
  · intro v m
    rw [←Function.iterate_succ_apply,Function.iterate_succ_apply',fin v m]
  · intro v _ fv;exact Function.iterate_fixed fv _
  intro g keep v m
  suffices ∀ k : ℕ, g (f^[k] v) = g v from this _
  intro k
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',keep _ (iter k _ m).1,ih]

variable {X : Finset ℕ} {N : Network}

theorem tracking (h : TreeChild X N) : Nonempty (Tracks X N) := by
  classical
  obtain ⟨r,rise⟩ := h.2.2.2.2.1
  choose! nxt prop one using h.2.2.2.2.2.2
  let f := fun u => if u ∈ X then u else nxt u
  have stay (u) (m : u ∈ N.verts) (e : u ∉ X) :
      (u,f u) ∈ N.arcs ∧ (before N.arcs (f u)).card = 1 := by
    simp only [f,ite_eq_right e];exact ⟨in_after.mp (prop _ m e),one _ m e⟩
  let w := fun u => N.verts.sup r - r u
  have down (v) (m : v ∈ N.verts) : f v ∈ N.verts ∧ (f v = v ∨ w (f v) < w v) := by
    by_cases a : v ∈ X
    · simp [f,a,m]
    have z := (stay v m a).1
    have p := (h.arcs z).2
    have b : r v < r (f v) := rise _ z
    have := le_sup (f:=r) p
    exact ⟨p,.inr (by unfold w;omega)⟩
  obtain ⟨tip,good,along,fixF,invar⟩ := stabilize f w down
  have endX (v) (m : v ∈ N.verts) : tip v ∈ X := by
    obtain ⟨p,q,_⟩ := good _ m
    by_contra a
    have k := (stay _ p a).1
    rw [q] at k
    exact lt_irrefl (r (tip v)) (rise _ k)
  have fixed (x) (m : x ∈ X) : tip x = x := by
    exact fixF _ (h.1 m) (by simp [f,m])
  let pred := fun v u => u ∈ N.verts ∧ u ∉ X ∧ f u = v
  let back := fun v => if a : ∃ u, pred v u then a.choose else v
  have up (v) (m : v ∈ N.verts) : back v ∈ N.verts ∧ (back v = v ∨ r (back v) < r v) := by
    unfold back; split
    next a =>
      obtain ⟨p,e,t⟩ := a.choose_spec
      have z := (stay _ p e).1
      rw [t] at z
      exact ⟨p,.inr (rise _ z)⟩
    exact ⟨m,.inl rfl⟩
  obtain ⟨top,topok,step,fixB,_⟩ := stabilize back r up
  have uniq (u) (m : u ∈ N.verts) (e : u ∉ X) (v) (p : (v,f u) ∈ N.arcs) : v = u := by
    obtain ⟨a,b⟩ := stay u m e
    obtain ⟨i,eq⟩ := card_eq_one.mp b
    exact (mem_singleton.mp (eq ▸ in_before.mpr p)).trans (mem_singleton.mp (eq ▸ in_before.mpr a)).symm
  have keep (u) (m : u ∈ N.verts) : top (f u) = top u := by
    by_cases e : u ∈ X
    · simp [f,e]
    have ex : ∃ v, pred (f u) v := ⟨u,m,e,rfl⟩
    have q : back (f u) = u := by
      rw [show back (f u) = ex.choose by simp [back,ex]]
      have p := (stay _ ex.choose_spec.1 ex.choose_spec.2.1).1
      rw [ex.choose_spec.2.2] at p
      exact uniq u m e _ p
    exact (step _ (down _ m).1).symm.trans (congrArg top q)
  have tiptop := invar top keep
  refine ⟨⟨r,f,tip,top,fun _ _ a => rise _ a,stay,endX,fixed,along,?_,?_⟩⟩
  · intro u m;rw [tiptop _ m];exact (topok _ m).2.2
  intro u v a ne
  have mv := (h.arcs a).2
  rw [tiptop _ mv]
  have z : ¬∃ i, pred v i := by
    rintro ⟨i,m,e,rfl⟩
    exact ne (congrArg f (uniq i m e _ a).symm)
  have t : back v = v := by simp [back,z]
  exact fixB v mv t

end CherryDeficit
