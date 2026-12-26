module
public import ArityThreshold.Trace
@[expose] public noncomputable section
namespace ArityThreshold
open scoped Classical
open Finset Relation

variable {n : ℕ} {M : Net n} {a b c d p q u v z t : Fin M.size} {X : Finset (Fin n)}
    {E F : Edges M.size} {x y : Fin n}

theorem Reduced.fromRoot (m : Reduced M) (a) : Reach M.edge M.root a := m.1 a
theorem Reduced.acy (m : Reduced M) : DAG M.edge := m.2.1
theorem Reduced.below (m : Reduced M) (a) : ∃ x, Reach M.edge a (M.leaf x) := m.2.2.2.1 a

theorem Reduced.internal (m : Reduced M) (e : M.edge a b) (i) : M.leaf i ≠ a := by
  rintro rfl
  exact m.2.2.1 _ _ e

theorem Hit.before {s : ℕ} {E : Edges s} {a b u v : Fin s}
    (h : Hit E a b u) (acy : DAG E) (uv : Reach E u v) (vb : Reach E v b) :
    Hit E a v u := by
  by_cases e : v = u
  · subst v; exact hit_end _ _ _
  exact (h.split v).resolve_right fun g => e (acy.anti (g.bounds vb).1 uv)

theorem Hit.join {s : ℕ} {E : Edges s} {a b u v : Fin s}
    (h : Hit E a v u) (g : Hit E a b v) : Hit E a b u := by
  intro f
  apply g
  have av : a ≠ v := by
    rintro rfl
    exact h ⟨f.1,f.1,.refl⟩
  have aux (c) (w : Reach (fun i j => E i j ∧ i ≠ u ∧ j ≠ u) a c) : Free E v a c := by
    induction w with
    | refl => exact ⟨av,av,.refl⟩
    | @tail i j r t ih =>
      have jv : j ≠ v := by
        rintro rfl
        exact h ⟨f.1,t.2.2,r.tail t⟩
      exact ih.join (free_edge t.1 ih.2.1 jv)
  exact aux _ f.2.2

theorem Reduced.root_pair (m : Reduced M) (x : Fin n) :
    ∃ y, ∀ v, Hit M.edge M.root (M.leaf x) v → Hit M.edge M.root (M.leaf y) v →
      v = M.root := by
  by_cases e : M.root = M.leaf x
  · refine ⟨x,fun v h _ => ?_⟩
    obtain ⟨u,w⟩ := h.bounds (m.fromRoot _)
    rw [← e] at w
    exact m.acy.anti w u
  obtain ⟨p,pr,hp,low⟩ := m.acy.earliest (m.fromRoot _) e
  have fail : ¬ ∀ z, Hit M.edge M.root (M.leaf z) p :=
    fun h => pr (m.2.2.2.2.2 p h)
  push Not at fail
  obtain ⟨y,hy⟩ := fail
  refine ⟨y,fun v vx vy => ?_⟩
  by_contra vr
  have pv := low _ vr vx
  exact hy ((hp.before m.acy pv (vx.bounds (m.fromRoot _)).2).join vy)

theorem at_hull (ti : Reach M.edge t a) (e : M.edge a b)
    (bx : Reach M.edge b (M.leaf x)) (hx : x ∈ X) : hull M X t a b :=
  ⟨ti,e,x,hx,bx⟩

theorem hull_live (ta : Reach M.edge t a) (ax : Reach M.edge a (M.leaf x))
    (hx : x ∈ X) (ne : a ≠ M.leaf x) : Live (hull M X t) a := by
  obtain ⟨i,e,r⟩ := ax.cases_head.resolve_left ne
  exact edge_out (at_hull ta e r hx)

theorem hull_traces (M : Net n) (X : Finset (Fin n)) (t : Fin M.size) :
    Tracks M.edge (hull M X t) := by
  refine ⟨fun _ _ h => .single h.2.1,?_⟩
  intro a b ha hb z f
  have ta : Reach M.edge t a := by
    rcases ha with ⟨_,h⟩|⟨_,h⟩
    · exact h.1.tail h.2.1
    exact h.1
  have bx : ∃ x ∈ X, Reach M.edge b (M.leaf x) := by
    rcases hb with ⟨_,h⟩|⟨_,h⟩
    · exact h.2.2
    obtain ⟨x,hx,v⟩ := h.2.2
    exact ⟨x,hx,v.head h.2.1⟩
  obtain ⟨x,hx,bx⟩ := bx
  refine ⟨f.1,f.2.1,?_⟩
  obtain ⟨_,_,r⟩ := f
  clear hb
  induction r with
  | refl => exact .refl
  | @tail u v r h ih =>
    have au : Reach M.edge a u := ReflTransGen.mono (fun _ _ e => e.1) _ _ r
    exact (ih (bx.head h.1) h.2.1).tail ⟨at_hull (ta.trans au) h.1 bx hx,h.2⟩

end ArityThreshold
