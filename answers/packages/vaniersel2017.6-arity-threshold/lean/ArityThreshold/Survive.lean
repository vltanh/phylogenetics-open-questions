module
public import ArityThreshold.Hull
@[expose] public noncomputable section
namespace ArityThreshold
open scoped Classical
open Finset Relation

variable {n : ℕ} {M : Net n} {a b c d p q u v z t : Fin M.size} {X : Finset (Fin n)}
    {E F : Edges M.size} {x y : Fin n}

theorem progress_trace (h : Reach suppress (hull M X t) F) : Tracks M.edge F := by
  induction h with
  | refl => exact hull_traces M X t
  | tail _ g ih => exact ih.next g

theorem no_exit {k : ℕ} {R S : Edges k} {a : Fin k} (h : Reach suppress R S)
    (no : ∀ b, ¬ R a b) : ∀ b, ¬ S a b := by
  induction h with
  | refl => exact no
  | tail _ g ih =>
    obtain ⟨p,v,q,_,_,_,i,_,w⟩ := g
    intro b e
    rcases ((w _ _).mp e).2.2 with z|⟨rfl,_⟩
    · exact ih _ z
    exact ih _ ((i _).mpr rfl)

theorem no_entry {k : ℕ} {R S : Edges k} {a : Fin k} (h : Reach suppress R S)
    (no : ∀ b, ¬ R b a) : ∀ b, ¬ S b a := by
  induction h with
  | refl => exact no
  | tail _ g ih =>
    obtain ⟨p,v,q,_,_,_,_,j,w⟩ := g
    intro b e
    rcases ((w _ _).mp e).2.2 with z|⟨_,rfl⟩
    · exact ih _ z
    exact ih _ ((j _).mpr rfl)

theorem survive (A : Fin M.size → Prop)
    (init : ∀ v, A v → Live (hull M X t) v)
    (step : ∀ F, Reach suppress (hull M X t) F → Tracks M.edge F →
      (∀ v, A v → Live F v) → ∀ v, A v → ∀ p q, p ≠ v → v ≠ q →
        (∀ i, F i v ↔ i = p) → (∀ j, F v j ↔ j = q) → False)
    (h : Reach suppress (hull M X t) E) : ∀ v, A v → Live E v := by
  induction h with
  | refl => exact init
  | tail r g ih =>
    obtain ⟨p,v,q,pv,vq,_,i,j,w⟩ := g
    intro a ha
    exact (ih a ha).keep j i pv vq w fun e => step _ r (progress_trace r) ih v
      (e ▸ ha) p q pv vq i j

theorem tip_stays (m : Reduced M) (tx : Reach M.edge t (M.leaf x))
    (ne : M.leaf x ≠ t) (hx : x ∈ X) (h : Reach suppress (hull M X t) E) :
    Live E (M.leaf x) := by
  obtain ⟨u,p,e⟩ := tx.cases_tail.resolve_left ne
  have init := edge_in (at_hull p e .refl hx)
  apply survive (fun v => v = M.leaf x) _ _ h _ rfl
  · rintro v rfl; exact init
  intro F r _ _ v hv _ q _ _ _ out
  subst v
  exact no_exit r (fun _ g => m.2.2.1 x _ g.2.1) q ((out _).mpr rfl)

theorem top_stays (m : Reduced M) (tx : Reach M.edge t (M.leaf x))
    (ne : t ≠ M.leaf x) (hx : x ∈ X) (h : Reach suppress (hull M X t) E) :
    Live E t := by
  apply survive (fun v => v = t) _ _ h _ rfl
  · rintro v rfl; exact hull_live .refl tx hx ne
  intro F r _ _ v hv p _ _ _ inc _
  subst v
  exact no_entry r (fun _ g => m.acy.back g.2.1 g.1) p ((inc _).mpr rfl)

theorem direct {s : ℕ} {E F : Edges s} {a b : Fin s}
    (h : Reach suppress E F) (g : E a b) (l : Live F a) (r : Live F b) : F a b := by
  induction h with
  | refl => exact g
  | @tail G H _ t ih =>
    have w := ih (t.live l) (t.live r)
    obtain ⟨p,v,q,_,_,_,_,_,e⟩ := t
    have ne {i} (h : Live H i) : i ≠ v := by
      rcases h with ⟨_,g⟩|⟨_,g⟩
      · exact ((e _ _).mp g).2.1
      exact ((e _ _).mp g).1
    exact (e _ _).mpr ⟨ne l,ne r,Or.inl w⟩

theorem interval_kept (m : Reduced M) (ab : Reach M.edge a b)
    (start : ∃ p q, M.edge a p ∧ M.edge a q ∧ p ≠ q ∧ Reach M.edge p b ∧ Reach M.edge q b)
    (stop : ∃ p q, M.edge p b ∧ M.edge q b ∧ p ≠ q)
    (closed : ∀ v w, Reach M.edge a v → Reach M.edge v b → v ≠ b → v ≠ a →
      M.edge v w → Reach M.edge w b)
    (hx : x ∈ X) (bx : Reach M.edge b (M.leaf x))
    (ar : Reach M.edge M.root a) (ne : a ≠ b) (h : Reach suppress (hull M X M.root) E)
    (av : Reach M.edge a v) (vb : Reach M.edge v b) : Live E v := by
  let A := fun v => Reach M.edge a v ∧ Reach M.edge v b
  have atip : M.root ≠ M.leaf x := by
    intro e
    obtain ⟨u,au,r⟩ := ab.cases_head.resolve_left ne
    exact m.acy.back au (r.trans (bx.trans (by rw [← e]; exact ar)))
  apply survive A _ _ h _ ⟨av,vb⟩
  · intro u hu
    by_cases ub : u = b
    · subst u
      obtain ⟨i,r,e⟩ := ab.cases_tail.resolve_left ne.symm
      exact edge_in (at_hull (ar.trans r) e bx hx)
    obtain ⟨i,e,r⟩ := hu.2.cases_head.resolve_left ub
    exact edge_out (at_hull (ar.trans hu.1) e (r.trans bx) hx)
  intro F r tr l u hu i j iu uj inc out
  have av := hu.1
  have vb := hu.2
  have top := top_stays m ((ar.trans ab).trans bx) atip hx r
  have uin : ∀ k, M.edge k u → Reach M.edge a k → k = i := by
    intro k e ak
    have ku := ReflTransGen.single e
    exact (inc k).mp (direct r (at_hull (ar.trans ak) e (vb.trans bx) hx)
      (l k ⟨ak,ku.trans vb⟩) (l u hu))
  have both (e : ∃ c d, M.edge c u ∧ M.edge d u ∧ c ≠ d) (ua : u ≠ a) : False := by
    obtain ⟨k,ak,ku⟩ := av.cases_tail.resolve_left ua
    have ai : Reach M.edge a i := (uin k ku ak) ▸ ak
    have ut : u ≠ M.root := fun e => m.acy.back ku (by rw [e]; exact ar.trans ak)
    have hi := tr.right top (l u hu) ut inc
    have allprev (z) (zu : M.edge z u) : z = i := by
      by_cases zi : z = i
      · exact zi
      have tz := m.fromRoot z
      have iz := ((hi.split z).resolve_right (fun g => g (free_edge zu zi iu.symm))).bounds tz
      exact uin _ zu (ai.trans iz.2)
    obtain ⟨c,d,cu,du,cd⟩ := e
    exact cd ((allprev _ cu).trans (allprev _ du).symm)
  by_cases ub : u = b
  · subst u; exact both stop ne.symm
  have only (c) (uc : M.edge u c) (cb : Reach M.edge c b) : c = j :=
    (out c).mp (direct r (at_hull (ar.trans av) uc (cb.trans bx) hx)
      (l u hu) (l c ⟨av.tail uc,cb⟩))
  by_cases ua : u = a
  · subst u
    obtain ⟨c,d,g,k,cd,s,t⟩ := start
    exact cd ((only _ g s).trans (only _ k t).symm)
  have outpair : ∃ c d, M.edge u c ∧ M.edge u d ∧ c ≠ d := by
    obtain ⟨k,e,_⟩ := vb.cases_head.resolve_left ub
    exact (m.2.2.2.2.1 u (m.internal e)).resolve_right fun z => both z ua
  have alone (c) (uc : M.edge u c) : c = j := only _ uc (closed u c av vb ub ua uc)
  obtain ⟨c,d,g,j,cd⟩ := outpair
  exact cd ((alone _ g).trans (alone _ j).symm)

end ArityThreshold
