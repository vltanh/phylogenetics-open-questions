module
public import ArityThreshold.Forks
@[expose] public noncomputable section
namespace ArityThreshold
open scoped Classical
open Finset Relation

variable {n : ℕ} {M : Net n} {a b c d p q u v z t : Fin M.size} {X : Finset (Fin n)}
    {E F : Edges M.size} {x y : Fin n}

theorem Hit.suffix {s : ℕ} {E : Edges s} {a b u v : Fin s}
    (h : Hit E v b u) (g : Hit E a b v) : Hit E a b u := by
  intro f
  apply g
  have bv : b ≠ v := by
    rintro rfl
    exact h ⟨f.2.1,f.2.1,.refl⟩
  have aux (c) (w : Reach (fun i j => E i j ∧ i ≠ u ∧ j ≠ u) c b) : Free E v c b := by
    induction w using ReflTransGen.head_induction_on with
    | refl => exact ⟨bv,bv,.refl⟩
    | @head i j t r ih =>
      have iv : i ≠ v := by
        rintro rfl
        exact h ⟨t.2.1,f.2.1,r.head t⟩
      exact (free_edge t.1 iv ih.1).join ih
  exact aux _ f.2.2

theorem first_children (m : Reduced M)
    (stop : ∃ p q, M.edge p b ∧ M.edge q b ∧ p ≠ q)
    (dom : Hit M.edge M.root b a) (ne : a ≠ b)
    (last : ∀ v, v ≠ b → Hit M.edge M.root b v → Reach M.edge v a) :
    ∃ p q, M.edge a p ∧ M.edge a q ∧ p ≠ q ∧ Reach M.edge p b ∧ Reach M.edge q b := by
  have ab := (dom.bounds (m.fromRoot _)).2
  obtain ⟨p,ap,pb⟩ := ab.cases_head.resolve_left ne
  by_contra! no
  have uniq (q) (e : M.edge a q) (qb : Reach M.edge q b) : q = p := by
    by_contra bad
    exact no p q ap e (Ne.symm bad) pb qb
  by_cases e : p = b
  · subst p
    have same (i) (ib : M.edge i b) : i = a := by
      by_contra ia
      have ai := ((dom.split i).resolve_right
        fun g => g (free_edge ib ia ne.symm)).bounds (m.fromRoot _)
      obtain ⟨j,aj,ji⟩ := ai.2.cases_head.resolve_left (Ne.symm ia)
      have eq := uniq _ aj (ji.tail ib)
      exact m.acy.back ib (by rwa [eq] at ji)
    obtain ⟨i,j,ib,jb,d⟩ := stop
    exact d ((same _ ib).trans (same _ jb).symm)
  have must : Hit M.edge a b p := by
    intro f
    obtain ⟨i,⟨e,_,ip⟩,ib⟩ := f.2.2.cases_head.resolve_left ne
    exact ip (uniq _ e (ReflTransGen.mono (fun _ _ g => g.1) _ _ ib))
  exact m.acy.back ap (last p e (must.suffix dom))

theorem exit_kept (m : Reduced M)
    (last : ∀ v, v ≠ b → Hit M.edge M.root b v → Reach M.edge v a)
    (av : Reach M.edge a v) (va : v ≠ a) (vb : Reach M.edge v b) (nb : v ≠ b)
    (e : M.edge v u) (skip : ¬ Reach M.edge u b)
    (bx : Reach M.edge b (M.leaf x)) (uy : Reach M.edge u (M.leaf y))
    (hx : x ∈ X) (hy : y ∈ X)
    (ta : Reach M.edge t a) (dt : Hit M.edge M.root b t)
    (h : Reach suppress (hull M X t) E) : Live E b := by
  have tv := ta.trans av
  have vy := uy.head e
  have bt : b ≠ t := fun eq => nb (m.acy.anti vb (by rwa [eq]))
  have xt : M.leaf x ≠ t := fun eq =>
    bt (m.acy.anti (by rwa [eq] at bx) (tv.trans vb))
  have yt : M.leaf y ≠ t := fun eq => m.acy.back e (uy.trans (by rwa [eq]))
  refine survive (fun w => w = v ∨ w = b) ?_ ?_ h b (Or.inr rfl)
  · rintro w (rfl|rfl)
    · exact edge_out (at_hull tv e uy hy)
    obtain ⟨i,vi,iw⟩ := vb.cases_tail.resolve_left nb.symm
    exact edge_in (at_hull (tv.trans vi) iw bx hx)
  intro F r tr live w hw p q pw wq inc out
  rcases hw with rfl|rfl
  · have qb := tr.left (live _ (Or.inl rfl)) (live _ (Or.inr rfl)) nb out
    have qy := tr.left (live _ (Or.inl rfl)) (tip_stays m (tv.trans vy) yt hy r)
      (m.internal e y).symm out
    have qb' := (qb.bounds vb).2
    have uq : ¬ Reach M.edge u q := fun g => skip (g.trans qb')
    have un : u ≠ q := fun eq => uq (by rw [eq])
    exact qy ((free_edge e wq un).join (free_left uy uq))
  · have top := top_stays m ((tv.trans vb).trans bx) xt.symm hx r
    have must := (tr.right top (live _ (Or.inr rfl)) bt inc).suffix dt
    have pa := last p pw must
    have wo := tr.right (live _ (Or.inl rfl)) (live _ (Or.inr rfl)) nb.symm inc
    exact va (m.acy.anti ((wo.bounds vb).1.trans pa) av)

theorem join_seen (m : Reduced M) (stop : ∃ p q, M.edge p b ∧ M.edge q b ∧ p ≠ q) :
    Witness M b := by
  obtain ⟨x,bx⟩ := m.below b
  obtain ⟨y,cover⟩ := m.root_pair x
  have rb : M.root ≠ b := by
    obtain ⟨p,_,e,_⟩ := stop
    intro eq
    exact m.acy.back e (by rw [← eq]; exact m.fromRoot _)
  obtain ⟨a,ne,dom,last⟩ := m.acy.latest (m.fromRoot _) rb
  have ab := (dom.bounds (m.fromRoot _)).2
  by_cases h : ∀ v w, Reach M.edge a v → Reach M.edge v b → v ≠ b →
      v ≠ a → M.edge v w → Reach M.edge w b
  · refine ⟨x,y,fun X hx hy t ht F r => ?_⟩
    obtain rfl := cover t (ht x hx) (ht y hy)
    exact interval_kept m ab (first_children m stop dom ne last) stop h hx bx
      (m.fromRoot _) ne r ab .refl
  push Not at h
  obtain ⟨v,u,av,vb,nb,va,e,skip⟩ := h
  by_cases ux : Reach M.edge u (M.leaf x)
  · refine ⟨x,y,fun X hx hy t ht F r => ?_⟩
    obtain rfl := cover t (ht x hx) (ht y hy)
    exact exit_kept m last av va vb nb e skip bx ux hx hx (m.fromRoot _)
      (hit_start _ _ _) r
  obtain ⟨z,uz⟩ := m.below u
  refine ⟨x,z,fun X hx hz t ht F r => ?_⟩
  have dt : Hit M.edge M.root b t := by
    rcases (ht x hx).split b with x|x
    · exact x
    obtain ⟨bt,tx⟩ := x.bounds bx
    have vt : ¬ Reach M.edge t v := by
      intro tv
      exact nb (m.acy.anti vb (bt.trans tv))
    have ut : ¬ Reach M.edge u t := fun w => ux (w.trans tx)
    have f := free_right (m.fromRoot v) vt
    have g := free_left uz ut
    exact ((ht z hz) ((f.join (free_edge e f.2.1 g.1)).join g)).elim
  have tb : t ≠ b := by
    intro eq
    subst t
    have f := free_right (m.fromRoot v) (fun bv => nb (m.acy.anti vb bv))
    have g := free_left uz skip
    exact ht z hz ((f.join (free_edge e f.2.1 g.1)).join g)
  exact exit_kept m last av va vb nb e skip bx uz hx hz (last t tb dt) dt r

theorem vertex_visible {n : ℕ} (M : Net n) (m : Reduced M) (v : Fin M.size)
    (int : ∀ i, M.leaf i ≠ v) :
    ∃ x y : Fin n, ∀ X : Finset (Fin n), x ∈ X → y ∈ X → Seen M X v :=
  (m.2.2.2.2.1 v int).elim (fork_seen m) (join_seen m)

end ArityThreshold
