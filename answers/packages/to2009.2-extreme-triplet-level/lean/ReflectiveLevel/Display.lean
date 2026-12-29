module

public import ReflectiveLevel.Walk
public import ReflectiveLevel.NetworkGraph

set_option autoImplicit false

@[expose] public section

namespace ReflectiveLevel

open Finset Relation

variable {V X Y : Type} {E F R S : V → V → Prop} {a b c x y z u v w ρ : V}
    {L : X → V} {T : Profile X} {k r s : ℕ} {N : Network X s}

lemma max_node [Fintype V] (d : Free E) {P : V → Prop} (h : ∃ u, P u) :
    ∃ u, P u ∧ ∀ w, P w → Path E u w → w = u := by
  obtain ⟨v,hv⟩ := h
  obtain ⟨u,p,m⟩ := exists_max_image (region P) (depth E) ⟨v,mem_region.mpr hv⟩
  refine ⟨u,mem_region.mp p,?_⟩
  intro w pw q
  rcases q.cases_head with e|⟨z,f,t⟩
  · exact e.symm
  exact ((depth_inc d f).not_ge ((depth_le d t).trans (m w (mem_region.mpr pw)))).elim

lemma Sel.free (s : Sel E S) (d : Free E) : Free S :=
  fun v p => d v (TransGen.mono (fun _ _ e => s.sub e) _ _ p)

lemma lca [Fintype V] (g : Frame E ρ) (s : Sel E S)
    (p : Path S ρ a) (q : Path S ρ b) :
    ∃ v, Path S v a ∧ Path S v b ∧ ∀ w, Path S w a → Path S w b → Path S w v := by
  obtain ⟨v,⟨x,y⟩,h⟩ := max_node (s.free g.dag) (P:=fun w => Path S w a ∧ Path S w b) ⟨ρ,p,q⟩
  refine ⟨v,x,y,fun w i j => ?_⟩
  rcases same_branch s i x with d|d
  · exact d
  rw [h w ⟨i,j⟩ d]

lemma to_displays (bin : Binary N) {i j l : X} (p : Shown N.Arc N.label i j l) :
    Displays N i j l := by
  obtain ⟨dt,S,s,w,wa,wb,wc⟩ := p
  have g := (graph bin).toFrame
  have d := s.free g.dag
  have rooted (x) := s.rooted g (bin.2.2.1 x)
  obtain ⟨v,va,vb,m⟩ := lca g s (rooted (N.label i)) (rooted (N.label j))
  have vc : ¬ Path S v (N.label l) := fun t => wc ((m _ wa wb).trans t)
  obtain ⟨u,uv,uc,n⟩ := lca g s (rooted v) (rooted (N.label l))
  obtain ⟨a,qa⟩ := segment_exists d va
  obtain ⟨b,qb⟩ := segment_exists d vb
  obtain ⟨r,qr⟩ := segment_exists d uv
  obtain ⟨t,qt⟩ := segment_exists d uc
  refine ⟨dt,u,v,fun eq => vc (eq ▸ uc),a,b,r,t,directed.mpr (qa.mono s.sub),
    directed.mpr (qb.mono s.sub),directed.mpr (qr.mono s.sub),directed.mpr (qt.mono s.sub),
    ?_,?_,?_,?_,?_,?_⟩
  · exact fun x i j => dag_anti d (m _ (qa.between i).2 (qb.between j).2) (qa.between i).1
  · exact fun x i j => dag_anti d (qr.between j).2 (qa.between i).1
  · exact fun x i j => dag_anti d (qr.between j).2 (qb.between i).1
  · exact fun x i j => dag_anti d (n _ (qr.between i).2 (qt.between j).2) (qr.between i).1
  · exact fun x i j => vc ((qa.between i).1.trans (qt.between j).2)
  exact fun x i j => vc ((qb.between i).1.trans (qt.between j).2)

lemma display_eq (bin : Binary N) : Displays N = Shown N.Arc N.label := by
  funext i j l
  exact propext ⟨to_shown bin,to_displays bin⟩

lemma Real.incomparable (g : Real E ρ L) {i j : X} (ne : i ≠ j) : ¬ Path E (L i) (L j) := by
  intro p
  rcases p.cases_head with eq|⟨z,e,_⟩
  · exact ne (g.inj eq)
  exact g.leaf _ _ e

lemma resolution [Fintype V] (g : Real E ρ L) (s : Sel E S) {i j l : X}
    (dt : DistinctTriple i j l) :
    Close S (L i) (L j) (L l) ∨ Close S (L i) (L l) (L j) ∨ Close S (L j) (L l) (L i) := by
  let P := fun w => Path S w (L i) ∧ Path S w (L j) ∧ Path S w (L l)
  have path (a) := s.rooted g.toFrame (g.route a)
  obtain ⟨u,⟨a,b,c⟩,m⟩ := max_node (s.free g.dag) (P:=P) ⟨ρ,path _,path _,path _⟩
  have down {x y} (q : Path S u (L x)) (r : Path S u (L y)) (ne : x ≠ y) :
      ∃ v, S u v ∧ Path S v (L x) := by
    rcases q.cases_head with eq|t
    · exact (g.incomparable ne (path_sub s.sub (eq ▸ r))).elim
    exact t
  obtain ⟨x,p,hx⟩ := down a b dt.1
  obtain ⟨y,q,hy⟩ := down b c dt.2.2
  obtain ⟨z,r,hz⟩ := down c a dt.2.1.symm
  have no {w} (t : S u w) (e : P w) : False :=
    dag_ne (s.free g.dag) t (m w e (.single t)).symm
  by_cases eq : x = y
  · subst y
    exact .inl ⟨x,hx,hy,fun h => no p ⟨hx,hy,h⟩⟩
  rcases g.pout u (s.sub p) (s.sub q) (s.sub r) eq with h|h
  · subst z
    exact .inr (.inl ⟨x,hx,hz,fun h => no p ⟨hx,h,hz⟩⟩)
  subst z
  exact .inr (.inr ⟨y,hy,hz,fun h => no q ⟨h,hy,hz⟩⟩)

lemma shown_dense [Fintype V] (g : Real E ρ L) : Dense (Shown E L) := by
  obtain ⟨S,s⟩ := exists_sel E
  intro i j l dt
  rcases resolution g s dt with t|t|t
  · exact .inl ⟨dt,S,s,t⟩
  · exact .inr (.inl ⟨⟨dt.2.1,dt.1,dt.2.2.symm⟩,S,s,t⟩)
  exact .inr (.inr ⟨⟨dt.2.2,dt.1.symm,dt.2.1.symm⟩,S,s,t⟩)

end ReflectiveLevel
