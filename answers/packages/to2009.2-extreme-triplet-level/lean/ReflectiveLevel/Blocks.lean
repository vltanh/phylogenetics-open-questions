module

public import ReflectiveLevel.NetworkGraph
public import ReflectiveLevel.Cut

set_option autoImplicit false

@[expose] public section

namespace ReflectiveLevel

open Finset Relation

variable {V X Y : Type} {E F R S : V → V → Prop} {a b c x y z u v w ρ : V}
    {L : X → V} {T : Profile X} {k r s : ℕ} {N : Network X s}

lemma detour (p : Path (Ring E) x y) :
    Path (Skip E a b) x y := by
  apply path_map (f:=id) _ p
  intro i j r
  by_cases e : (i = a ∧ j = b) ∨ (i = b ∧ j = a)
  · rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact r.2
    exact path_sub (fun _ _ t => skip_swap t) r.2
  exact .single ⟨r.1,e⟩

lemma remove_edge (sub : Part R (Side E)) (p : Path R x y)
    (q : Path (Skip E a b) x y) (pos : ¬ Path (Skip E a b) a b) :
    Path (fun i j => R i j ∧ Skip E a b i j) x y := by
  classical
  let P := Path (Skip E a b) x
  let z := if P a then a else b
  let f := fun i => if P i then i else z
  have cross {i j} (h : Side E i j) (hi : P i) (hj : ¬ P j) : i = z := by
    by_cases e : (i = a ∧ j = b) ∨ (i = b ∧ j = a)
    · rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact (ite_eq_left hi).symm
      exact (ite_eq_right hj).symm
    exact (hj (.tail hi ⟨h,e⟩)).elim
  have fx : f x = x := ite_eq_left (.refl : Path (Skip E a b) x x)
  have fy : f y = y := ite_eq_left q
  rw [← fx,← fy]
  apply path_map (f:=f) _ p
  intro i j e
  dsimp only [f]
  split <;> split
  next pi pj =>
    refine .single ⟨e,sub e,?_⟩
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact pos ((path_flip (fun _ _ t => skip_flip t) pi).trans pj)
    exact pos ((path_flip (fun _ _ t => skip_flip t) pj).trans pi)
  next pi pj => rw [cross (sub e) pi pj]
  next pi pj => rw [cross (sub e).symm pj pi]
  exact .refl

lemma ring_refine [Fintype V] (sub : Part R (Side E)) (p : Path R x y)
    (q : Path (Ring E) x y) : Path (fun i j => R i j ∧ Ring E i j) x y := by
  let n := fun D : V → V → Prop => (region (fun e : V × V => D e.1 e.2)).card
  induction eq : n R using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    by_cases h : Part R (Ring E)
    · exact path_sub (fun _ _ z => ⟨z,h z⟩) p
    unfold Part at h
    push Not at h
    obtain ⟨a,b,t,r⟩ := h
    let F := fun i j => R i j ∧ Skip E a b i j
    have le : n F < m := by
      rw [← eq]
      apply card_lt_card
      refine ⟨fun _ z => mem_region.mpr (mem_region.mp z).1,?_⟩
      intro bad
      exact (mem_region.mp (bad ((mem_region (v:=(a,b))).mpr t))).2.2 (.inl ⟨rfl,rfl⟩)
    have skip := detour (a:=a) (b:=b) q
    have clean := remove_edge sub p skip (fun d => r ⟨sub t,d⟩)
    exact path_sub (fun _ _ e => ⟨e.1.1,e.2⟩)
      (ih _ le (fun _ _ e => sub e.1) clean rfl)

def Banned (E : V → V → Prop) (w a b : V) := a ≠ w ∧ b ≠ w ∧ Side E a b

lemma banned_flip (p : Path (Banned E w) a b) : Path (Banned E w) b a :=
  path_flip (fun _ _ h => ⟨h.2.1,h.1,h.2.2.symm⟩) p

lemma avoid_detour (p : Ring E w a) (ne : a ≠ w) :
    ∃ b, Side E w b ∧ b ≠ a ∧ Path (Banned E w) b a := by
  have key : ∀ y, Path (Skip E w a) w y → y ≠ w →
      ∃ b, Side E w b ∧ b ≠ a ∧ Path (Banned E w) b y := by
    intro y h
    induction h with
    | refl => exact fun nw => (nw rfl).elim
    | @tail i j _ e ih =>
      intro nj
      by_cases eq : i = w
      · subst i
        exact ⟨j,e.1,fun t => e.2 (.inl ⟨rfl,t⟩),.refl⟩
      obtain ⟨z,t,n,f⟩ := ih eq
      exact ⟨z,t,n,.tail f ⟨eq,nj,e.1⟩⟩
  exact key a p.2 ne

lemma neighbor_bound (h : Binary N) (v : Fin s) :
    (region (Side N.Arc v)).card ≤ 3 := by
  have eq : region (Side N.Arc v) = region (Inp N.Arc v) ∪ region (N.Arc v) := by
    ext
    simp [Side,Inp,or_comm]
  rw [eq]
  refine le_trans (card_union_le _ _) ?_
  rw [← indeg_pred,← outdeg_pred]
  exact (deg_bound h v).2.2.1

lemma around [Fintype V] (d : Free E) (bd : (region (Side E w)).card ≤ 3)
    (p : Ring E w a) (q : Ring E w b) : Path (Banned E w) a b := by
  classical
  have ne {v} (r : Ring E w v) : v ≠ w :=
    r.1.elim (fun e => (dag_ne d e).symm) (fun e => dag_ne d e)
  by_cases eq : a = b
  · rw [eq]
  obtain ⟨i,pi,na,ip⟩ := avoid_detour p (ne p)
  obtain ⟨j,qj,nb,jq⟩ := avoid_detour q (ne q)
  by_cases ib : i = b
  · subst i
    exact banned_flip ip
  by_cases ja : j = a
  · subst j
    exact jq
  by_cases ij : i = j
  · subst i
    exact (banned_flip ip).trans jq
  have sub : ({j,i,a,b} : Finset V) ⊆ region (Side E w) := by
    simp [insert_subset_iff,qj,pi,p.1,q.1]
  have lt := (card_le_card sub).trans bd
  simp [card_insert_of_notMem,eq,Ne.symm ij,na,ib,ja,nb] at lt

lemma avoid_vertex [Fintype V] (d : Free E) (bd : (region (Side E w)).card ≤ 3)
    (p : Path (Ring E) x y) (nx : x ≠ w) (ny : y ≠ w) :
    Path (fun i j => Banned E w i j ∧ Ring E i j) x y := by
  apply ring_refine (fun _ _ e => e.2.2) _ p
  suffices Path (Banned E w) x y ∨ y = w ∧
      ∃ a, Path (Banned E w) x a ∧ Ring E w a from this.resolve_right (fun t => ny t.1)
  clear ny
  induction p with
  | refl => exact .inl .refl
  | @tail a b _ e ih =>
    by_cases aw : a = w
    · subst a
      rcases ih with h|⟨_,z,k,t⟩
      · rcases h.cases_tail with eq|⟨_,_,edge⟩
        · exact (nx eq.symm).elim
        exact (edge.2.1 rfl).elim
      exact .inl (k.trans (around d bd t e))
    have h := ih.resolve_right (fun z => aw z.1)
    by_cases bw : b = w
    · subst b
      exact .inr ⟨rfl,a,h,ring_flip e⟩
    exact .inl (.tail h ⟨aw,bw,e.1⟩)

lemma ring_path_reverse (p : Path (Ring E) x y) : Path (Ring E) y x :=
  path_flip (fun _ _ e => ring_flip e) p

lemma component_block (h : Binary N) {u z : Fin s} (j : Join N.Arc z)
    (p : Path (Ring N.Arc) u z) : Biconnected N (region (Path (Ring N.Arc) u)) := by
  have g := (graph h).toFrame
  constructor
  · obtain ⟨a,b,i,t,ne⟩ := fail_one j
    have aux {x} (e : N.Arc x z) : Path (Ring N.Arc) u x :=
      p.tail (ring_flip ((closed_or_ring g e).resolve_left (fun q => j q.2)))
    have sub : ({a,b,z} : Finset (Fin s)) ⊆ region (Path (Ring N.Arc) u) := by
      simp [insert_subset_iff,aux i,aux t,p]
    refine le_trans ?_ (card_le_card sub)
    simp [card_insert_of_notMem,ne,dag_ne g.dag (show N.Arc a z from i),
      dag_ne g.dag (show N.Arc b z from t)]
  intro w _ x hx y hy nx ny
  have r := mem_region.mp hx
  have q := avoid_vertex g.dag (neighbor_bound h w)
    ((ring_path_reverse r).trans (mem_region.mp hy)) nx ny
  clear hy ny
  induction q with
  | refl => exact .refl
  | @tail i l t e ih =>
    have f := r.trans (path_sub (fun _ _ z => z.2) t)
    exact .tail ih ⟨mem_region.mpr f,mem_region.mpr (f.tail e.2),e.1⟩

lemma third {A : Finset V} (h : 3 ≤ A.card) (x y : V) :
    ∃ z ∈ A, z ≠ x ∧ z ≠ y := by
  classical
  by_contra! bad
  have sub : A ⊆ ({x,y} : Finset V) := by
    intro i hi
    by_cases t : i = x
    · simp [t]
    simp [bad i hi t]
  have t := (card_le_card sub).trans (card_insert_le _ _)
  simp at t
  omega

lemma block_path {A : Finset (Fin s)} (h : Biconnected N A) {x y : Fin s}
    (hx : x ∈ A) (hy : y ∈ A) : Path (Ring N.Arc) x y := by
  obtain ⟨z,hz,zx,zy⟩ := third h.1 x y
  apply path_sub _ (h.2 z hz x hx y hy zx.symm zy.symm)
  rintro a b ⟨ha,hb,_,_,ab⟩
  refine ⟨ab,?_⟩
  by_cases eq : a = b
  · rw [eq]
  obtain ⟨i,hi,ia,ib⟩ := third h.1 a b
  apply ReflTransGen.trans (b:=i)
  · apply path_sub _ (h.2 b hb a ha i hi eq ib)
    rintro u v ⟨_,_,p,q,t⟩
    exact ⟨t,fun e => e.elim (fun r => q r.2) (fun r => p r.1)⟩
  apply path_sub _ (h.2 a ha i hi b hb ia (Ne.symm eq))
  rintro u v ⟨_,_,p,q,t⟩
  exact ⟨t,fun e => e.elim (fun r => p r.1) (fun r => q r.2)⟩

lemma cap_iff (h : Binary N) : Cap N.Arc k ↔ LevelAtMost N k := by
  classical
  constructor
  · intro cap A blk
    obtain ⟨u,hu⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) blk.1)
    refine le_trans (card_le_card fun v hv => ?_) (cap u)
    obtain ⟨t,r⟩ := mem_filter.mp hv
    exact mem_region.mpr ⟨(join_iff h v).mpr r,block_path blk hu t⟩
  intro level u
  by_cases high : ∃ z, Join N.Arc z ∧ Path (Ring N.Arc) u z
  · obtain ⟨z,j,p⟩ := high
    refine le_trans (card_le_card fun v hv => ?_) (level _ (component_block h j p))
    obtain ⟨t,r⟩ := mem_region.mp hv
    exact mem_filter.mpr ⟨mem_region.mpr r,(join_iff h _).mp t⟩
  exact (card_eq_zero.mpr (eq_empty_of_forall_notMem
    fun v hv => high ⟨v,(mem_region (v:=v) (P:=fun z => Join N.Arc z ∧ Path (Ring N.Arc) u z)).mp hv⟩)).le.trans (Nat.zero_le _)

end ReflectiveLevel
