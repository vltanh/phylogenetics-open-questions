module
public import StackOrientation.Blend
@[expose] public noncomputable section
namespace StackOrientation
open Finset

variable {H : Graph} {r : ℕ} {T : Decomp} {m : State} {A : Finset Arc}

theorem global_fit (ht : Valid H T) {S : ℕ → State}
    (c : Compatible H r T S) :
    ∃ m, Fits H r H.vertices m ∧ ∀ i < T.count, restrict m (T.bag i) = S i := by
  obtain ⟨m,n,d,eq⟩ := global_state ht c
  refine ⟨m,⟨n,d,?_⟩,eq⟩
  obtain ⟨_,_,b,v,o,_⟩ := ht
  intro x hx
  obtain ⟨i,hi,mem⟩ := v x hx
  have info := (c.1 _ hi).2.2 _ mem
  rw [←eq _ hi,pred_restrict mem] at info
  refine ⟨info.1,info.2.1,?_⟩
  intro u hu
  have ha := (mem_inter.mp hu).2
  obtain ⟨j,hj,hk⟩ := o _ (mem_filter.mp ha).2
  have both : x ∈ T.bag (T.owner (edge x u)) ∧ u ∈ T.bag (T.owner (edge x u)) := by
    rcases edge_cases x u with e|e <;> rw [e] at hj hk ⊢
    · exact ⟨hj,hk⟩
    exact ⟨hk,hj⟩
  have ok := (c.1 _ j).2.2 x both.1
  rw [←eq _ j,pred_restrict both.1] at ok
  exact (ok.2.2 _ (mem_inter.mpr ⟨both.2,ha⟩)).trans
    (idx_restrict n ((b _ j).trans d.symm.subset) both.2 both.1)

theorem local_fit (h : Fits H r H.vertices m) {B} (b : B ⊆ H.vertices) :
    Fits H r B (restrict m B) := by
  obtain ⟨n,d,f⟩ := h
  change dom m = _ at d
  refine ⟨(List.filter_sublist (p:=fun x : ℕ × Finset ℕ => decide (x.1 ∈ B)) (l:=m)).map Prod.fst |>.nodup n,?_,?_⟩
  · change dom _ = _
    rw [restrict_dom,d,inter_eq_right.mpr b]
  intro v hv
  rw [pred_restrict hv]
  obtain ⟨p,a,e⟩ := f _ (b hv)
  refine ⟨p,a,?_⟩
  intro u hu
  obtain ⟨x,y⟩ := mem_inter.mp hu
  exact (e u (mem_inter.mpr ⟨b x,y⟩)).trans
    (idx_restrict n (b.trans d.symm.subset) x hv).symm

theorem family_of_fit (ht : Valid H T) (h : Fits H r H.vertices m) :
    Compatible H r T (fun i => restrict m (T.bag i)) := by
  refine ⟨fun i hi => local_fit h (ht.2.2.1 _ hi),?_⟩
  intro i _ _
  unfold Agree
  rw [restriction,restriction]
  congr 1
  ext
  simp

theorem realize (s : Simple H) (h : Fits H r H.vertices m) :
    ∃ A, oriented H r A ∧ ∀ v ∈ H.vertices, parents A v = predSet m v := by
  let f := fun v => (order m).idxOf v
  let D := (H.vertices ×ˢ H.vertices).filter fun a => edge a.1 a.2 ∈ H.edges ∧ f a.1 < f a.2
  have dir (u v) : (u,v) ∈ D ↔ edge u v ∈ H.edges ∧ f u < f v := by
    simp only [D,mem_filter,mem_product]
    exact ⟨And.right,fun g => ⟨⟨(s.endpoints g.1).1,(s.endpoints g.1).2.1⟩,g⟩⟩
  have par (v) (hv : v ∈ H.vertices) : parents D v = predSet m v := by
    ext u
    rw [mem_par,dir,edge_comm]
    have info := h.2.2 _ hv
    have step (e : edge v u ∈ H.edges) : u ∈ H.vertices ∩ adj H v :=
      mem_inter.mpr ⟨(s.endpoints e).2.1,mem_filter.mpr ⟨(s.endpoints e).2.1,e⟩⟩
    constructor
    · exact fun g => (info.2.2 _ (step g.1)).mpr g.2
    intro k
    have e := (mem_filter.mp (info.1 k)).2
    exact ⟨e,(info.2.2 _ (step e)).mp k⟩
  refine ⟨D,⟨fun a ha => (mem_filter.mp ha).2.1,?_,?_,f,fun a ha => (mem_filter.mp ha).2.2⟩,par⟩
  · intro a ha
    obtain ⟨u,v,ne⟩ := s a ha
    have neq : f a.1 ≠ f a.2 := idx_distinct (List.mem_toFinset.mp (h.2.1.symm ▸ u))
      (List.mem_toFinset.mp (h.2.1.symm ▸ v)) ne.ne
    rw [dir,dir,edge_comm a.2 a.1,s.canon ha]
    simp only [ha,true_and]
    omega
  intro v hv
  rw [par _ hv]
  exact (h.2.2 _ hv).2.1

theorem sorted_idx {l : List ℕ} {u v} {R : ℕ → ℕ → Prop} (h : l.Pairwise R)
    (a : u ∈ l) (b : v ∈ l) (t : l.idxOf u < l.idxOf v) : R u v := by
  induction l with
  | nil => simp at a
  | cons x l ih =>
    obtain ⟨f,g⟩ := List.pairwise_cons.mp h
    by_cases z : v = x
    · simp [z] at t
    have q := (List.mem_cons.mp b).resolve_left z
    rcases List.mem_cons.mp a with rfl|p
    · exact f _ q
    by_cases e : u = x
    · exact e.symm ▸ f _ q
    apply ih g p q
    simpa [Ne.symm e,Ne.symm z] using t

theorem layout_of (s : Simple H) (ha : oriented H r A) :
    ∃ m, Fits H r H.vertices m ∧ ∀ v ∈ H.vertices, parents A v = predSet m v := by
  obtain ⟨f,hf⟩ := ha.2.2.2
  let R := fun u v => f u < f v ∨ f u = f v ∧ u ≤ v
  let _ : IsTrans ℕ R := ⟨by unfold R; intros; omega⟩
  let _ : Std.Antisymm R := ⟨by unfold R; intros; omega⟩
  let _ : Std.Total R := ⟨by unfold R; intros; omega⟩
  let l := H.vertices.sort R
  let m := l.map fun v => (v,parents A v)
  have om : order m = l := by simp [order,m,Function.comp_def]
  have n : (order m).Nodup := om ▸ sort_nodup _ _
  have par (v) (hv : v ∈ H.vertices) : parents A v = predSet m v := by
    have mem : (v,parents A v) ∈ m := List.mem_map.mpr ⟨v,(mem_sort _).mpr hv,rfl⟩
    exact (pred_lookup n mem).symm
  have top (u v) (h : (u,v) ∈ A) : l.idxOf u < l.idxOf v := by
    have e := s.endpoints (ha.1 _ h)
    have a : u ∈ l := (mem_sort _).mpr e.1
    have b : v ∈ l := (mem_sort _).mpr e.2.1
    have t := idx_distinct a b e.2.2
    by_contra! k
    have p := sorted_idx (pairwise_sort _ R) b a (lt_of_le_of_ne k (Ne.symm t))
    have q : f u < f v := hf _ h
    unfold R at p
    omega
  refine ⟨m,⟨n,by rw [om]; simp [l],?_⟩,par⟩
  intro v hv
  rw [←par _ hv,om]
  refine ⟨?_,ha.2.2.1 _ hv,?_⟩
  · intro u hu
    have a := ha.1 _ (mem_par.mp hu)
    exact mem_filter.mpr ⟨(s.endpoints a).1,(edge_comm ..) ▸ a⟩
  intro u hu
  rw [mem_par]
  refine ⟨top _ _,?_⟩
  intro g
  rcases oriented_pair ha (mem_filter.mp (mem_inter.mp hu).2).2 with e|e
  · exact False.elim ((top _ _ e).asymm g)
  exact e

end StackOrientation
