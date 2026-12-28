module

public import CoupledClusters.Capacity
public import CoupledClusters.Minor
public import CoupledClusters.Forest

set_option autoImplicit false

@[expose] public section

namespace CoupledClustersChallenge
open CoupledClusters
noncomputable section
open Finset
open scoped Classical

variable {N : Graph} {X : Finset ℕ} {A : Finset Arc} {u v w z : V} {x : ℕ}
variable {i j : ℕ}

def copies (N : Graph) (X : Finset ℕ) (L : List (Finset Arc)) :=
  L.map (fun B => swept N B X)

def unionV (T : List Graph) :=
  (T.zipIdx.map fun p => p.1.vertices.image (copyV p.2)).foldr (· ∪ ·) ∅

def unionE (T : List Graph) :=
  (T.zipIdx.map fun p => p.1.arcs.image fun e => (copyV p.2 e.1,copyV p.2 e.2)).foldr (· ∪ ·) ∅

def group (N : Graph) (X : Finset ℕ) (L : List (Finset Arc)) (x z : V) : Prop :=
  ∃ i A v, L[i]? = some A ∧ v ∈ live N A X ∧ x = copyV i v ∧ z = copyV i (project A X v)

lemma mem_union_list {α β : Type} [DecidableEq β] (L : List α) (f : α → Finset β) (b : β) :
    b ∈ (L.map f).foldr (· ∪ ·) ∅ ↔ ∃ x ∈ L, b ∈ f x := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih]

lemma zip_map {α β : Type} {L : List α} {f : α → β} {i : ℕ} {b : β} :
    (b,i) ∈ (L.map f).zipIdx ↔ ∃ a, L[i]? = some a ∧ f a = b := by
  rw [List.mem_iff_getElem?]
  constructor
  · rintro ⟨j,h⟩
    rw [List.getElem?_zipIdx,List.getElem?_map] at h
    cases e : L[j]? with
    | none => simp [e] at h
    | some a =>
      simp only [e,Option.map_some,Option.some.injEq,Prod.mk.injEq,zero_add] at h
      exact ⟨a,h.2 ▸ e,h.1⟩
  · rintro ⟨a,h,rfl⟩
    exact ⟨i,by simp [List.getElem?_zipIdx,h]⟩

lemma zip_of {T : List Graph} {G : Graph} (h : T[i]? = some G) :
    (G,i) ∈ T.zipIdx := by
  exact List.mem_iff_getElem?.mpr ⟨i,by simp [List.getElem?_zipIdx,h]⟩

lemma copy_inj {u v : V} (h : copyV i u = copyV j v) :
    i = j ∨ ∃ x, u = .inl x := by
  cases u with
  | inl => exact Or.inr ⟨_,rfl⟩
  | inr =>
    cases v <;> simp [copyV] at h
    exact Or.inl h.1

variable {L : List (Finset Arc)}
def swList (N : Graph) (L : List (Finset Arc)) : Prop := ∀ A ∈ L, switching N A

lemma copy_tip (n : net N X) (s : switching N A) (h : Sum.inl x ∈ live N A X) :
    project A X (.inl x) = .inl x := by
  rw [project,on_tip n s (n.2.2.1 _ (mem_filter.mp h).1),label_singleton]

lemma group_unique (n : net N X) (sw : swList N L)
    (h : group N X L u v) (j : group N X L u w) : v = w := by
  obtain ⟨i,A,a,m,b,rfl,rfl⟩ := h
  obtain ⟨k,B,c,m',b',e,rfl⟩ := j
  have eq := copy_same_source e
  subst c
  rcases copy_inj e with rfl|⟨x,rfl⟩
  · have := Option.some.inj (m.symm.trans m')
    subst B
    rfl
  · rw [copy_tip n (sw _ (List.mem_of_getElem? m)) b,
      copy_tip n (sw _ (List.mem_of_getElem? m')) b']
    rfl

lemma same_group_path (n : net N X) (sw : swList N L)
    {P : V → Prop}
    (flat : ∀ e ∈ copiedArcs L.length N.arcs,
      group N X L e.1 z → group N X L e.2 z → (P e.1 ↔ P e.2))
    (m : L[i]? = some A) (p : reaches A u v)
    (hv : v ∈ live N A X)
    (a : z = copyV i (project A X u)) (b : desc A X u = desc A X v) :
    P (copyV i u) ↔ P (copyV i v) := by
  induction p with
  | refl => rfl
  | @tail w v p he ih =>
    have e := (sw _ (List.mem_of_getElem? m)).1 he
    have le : desc A X v ⊆ desc A X w := along (.single he)
    have eq := Subset.antisymm (along (X := X) p) (b.symm ▸ le)
    have hw : w ∈ live N A X := mem_filter.mpr
      ⟨(arc_vertices n e).1, (mem_filter.mp hv).2.mono le⟩
    have arc : (copyV i w,copyV i v) ∈ copiedArcs L.length N.arcs :=
      mem_biUnion.mpr ⟨i,mem_range.mpr (List.getElem?_eq_some_iff.mp m).choose,
        mem_image.mpr ⟨_,e,rfl⟩⟩
    refine (ih hw eq.symm).trans (flat _ arc ?_ ?_)
    · exact ⟨i,A,w,m,hw,rfl,by rw [project_eq.mpr eq]; exact a⟩
    · exact ⟨i,A,v,m,hv,rfl,by rw [← project_eq.mpr b]; exact a⟩

lemma group_singleton (n : net N X) (sw : swList N L)
    {P : V → Prop}
    (flat : ∀ e ∈ copiedArcs L.length N.arcs,
      group N X L e.1 z → group N X L e.2 z → (P e.1 ↔ P e.2))
    (m : L[i]? = some A)
    (a : z = copyV i (project A X u)) (b : project A X u = .inl x) :
    P (copyV i u) ↔ P (.inl x) := by
  have s := sw _ (List.mem_of_getElem? m)
  rw [project,← label_singleton x,label_eq] at b
  have h := mem_desc.mp (show x ∈ desc A X u by rw [b]; simp)
  have e := on_tip n s h.1
  exact same_group_path n sw flat m h.2
    (mem_filter.mpr ⟨n.2.1 (mem_tips.mpr h.1),e.symm ▸ singleton_nonempty x⟩)
    a (b.trans e.symm)

lemma group_connected (n : net N X) (sw : swList N L)
    {P : V → Prop}
    (flat : ∀ e ∈ copiedArcs L.length N.arcs,
      group N X L e.1 z → group N X L e.2 z → (P e.1 ↔ P e.2))
    (a : group N X L u z) (b : group N X L v z) : P u ↔ P v := by
  obtain ⟨i,A,u,m,hu,rfl,h⟩ := a
  obtain ⟨j,B,v,m',hv,rfl,h'⟩ := b
  have e := h.symm.trans h'
  have eq := copy_same_source e
  rcases copy_inj e with rfl|⟨x,hx⟩
  · have := Option.some.inj (m.symm.trans m')
    subst B
    have c := project_eq.mp eq
    obtain ⟨x,hx⟩ := (mem_filter.mp hu).2
    have hy : x ∈ desc A X v := c ▸ hx
    rcases comparable n (sw _ (List.mem_of_getElem? m)) (mem_desc.mp hx).2
        (mem_desc.mp hy).2 with p|p
    · exact (same_group_path n sw flat m p hu h' c.symm).symm
    exact same_group_path n sw flat m p hv h c
  · exact (group_singleton n sw flat m h hx).trans
      (group_singleton n sw flat m' h' (eq.symm.trans hx)).symm

lemma unionV_of {G : Graph} {T : List Graph} (m : T[i]? = some G) (h : u ∈ G.vertices) :
    copyV i u ∈ unionV T :=
  (mem_union_list _ _ _).mpr ⟨(G,i),zip_of m,mem_image_of_mem _ h⟩

lemma swept_union_width {w : ℕ} (n : net N X) (sw : swList N L)
    (h : WidthAtMost (copiedVertices L.length N.vertices) (copiedArcs L.length N.arcs) w) :
    WidthAtMost (unionV (copies N X L)) (unionE (copies N X L)) w := by
  apply width_minor h (group N X L) (fun hu hv => group_unique n sw hu hv)
  · intro z hz
    obtain ⟨⟨G,i⟩,t,h⟩ := (mem_union_list _ _ _).mp hz
    obtain ⟨A,m,rfl⟩ := zip_map.mp t
    obtain ⟨u,hu,rfl⟩ := mem_image.mp h
    obtain ⟨v,hv,rfl⟩ := swept_vertex.mp hu
    refine ⟨copyV i v,mem_biUnion.mpr ⟨i,mem_range.mpr (List.getElem?_eq_some_iff.mp m).choose,
      mem_image_of_mem _ (mem_filter.mp hv).1⟩,i,A,v,m,hv,rfl,rfl⟩
  · intro e he
    obtain ⟨⟨G,i⟩,t,hc⟩ := (mem_union_list _ _ _).mp he
    obtain ⟨A,m,rfl⟩ := zip_map.mp t
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hc
    have s := sw A (List.mem_of_getElem? m)
    have ends := swept_edge_verts n s hab
    have mt : (copies N X L)[i]? = some (swept N A X) := by simp [copies,m]
    refine ⟨unionV_of mt ends.1,unionV_of mt ends.2,?_⟩
    obtain ⟨u,v,h,hv,lt,rfl,rfl⟩ := swept_arc.mp hab
    have orig := arc_vertices n (s.1 h)
    refine ⟨(copyV i u,copyV i v),mem_biUnion.mpr ⟨i,
      mem_range.mpr (List.getElem?_eq_some_iff.mp m).choose,mem_image.mpr ⟨_,s.1 h,rfl⟩⟩,
      ⟨i,A,u,m,mem_filter.mpr ⟨orig.1,hv.mono lt.1⟩,rfl,rfl⟩,
      ⟨i,A,v,m,mem_filter.mpr ⟨orig.2,hv⟩,rfl,rfl⟩⟩
  · exact fun _ _ _ flat _ _ a b => group_connected n sw flat a b

lemma sw_exists (n : net N X) : ∃ A, switching N A := by
  let S := N.vertices.erase N.root
  have ex : ∀ v ∈ S, ∃ u, (u,v) ∈ N.arcs := by
    intro v hv
    obtain ⟨hr,hv⟩ := mem_erase.mp hv
    have hc := nonroot_pre_count n hv hr
    obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (pre N.arcs v).card by omega)
    exact ⟨_,mem_pre.mp hu⟩
  let f := fun v => if h : v ∈ S then (ex v h).choose else v
  let B := S.image (fun v => (f v,v))
  refine ⟨B,?_,?_⟩
  · intro e he
    obtain ⟨v,hv,rfl⟩ := mem_image.mp he
    simpa [f,hv] using (ex v hv).choose_spec
  · intro v hv hr
    refine card_eq_one.mpr ⟨f v,?_⟩
    ext u
    simp [mem_pre,B,S,hv,hr,eq_comm]

lemma add_rows {P : Profile} {H : Host} {k w : ℕ} (ok : ValidHost P k H)
    (decomp : WidthAtMost (unionV H.trees) (unionE H.trees) w) :
    WidthAtMost (hostVertices P H) (hostEdges P H) (w + (coupled P).card) := by
  have ends : ∀ e ∈ incidence P H,
      e.1 ∈ (coupled P).image (rowV H) ∧ e.2 ∈ unionV H.trees := by
    intro e he
    obtain ⟨t,ht,m⟩ := mem_biUnion.mp he
    obtain ⟨C,hc,rfl⟩ := mem_image.mp m
    have mark : C ∈ marks P := mem_biUnion.mpr ⟨t,(mem_filter.mp ht).1,hc⟩
    obtain ⟨T,he,hv,_⟩ := ok.2.1 C mark
    exact ⟨mem_image_of_mem _ ht,unionV_of he hv⟩
  exact width_le (Proof.width_add_requirements decomp ends) (Nat.add_le_add_left card_image_le _)

/-- `thm:host` A relaxation witness gives a marked host of bounded treewidth. -/
theorem Proof.host_bound {P : Profile} {k : ℕ} (hp : good P) (h : SeparatelyFeasible P k) :
    ∃ H, ValidHost P k H ∧ WidthAtMost (hostVertices P H) (hostEdges P H)
      (2^k*(k+2)-1+(coupled P).card) := by
  obtain ⟨N,n,cost,display⟩ := h
  let L := (N.arcs.powerset.filter (switching N)).toList
  let T := copies N P.taxa L
  have sw : swList N L := fun _ h => (mem_filter.mp (mem_toList.mp h)).2
  have mem (A) (s : switching N A) : A ∈ L :=
    mem_toList.mpr (mem_filter.mpr ⟨mem_powerset.mpr s.1,s⟩)
  have pos : 0 < L.length := by
    obtain ⟨A,s⟩ := sw_exists n
    exact List.length_pos_of_mem (mem A s)
  have cap : L.length ≤ 2 ^ k := by
    dsimp [L]
    rw [length_toList]
    exact (Proof.switching_count n).trans (Nat.pow_le_pow_right (by decide) cost)
  have mark : ∀ C ∈ marks P, ∃ p : ℕ × V,
      ∃ G, T[p.1]? = some G ∧ p.2 ∈ G.vertices ∧ desc G.arcs P.taxa p.2 = C := by
    intro C hc
    obtain ⟨A,s,h⟩ := display C hc
    have cl : C ∈ clades (swept N A P.taxa) (swept N A P.taxa).arcs P.taxa := by
      rw [swept_clades n s]
      exact h (mem_singleton_self _)
    obtain ⟨v,hv,e⟩ := mem_image.mp (mem_filter.mp cl).1
    obtain ⟨i,m⟩ := List.mem_iff_getElem?.mp (mem A s)
    exact ⟨(i,v),_,by change T[i]? = some (swept N A P.taxa); simp [T,copies,m],hv,e⟩
  let H : Host := ⟨T, fun C => if h : C ∈ marks P then (mark C h).choose else (0,N.root),
    Encodable.encode⟩
  have ok : ValidHost P k H := by
    refine ⟨⟨N,n,cost,?_,?_⟩,?_,fun _ _ _ _ eq => Encodable.encode_injective eq⟩
    · simpa [H,T,copies] using cap
    · intro G hG
      obtain ⟨A,m,rfl⟩ := List.mem_map.mp hG
      have eq := Proof.normal_switching n (sw A m) hp.1
      exact ⟨eq.1,A,sw A m,eq.2.subset⟩
    · intro C hC
      simpa only [H,hC,↓reduceDIte] using (mark C hC).choose_spec
  refine ⟨H,ok,add_rows ok ?_⟩
  have base := width_le (Proof.network_width n) (Nat.add_le_add_right cost 1)
  have dup := Proof.width_copied pos base
  exact width_le (swept_union_width n sw dup)
    (Nat.sub_le_sub_right (Nat.mul_le_mul_right (k+2) cap) 1)

end
end CoupledClustersChallenge
