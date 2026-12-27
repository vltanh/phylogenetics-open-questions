module
public import ArityThreshold.Binary
@[expose] public noncomputable section
namespace ArityThreshold
open scoped Classical
open Finset Relation

def Adj {n : ℕ} (M : Net n) (v : Fin M.size) :=
  univ.filter fun u => M.edge u v ∨ M.edge v u

variable {n : ℕ} {M : Net n} {v u z : Fin M.size} {S T : Finset (Fin M.size)}

theorem deg_eq {s : ℕ} (p : Fin s → Prop) [d : DecidablePred p] :
    deg p = (univ.filter p).card := by
  unfold deg
  congr 1
  ext; simp

theorem cap_one (h : M.LevelOne) : Capacity M 1 := by
  intro S s
  rw [deg_eq]
  apply card_le_one.mpr
  intro v i w j
  obtain ⟨x,y⟩ := (mem_filter.mp i).2
  obtain ⟨x',y'⟩ := (mem_filter.mp j).2
  exact h.2 S s.1 s.2 v x w x' y y'

theorem Adj.small (h : M.Binary) (v) : (Adj M v).card ≤ 3 := by
  have b : deg (M.edge · v) + deg (M.edge v) ≤ 3 := by
    have le := h.2 v
    obtain ⟨_,_,root,_,tip,int,_⟩ := h.1
    by_cases e : v = M.root
    · subst v; omega
    by_cases l : ∃ i, M.leaf i = v
    · obtain ⟨i,rfl⟩ := l
      obtain ⟨a,b⟩ := tip i
      omega
    push Not at l
    rcases int v e l with x|x <;> omega
  have u : Adj M v = (univ.filter (M.edge · v)) ∪ (univ.filter (M.edge v)) := by
    ext; simp [Adj]
  rw [u]
  exact (card_union_le _ _).trans b

theorem Block.around (h : M.Binary) (b : Block M S) (hv : v ∈ S) : 2 ≤ (S ∩ Adj M v).card := by
  have other (u) (hu : u ∈ S) (ne : v ≠ u) : ∃ w ∈ S ∩ Adj M v, w ≠ u := by
    obtain ⟨w,hw,wu,wv⟩ : ∃ w ∈ S, w ≠ u ∧ w ≠ v := by
      by_contra! no
      have sub : S ⊆ {u,v} := fun i hi => by
        by_cases e : i = u
        · simp [e]
        simp [no i hi e]
      have := (b.1.trans (card_le_card sub))
      simp [ne.symm] at this
    obtain ⟨p,e,_⟩ := (b.2 u hu v hv w hw ne wu).cases_head.resolve_left wv.symm
    exact ⟨p,mem_inter.mpr ⟨e.2.1,mem_filter.mpr ⟨mem_univ _,e.2.2.2.2.symm⟩⟩,e.2.2.2.1⟩
  obtain ⟨a,ha,c,hc,ac⟩ := one_lt_card.mp (lt_of_lt_of_le (by decide : 1 < 3) b.1)
  obtain ⟨u,hu,d⟩ : ∃ u ∈ S, v ≠ u := by
    by_cases e : v = a
    · subst v; exact ⟨c,hc,ac⟩
    exact ⟨a,ha,e⟩
  obtain ⟨w,hw,_⟩ := other _ hu d
  have e : v ≠ w := by
    rintro rfl
    rcases (mem_filter.mp (mem_inter.mp hw).2).2 with g|g <;>
      exact h.1.reduced.acy.ne g rfl
  obtain ⟨p,hp,pw⟩ := other _ (mem_inter.mp hw).1 e
  exact one_lt_card.mpr ⟨p,hp,w,hw,pw⟩

theorem Block.extend (b : Block M S) (i : S ⊆ T) (u : Fin M.size)
    {v w} (hv : v ∈ S) (hw : w ∈ S) (vu : v ≠ u) (wu : w ≠ u) :
    Reach (Step M T u) v w := by
  by_cases e : u ∈ S
  · exact ReflTransGen.mono (fun _ _ f => ⟨i f.1,i f.2.1,f.2.2⟩) _ _ (b.2 _ e _ hv _ hw vu wu)
  by_cases same : v = w
  · subst w; exact .refl
  obtain ⟨x,hx,xv,xw⟩ : ∃ x ∈ S, x ≠ v ∧ x ≠ w := by
    by_contra! no
    have sub : S ⊆ {v,w} := fun x h => by
      by_cases a : x = v
      · simp [a]
      simp [no x h a]
    have := b.1.trans (card_le_card sub)
    simp [same] at this
  have avoid {a} (ha : a ∈ S) : a ≠ u := by rintro rfl; contradiction
  exact ReflTransGen.mono (fun _ _ f =>
    ⟨i f.1,i f.2.1,avoid f.1,avoid f.2.1,f.2.2.2.2⟩) _ _
      (b.2 _ hx _ hv _ hw xv.symm xw.symm)

theorem Block.combine (h : M.Binary) (a : Block M S) (b : Block M T)
    (meet : ∃ v ∈ S, v ∈ T) : Block M (S ∪ T) := by
  have wide : 2 ≤ (S ∩ T).card := by
    obtain ⟨x,hx,kx⟩ := meet
    have i := a.around h hx
    have j := b.around h kx
    have ub : S ∩ Adj M x ∪ T ∩ Adj M x ⊆ Adj M x :=
      union_subset inter_subset_right inter_subset_right
    have u := (card_le_card ub).trans (Adj.small h x)
    have v := card_union_add_card_inter (S ∩ Adj M x) (T ∩ Adj M x)
    have lb : (S ∩ Adj M x) ∩ (T ∩ Adj M x) ⊆ S ∩ T :=
      inter_subset_inter inter_subset_left inter_subset_left
    have r : 1 ≤ (S ∩ Adj M x ∩ (T ∩ Adj M x)).card := by omega
    obtain ⟨w,hw⟩ := card_pos.mp r
    have nw : w ≠ x := by
      rintro rfl
      rcases (mem_filter.mp (mem_inter.mp (mem_inter.mp hw).1).2).2 with e|e <;>
        exact h.1.reduced.acy.ne e rfl
    exact one_lt_card.mpr ⟨w,lb hw,x,mem_inter.mpr ⟨hx,kx⟩,nw⟩
  refine ⟨a.1.trans (card_le_card subset_union_left),?_⟩
  intro u _ v hv w hw vu wu
  obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp wide
  obtain ⟨p,hp,pu⟩ : ∃ p ∈ S ∩ T, p ≠ u := by
    by_cases e : x = u
    · subst x; exact ⟨y,hy,xy.symm⟩
    exact ⟨x,hx,e⟩
  obtain ⟨i,j⟩ := mem_inter.mp hp
  have vp : Reach (Step M (S ∪ T) u) v p :=
    (mem_union.mp hv).elim (fun e => a.extend subset_union_left _ e i vu pu)
      (fun e => b.extend subset_union_right _ e j vu pu)
  exact vp.trans ((mem_union.mp hw).elim (fun e => a.extend subset_union_left _ i e pu wu)
    (fun e => b.extend subset_union_right _ j e pu wu))

theorem largest (m : M.Binary) (b : Block M S) (h : v ∈ S) :
    ∃ T, Block M T ∧ v ∈ T ∧ ∀ U, Block M U → (∃ z ∈ T, z ∈ U) → U ⊆ T := by
  let A := univ.filter fun T => Block M T ∧ v ∈ T
  obtain ⟨T,ht,hi⟩ := exists_max_image A card ⟨S,mem_filter.mpr ⟨mem_univ _,b,h⟩⟩
  obtain ⟨t,a⟩ := (mem_filter.mp ht).2
  refine ⟨T,t,a,fun U g z => ?_⟩
  have le := hi (T ∪ U) (mem_filter.mpr ⟨mem_univ _,t.combine m g z,mem_union_left _ a⟩)
  exact union_eq_left.mp (eq_of_subset_of_card_le subset_union_left le).symm

theorem block_bound {n d k : ℕ} (M : Net n) (m : M.Binary) (cap : Capacity M k)
    (R : Fin d → Fin d → Prop) (r : Fin d ↪ Fin M.size)
    (ret : ∀ i, 1 < deg (M.edge · (r i)))
    (witness : ∀ i, ∃ S, Block M S ∧ r i ∈ S)
    (touch : ∀ i j, R i j → ∃ S T, Block M S ∧ Block M T ∧
      r i ∈ S ∧ r j ∈ T ∧ ∃ z ∈ S, z ∈ T) (i : Fin d) :
    (univ.filter (Reach R i)).card ≤ k := by
  obtain ⟨S,b,h⟩ := witness i
  obtain ⟨T,t,y,high⟩ := largest m b h
  have together (j : Fin d) (p : Reach R i j) : r j ∈ T := by
    induction p with
    | refl => exact y
    | @tail a c _ e ih =>
      obtain ⟨U,V,u,v,ma,mc,x,f,g⟩ := touch _ _ e
      exact high _ v ⟨x,high _ u ⟨r a,ih,ma⟩ f,g⟩ mc
  have u := cap T t
  rw [deg_eq] at u
  refine le_trans ?_ u
  rw [← card_image_of_injective _ r.injective]
  apply card_le_card
  intro v h
  obtain ⟨j,jh,rfl⟩ := mem_image.mp h
  exact mem_filter.mpr ⟨mem_univ _,together _ (mem_filter.mp jh).2,ret _⟩

end ArityThreshold
