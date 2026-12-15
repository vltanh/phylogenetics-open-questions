module
public import LevelTwoWern.Arms
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LevelTwoWern
open Finset Relation
open scoped Classical

lemma UAdj.symm {N : Network} {a b : ℕ} (h : UAdj N a b) : UAdj N b a := by
  obtain ⟨u,v,ne,e⟩ := h
  exact ⟨v,u,ne.symm,e.imp Or.symm fun q => ⟨Or.symm q.2,Or.symm q.1⟩⟩

lemma UAdj.ne {N : Network} {a b : ℕ} (h : UAdj N a b) : a ≠ b := h.2.2.1

lemma mem_neighbors {N : Network} {B : Finset ℕ} {x y : ℕ} :
    y ∈ neighbors N B x ↔ y ∈ B ∧ UAdj N x y := mem_filter

lemma edge_count (N : Network) (B : Finset ℕ) :
    (Edges N B).card = ∑ x ∈ B, ∑ y ∈ B, if x < y ∧ UAdj N x y then 1 else 0 := by
  rw [Edges,card_filter,sum_product]

lemma degree_count (N : Network) (B : Finset ℕ) (x : ℕ) :
    (neighbors N B x).card =
      (∑ y ∈ B, if x < y ∧ UAdj N x y then 1 else 0) +
      (∑ y ∈ B, if y < x ∧ UAdj N y x then 1 else 0) := by
  rw [neighbors,card_filter,←sum_add_distrib]
  apply sum_congr rfl
  intro y _
  by_cases h : UAdj N x y
  · rcases lt_or_gt_of_ne h.ne with lt|lt <;> simp [h,h.symm,lt,lt.not_gt]
  · have q : ¬ UAdj N y x := fun e => h e.symm
    simp [h,q]

lemma handshake (N : Network) (B : Finset ℕ) :
    ∑ x ∈ B, (neighbors N B x).card = 2 * (Edges N B).card := by
  simp_rw [degree_count]
  rw [sum_add_distrib,two_mul,edge_count]
  exact congrArg (_ + ·) sum_comm

lemma edge_erase (N : Network) (B : Finset ℕ) {x : ℕ} (hx : x ∈ B) :
    (Edges N (B.erase x)).card + (neighbors N B x).card = (Edges N B).card := by
  let f (a b : ℕ) := if a < b ∧ UAdj N a b then 1 else 0
  have diag : f x x = 0 := by simp [f]
  have col : ∑ y ∈ B.erase x, f y x = ∑ y ∈ B, f y x := by
    simpa only [diag, Nat.add_zero] using sum_erase_add B (fun y => f y x) hx
  rw [degree_count,edge_count,edge_count]
  change (∑ a ∈ B.erase x, ∑ b ∈ B.erase x, f a b) +
    ((∑ b ∈ B, f x b) + ∑ a ∈ B, f a x) = ∑ a ∈ B, ∑ b ∈ B, f a b
  rw [← sum_erase_add B (fun a => ∑ b ∈ B, f a b) hx,← col,
    add_comm (∑ b ∈ B, f x b),← add_assoc,← sum_add_distrib]
  exact congrArg (· + _) (sum_congr rfl fun a _ => sum_erase_add B (f a) hx)

lemma dense_core (N : Network) (B : Finset ℕ) (dense : B.card < (Edges N B).card) :
    ∃ C ⊆ B, C.card < (Edges N C).card ∧
      ∀ x ∈ C, 2 ≤ (neighbors N C x).card := by
  let F := B.powerset.filter fun S => S.card < (Edges N S).card
  have hf : B ∈ F := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,dense⟩
  obtain ⟨C,hC,minimal⟩ := exists_min_image F card ⟨B,hf⟩
  obtain ⟨sub,more⟩ := mem_filter.mp hC
  have subset := mem_powerset.mp sub
  refine ⟨C,subset,more,?_⟩
  intro x hx
  by_contra! low
  apply (card_erase_lt_of_mem hx).not_ge
  apply minimal
  refine mem_filter.mpr ⟨mem_powerset.mpr (Subset.trans (erase_subset _ _) subset),?_⟩
  have edge := edge_erase N C hx
  have sz := card_erase_lt_of_mem hx
  omega

lemma dense_hub (N : Network) (C : Finset ℕ) (dense : C.card < (Edges N C).card) :
    ∃ x ∈ C, 2 < (neighbors N C x).card := by
  by_contra! few
  have h := sum_le_sum (s := C) (g := fun _ => 2) few
  rw [handshake,sum_const,smul_eq_mul] at h
  omega

lemma GirthSix.no_triangle {N : Network} (h : GirthSix N) {u a x : ℕ}
    (ua : UAdj N u a) (ax : UAdj N a x) (xu : UAdj N x u) : False := by
  have out := h [u,a,x] ⟨u,[a,x],rfl,by simp,by simp [ua.ne, ax.ne, xu.ne.symm],
    by simp [List.isChain_cons_cons, ua,ax,xu]⟩
  simp at out

lemma GirthSix.no_square {N : Network} (h : GirthSix N) {u a x b : ℕ}
    (ua : UAdj N u a) (ax : UAdj N a x) (xb : UAdj N x b) (bu : UAdj N b u)
    (ux : u ≠ x) (ab : a ≠ b) : False := by
  have out := h [u,a,x,b] ⟨u,[a,x,b],rfl,by simp,
    by simp [ua.ne,ax.ne,xb.ne,bu.ne.symm,ux,ab],
    by simp [List.isChain_cons_cons,ua,ax,xb,bu]⟩
  simp at out

lemma GirthSix.separate {N : Network} (h : GirthSix N) {u a b x y : ℕ}
    (ua : UAdj N u a) (ub : UAdj N u b) (ab : a ≠ b)
    (ax : UAdj N a x) (by' : UAdj N b y) (xu : x ≠ u) (yu : y ≠ u) :
    x ≠ b ∧ x ≠ y ∧ ¬ UAdj N x b ∧ ¬ UAdj N x y := by
  have xb : x ≠ b := by rintro rfl; exact h.no_triangle ua ax ub.symm
  have ay : a ≠ y := by rintro rfl; exact h.no_triangle ub by' ua.symm
  have off : ¬ UAdj N x b := fun e => h.no_square ua ax e ub.symm xu.symm ab
  have ne : x ≠ y := by rintro rfl; exact off by'.symm
  refine ⟨xb,ne,off,?_⟩
  intro xy
  have out := h [u,a,x,y,b] ⟨u,[a,x,y,b],rfl,by simp,
    by simp [ua.ne,ax.ne,xy.ne,by'.ne.symm,ub.ne,xu.symm,yu.symm,ay,ab,xb],
    by simp [List.isChain_cons_cons,ua,ax,xy,by'.symm,ub.symm]⟩
  simp at out

lemma GirthSix.extend_arm {N : Network} (h : GirthSix N) {C : Finset ℕ}
    (degree : ∀ t ∈ C, 2 ≤ (neighbors N C t).card)
    {u a b c x y z : ℕ} (ua : UAdj N u a) (ub : UAdj N u b) (uc : UAdj N u c)
    (ab : a ≠ b) (ac : a ≠ c) (ax : UAdj N a x) (by' : UAdj N b y) (cz : UAdj N c z)
    (xu : x ≠ u) (yu : y ≠ u) (zu : z ≠ u) (hx : x ∈ C) :
    ∃ v ∈ C, UAdj N x v ∧ v ∉ [u,a,b,c,x,y,z] := by
  obtain ⟨v,hv,va⟩ := exists_mem_ne (degree x hx) a
  obtain ⟨mem,xv⟩ := mem_neighbors.mp hv
  have vu : v ≠ u := by rintro rfl; exact h.no_triangle ua ax xv
  obtain ⟨_,_,xb,xy⟩ := h.separate ua ub ab ax by' xu yu
  obtain ⟨_,_,xc,xz⟩ := h.separate ua uc ac ax cz xu zu
  refine ⟨v,mem,xv,?_⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl)
  · exact vu rfl
  · exact va rfl
  · exact xb xv
  · exact xc xv
  · exact xv.ne rfl
  · exact xy xv
  · exact xz xv

lemma dense_size_and_shape (N : Network) (B : Finset ℕ) (girth : GirthSix N)
    (dense : B.card < (Edges N B).card) :
    8 ≤ B.card ∧ (B.card = 8 → Nonempty (ThreeArms N B)) := by
  obtain ⟨C,sub,more,degree⟩ := dense_core N B dense
  obtain ⟨u,hu,hub⟩ := dense_hub N C more
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := two_lt_card_iff.mp hub
  obtain ⟨ma,ua⟩ := mem_neighbors.mp ha
  obtain ⟨mb,ub⟩ := mem_neighbors.mp hb
  obtain ⟨mc,uc⟩ := mem_neighbors.mp hc
  obtain ⟨x,hx,xu⟩ := exists_mem_ne (degree a ma) u
  obtain ⟨y,hy,yu⟩ := exists_mem_ne (degree b mb) u
  obtain ⟨z,hz,zu⟩ := exists_mem_ne (degree c mc) u
  obtain ⟨mx,ax⟩ := mem_neighbors.mp hx
  obtain ⟨my,by'⟩ := mem_neighbors.mp hy
  obtain ⟨mz,cz⟩ := mem_neighbors.mp hz
  obtain ⟨v,mv,xv,off⟩ := girth.extend_arm degree ua ub uc ab ac ax by' cz xu yu zu mx
  have distinct : [u,a,b,c,x,y,z,v].Nodup := by
    obtain ⟨xb,xy,_,_⟩ := girth.separate ua ub ab ax by' xu yu
    obtain ⟨xc,xz,_,_⟩ := girth.separate ua uc ac ax cz xu zu
    obtain ⟨ya,_,_,_⟩ := girth.separate ub ua ab.symm by' ax yu xu
    obtain ⟨yc,yz,_,_⟩ := girth.separate ub uc bc by' cz yu zu
    obtain ⟨za,_,_,_⟩ := girth.separate uc ua ac.symm cz ax zu xu
    obtain ⟨zb,_,_,_⟩ := girth.separate uc ub bc.symm cz by' zu yu
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at off
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil]
    have := ua.ne
    have := ub.ne
    have := uc.ne
    have := ax.ne
    have := by'.ne
    have := cz.ne
    grind
  have contained : [u,a,b,c,x,y,z,v].toFinset ⊆ B := by
    apply Subset.trans _ sub
    intro q hq
    simp at hq
    grind
  have count : [u,a,b,c,x,y,z,v].toFinset.card = 8 :=
    List.toFinset_card_of_nodup distinct
  refine ⟨count.ge.trans (card_le_card contained),?_⟩
  intro tight
  have eq := eq_of_subset_of_card_le contained (tight.trans count.symm).le
  obtain ⟨w,mw,yw,out⟩ := girth.extend_arm degree ub ua uc ab.symm bc by' ax cz yu xu zu my
  have ew : w = v := by
    have mem := sub mw
    rw [← eq,List.mem_toFinset] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem out
    grind
  obtain ⟨t,mt,zt,far⟩ := girth.extend_arm degree uc ua ub ac.symm bc.symm cz ax by' zu xu yu mz
  have et : t = v := by
    have mem := sub mt
    rw [← eq,List.mem_toFinset] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem far
    grind
  exact ⟨⟨u,v,a,b,c,x,y,z,distinct,eq,ua,ub,uc,ax,by',cz,xv,ew ▸ yw,et ▸ zt⟩⟩

theorem core_size (N : Network) (B : Finset ℕ) (girth : GirthSix N)
    (dense : B.card < (Edges N B).card) : 8 ≤ B.card := by
  exact (dense_size_and_shape N B girth dense).1

theorem core_eight (N : Network) (B : Finset ℕ) (girth : GirthSix N)
    (dense : B.card < (Edges N B).card) (size : B.card = 8) : Nonempty (ThreeArms N B) := by
  exact (dense_size_and_shape N B girth dense).2 size

end LevelTwoWern
