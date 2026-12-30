module

public import TripartitionFibres.Iso
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TripartitionFibresChallenge

attribute [local instance] Network.verticesFinite
variable {n : ℕ} {G : Network n}

namespace Network
def pred (G : Network n) (v : G.Vertex) := univ.filter (fun x => G.arc x v = true)
def succ (G : Network n) (v : G.Vertex) := univ.filter (fun x => G.arc v x = true)
def anc (G : Network n) (v : G.Vertex) := univ.filter (fun x => G.reaches x v)
def retics (G : Network n) := univ.filter (fun x => G.inDegree x = 2)
def tips (G : Network n) := univ.filter (fun x => G.outDegree x = 0)

@[simp] theorem mem_pred {x v : G.Vertex} : x ∈ G.pred v ↔ G.arc x v = true := by simp [pred]
@[simp] theorem mem_succ {x v : G.Vertex} : x ∈ G.succ v ↔ G.arc v x = true := by simp [succ]
@[simp] theorem mem_anc {x v : G.Vertex} : x ∈ G.anc v ↔ G.reaches x v := by simp [anc]
@[simp] theorem mem_retics {x : G.Vertex} : x ∈ G.retics ↔ G.inDegree x = 2 := by simp [retics]
@[simp] theorem mem_tips {x : G.Vertex} : x ∈ G.tips ↔ G.outDegree x = 0 := by simp [tips]
@[simp] theorem card_pred (v : G.Vertex) : (G.pred v).card = G.inDegree v := rfl
@[simp] theorem card_succ (v : G.Vertex) : (G.succ v).card = G.outDegree v := rfl

theorem pos_in {x v : G.Vertex} (h : G.arc x v = true) : 0 < G.inDegree v :=
  card_pos.mpr (show (G.pred v).Nonempty from ⟨_,mem_pred.mpr h⟩)

theorem pos_out {x v : G.Vertex} (h : G.arc v x = true) : 0 < G.outDegree v :=
  card_pos.mpr (show (G.succ v).Nonempty from ⟨_,mem_succ.mpr h⟩)

theorem unique_parent {x y v : G.Vertex} (hv : G.inDegree v = 1)
    (hx : G.arc x v = true) (hy : G.arc y v = true) : x = y := by
  obtain ⟨a,ha⟩ := card_eq_one.mp (show (G.pred v).card = 1 from hv)
  have ix := mem_pred.mpr hx
  have iy := mem_pred.mpr hy
  rw [ha,mem_singleton] at ix iy
  exact ix.trans iy.symm

theorem unique_child {x y v : G.Vertex} (hv : G.outDegree v = 1)
    (hx : G.arc v x = true) (hy : G.arc v y = true) : x = y := by
  obtain ⟨a,ha⟩ := card_eq_one.mp (show (G.succ v).card = 1 from hv)
  have ix := mem_succ.mpr hx
  have iy := mem_succ.mpr hy
  rw [ha,mem_singleton] at ix iy
  exact ix.trans iy.symm

theorem dom_child {x v : G.Vertex} (root : G.inDegree G.root = 0)
    (hv : G.inDegree v = 1) (hx : G.arc x v = true) : G.dominates x v := by
  refine dominates_step (fun e => by rw [e,root] at hv; contradiction) ?_
  exact fun y hy => (unique_parent hv hx hy) ▸ dominates_self _

theorem anc_lt (h : G.Valid) {v w : G.Vertex} (hv : G.reaches v w) (hne : v ≠ w) :
    (G.anc v).card < (G.anc w).card := by
  apply card_lt_card
  exact ⟨fun i hi => mem_anc.mpr (reaches_trans (mem_anc.mp hi) hv),
    fun s => hne (reaches_antisymm h hv (mem_anc.mp (s (mem_anc.mpr (reaches_self w)))))⟩

theorem step_lt (h : G.Valid) {x v : G.Vertex} (h₁ : G.arc x v = true) :
    (G.anc x).card < (G.anc v).card :=
  anc_lt h (edge_reaches h₁) (fun e => no_loop h (e ▸ h₁))

theorem anc_le {x v : G.Vertex} (h₁ : G.reaches x v) :
    (G.anc x).card ≤ (G.anc v).card :=
  card_le_card (fun _ hi => mem_anc.mpr (reaches_trans (mem_anc.mp hi) h₁))

theorem in_nonroot (h : G.Valid) {v : G.Vertex} (hv : v ≠ G.root) : 0 < G.inDegree v := by
  obtain ⟨p,hp⟩ := h.1 v
  rcases last_edge hp with h₁ | ⟨x,q,h₁,_⟩
  · exact (hv h₁.1.symm).elim
  · exact pos_in h₁

theorem mem_support_iff {a : Profile n} :
    a ∈ G.support ↔ ∃ v, G.profile v = a ∧ 0 < G.inDegree v := by
  change 0 < G.multiplicity a ↔ _
  unfold multiplicity
  simp only [Nat.pos_iff_ne_zero,ne_eq,sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _),
    ite_eq_right_iff,mem_univ,true_implies]
  push Not
  rfl

theorem has_profile (h : G.Valid) (root : G.inDegree G.root = 0)
    (a : Profile n) : a ∈ G.support ↔ ∃ v, G.profile v = a ∧ v ≠ G.root := by
  rw [mem_support_iff]
  exact exists_congr fun v => and_congr_right fun _ =>
    ⟨fun hv e => by rw [e,root] at hv; contradiction, in_nonroot h⟩

theorem root_profile (h : G.Valid) : G.profile G.root = (univ,univ) := by
  ext i <;> simp [profile,h.1,dominates_root]

theorem binary_pos (h : G.treeChildBinary) (v : G.Vertex) :
    G.outDegree v = 0 ↔ ∃ i, G.leaf i = v := h.2.2.2.2.2.1 v

theorem leaf_in (h : G.treeChildBinary) (i : Fin n) : G.inDegree (G.leaf i) = 1 :=
  h.2.2.2.2.2.2.1 i

theorem leaf_out (h : G.treeChildBinary) (i : Fin n) : G.outDegree (G.leaf i) = 0 :=
  (binary_pos h _).mpr ⟨i,rfl⟩

theorem deg (h : G.treeChildBinary) (v : G.Vertex) :
    (v = G.root ∧ G.inDegree v = 0 ∧ G.outDegree v = 2) ∨
    (G.inDegree v = 1 ∧ G.outDegree v = 0) ∨
    (G.inDegree v = 1 ∧ G.outDegree v = 2) ∨
    (G.inDegree v = 2 ∧ G.outDegree v = 1) := by
  by_cases e : v = G.root
  · exact Or.inl ⟨e,e.symm ▸ h.2.2.1,e.symm ▸ h.2.2.2.1⟩
  right
  rcases Nat.eq_zero_or_pos (G.outDegree v) with ho | ho
  · obtain ⟨i,rfl⟩ := (binary_pos h v).mp ho
    exact Or.inl ⟨leaf_in h i,ho⟩
  · exact Or.inr (h.2.2.2.2.2.2.2.1 v e ho)

theorem child (h : G.treeChildBinary) (v : G.Vertex) (hp : 0 < G.outDegree v) :
    ∃ w, G.arc v w = true ∧ G.inDegree w = 1 := h.2.2.2.2.2.2.2.2 v hp

theorem tip_dead {v x : G.Vertex} (hp : G.outDegree v = 0) (h : G.reaches v x) : v = x := by
  obtain ⟨p,hp'⟩ := h
  rcases first_edge hp' with ha | ⟨y,hy,_⟩
  · exact ha.1
  · exact ((pos_out hy).ne' hp).elim

theorem visible (h : G.treeChildBinary) (v : G.Vertex) : G.Visible v := by
  let f := fun x => Fintype.card G.Vertex - (G.anc x).card
  induction v using WellFounded.induction (measure f).wf with
  | h v ih =>
    rcases Nat.eq_zero_or_pos (G.outDegree v) with ho | ho
    · obtain ⟨i,rfl⟩ := (binary_pos h v).mp ho
      exact ⟨i,(mem_strict_cluster_iff _ _).mpr (dominates_self _)⟩
    · obtain ⟨w,hw,hd⟩ := child h _ ho
      have hs : f w < f v := by
        have := step_lt h.valid hw
        have := card_le_univ (G.anc w)
        unfold f
        omega
      obtain ⟨i,hi⟩ := ih w hs
      exact ⟨i,(mem_strict_cluster_iff _ _).mpr (dominates_trans (dom_child h.2.2.1 hd hw)
        ((mem_strict_cluster_iff _ _).mp hi))⟩

end Network

namespace Network
theorem tips_card (h : G.treeChildBinary) : G.tips.card = n := by
  have he : G.tips = univ.image G.leaf := by
    ext v
    simp [binary_pos h]
  rw [he,card_image_of_injective _ h.2.2.2.2.1,card_univ,Fintype.card_fin]

theorem degrees_balance (G : Network n) :
    ∑ v, G.inDegree v = ∑ v, G.outDegree v := by
  unfold inDegree outDegree
  simp_rw [TripartitionFibresChallenge.card_pred]
  rw [sum_comm]

theorem size_identity (h : G.treeChildBinary) :
    Fintype.card G.Vertex + 1 = 2 * (n + G.retics.card) := by
  have a (v : G.Vertex) :
      G.inDegree v + (if v = G.root then 1 else 0) =
      1 + (if G.inDegree v = 2 then 1 else 0) := by
    have hr := h.2.2.1
    have hv := deg h v
    by_cases e : v = G.root
    · simp [e,hr]
    · simp only [e,ite_false]
      simp only [e,false_and,false_or] at hv
      split <;> omega
  have b (v : G.Vertex) :
      G.outDegree v + 2 * (if G.outDegree v = 0 then 1 else 0) +
         (if G.inDegree v = 2 then 1 else 0) = 2 := by
    have hv := deg h v
    split_ifs <;> omega
  have sa := sum_congr (rfl : (univ : Finset G.Vertex) = _) (fun v _ => a v)
  have sb := sum_congr (rfl : (univ : Finset G.Vertex) = _) (fun v _ => b v)
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,
    mul_one,sum_boole,Nat.cast_id] at sa sb
  rw [degrees_balance] at sa
  have ht := tips_card h
  unfold retics
  unfold tips at ht
  have rootcount : (univ.filter (fun x => x = G.root)).card = 1 := by
    exact card_eq_one.mpr ⟨G.root,by ext x; simp⟩
  omega

theorem retic_bound (h : G.treeChildBinary) :
    G.retics.card + 1 ≤ n := by
  let R := insert G.root G.retics
  have hr : G.root ∉ G.retics := by simp [h.2.2.1]
  have hr' : R.card = G.retics.card + 1 := card_insert_of_notMem hr
  have t : ∀ v : G.Vertex, ∃ w, G.outDegree v ≠ 0 → G.arc v w = true ∧ G.inDegree w = 1 := by
    intro v
    rcases Nat.eq_zero_or_pos (G.outDegree v) with hv | hv
    · exact ⟨v,fun hn => (hn hv).elim⟩
    · obtain ⟨w,hw⟩ := child h v hv
      exact ⟨w,fun _ => hw⟩
  choose f hf using t
  have q : ∀ v ∈ G.tipsᶜ, G.arc v (f v) = true ∧ G.inDegree (f v) = 1 :=
    fun v hv => hf v (by simpa using hv)
  have hi : Set.InjOn f (↑G.tipsᶜ : Set G.Vertex) := by
    intro x hx y hy he
    exact unique_parent (q x hx).2 (q x hx).1 (he.symm ▸ (q y hy).1)
  have hs : G.tipsᶜ.image f ⊆ Rᶜ := by
    intro w hw
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    have hd := (q v hv).2
    have hn : f v ≠ G.root := fun e => by rw [e,h.2.2.1] at hd; contradiction
    simp [R,hn,hd]
  have hb := card_le_card hs
  have hrle := card_le_univ R
  rw [card_image_of_injOn hi,card_compl,card_compl,tips_card h,hr'] at hb
  omega

theorem size_bound (h : G.treeChildBinary) :
    Fintype.card G.Vertex ≤ 4 * n - 3 := by
  have := size_identity h
  have := retic_bound h
  omega
end Network

end TripartitionFibresChallenge
