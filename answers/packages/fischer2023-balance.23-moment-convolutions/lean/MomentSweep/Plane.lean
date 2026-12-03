module

public import MomentSweep.Defs
import all MomentSweep.Defs

public section
namespace MomentSweep

private theorem leaves_pos (t : Tree) : 0 < t.labels.length := by
  induction t with
  | leaf a => simp [Tree.labels]
  | fork l r hl hr => simp only [Tree.labels, List.length_append]; omega

private theorem score_bound (t : Tree) : t.score ≤ t.labels.length ^ 2 := by
  induction t with
  | leaf a => simp [Tree.labels, Tree.score]
  | fork l r hl hr =>
    have hdist : Nat.dist l.labels.length r.labels.length ≤ l.labels.length + r.labels.length := by
      unfold Nat.dist
      omega
    have hprodL : l.labels.length ≤ l.labels.length * r.labels.length := by
      simpa using Nat.mul_le_mul_left l.labels.length (leaves_pos r)
    have hprodR : r.labels.length ≤ l.labels.length * r.labels.length := by
      simpa using Nat.mul_le_mul_right r.labels.length (leaves_pos l)
    simp only [Tree.score, Tree.labels, List.length_append]
    nlinarith only [hl, hr, hdist, hprodL, hprodR]

private def toShape : Tree → BinaryTree Unit
  | .leaf _ => .nil
  | .fork l r => .node () (toShape l) (toShape r)

private def fromShape : BinaryTree Unit → Tree
  | .nil => .leaf 0
  | .node _ l r => .fork (fromShape l) (fromShape r)

private theorem toShape_nodes (t : Tree) : (toShape t).numNodes + 1 = t.labels.length := by
  induction t with
  | leaf a => simp [Tree.labels, Tree.score, toShape, BinaryTree.numNodes]
  | fork l r hl hr =>
    simp only [toShape, BinaryTree.numNodes, Tree.labels, List.length_append]
    omega

private theorem fromShape_labels (t : BinaryTree Unit) :
    (fromShape t).labels = List.replicate (t.numNodes+1) 0 := by
  induction t using BinaryTree.unitRecOn with
  | base => rfl
  | ind l r hl hr =>
    simp only [fromShape, Tree.labels, hl, hr, ← List.replicate_add, BinaryTree.numNodes]
    congr 1
    omega

private theorem to_from (t : BinaryTree Unit) : toShape (fromShape t) = t := by
  induction t using BinaryTree.unitRecOn with
  | base => rfl
  | ind l r hl hr => simp [toShape, fromShape, hl, hr]

private theorem from_to (t : Tree) (h : ∀ x ∈ t.labels, x = 0) :
    fromShape (toShape t) = t := by
  induction t with
  | leaf x =>
    have hx := h x (by simp [Tree.labels])
    subst x
    rfl
  | fork l r hl hr =>
    have ha (x : ℕ) (hx : x ∈ l.labels) := h x (List.mem_append_left _ hx)
    have hb (x : ℕ) (hx : x ∈ r.labels) := h x (List.mem_append_right _ hx)
    simp [toShape, fromShape, hl ha, hr hb]

def planeEquiv (N : ℕ) : {t // PlaneAt N t} ≃ BinaryTree.treesOfNumNodesEq N where
  toFun t := ⟨toShape t.val, BinaryTree.mem_treesOfNumNodesEq.mpr (by
    have h := toShape_nodes t.val
    rw [show t.val.labels = List.replicate (N+1) 0 from t.property, List.length_replicate] at h
    omega)⟩
  invFun t := ⟨fromShape t.val, by
    rw [PlaneAt, fromShape_labels, BinaryTree.mem_treesOfNumNodesEq.mp t.property]⟩
  left_inv t := Subtype.ext (from_to _ (fun x hx => by
    rw [show t.val.labels = List.replicate (N+1) 0 from t.property] at hx
    exact (List.eq_of_mem_replicate hx)))
  right_inv t := Subtype.ext (to_from t.val)

abbrev Plane (N : ℕ) := {t : Tree // PlaneAt N t}

noncomputable instance planeFintype (N : ℕ) : Fintype (Plane N) :=
  Fintype.ofEquiv _ (planeEquiv N).symm

theorem plane_length {N : ℕ} (t : Plane N) : t.val.labels.length = N+1 :=
  (List.eq_replicate_iff.mp t.property).1

set_option maxHeartbeats 2200000 in
theorem planeTotal_sum (r N : ℕ) : total PlaneAt r N = ∑ t : Plane N, t.val.score^r := by
  classical
  let I := Fin ((N+1)^2+1)
  let measure : Plane N → I := fun t => ⟨t.val.score, by
    have hb := score_bound t.val
    rw [plane_length t] at hb
    omega⟩
  have hfiber (i : I) :
      frequency PlaneAt N i.val = Fintype.card {t : Plane N // measure t = i} := by
    rw [frequency, ← Nat.card_eq_fintype_card]
    apply Nat.card_congr
    exact
      { toFun := fun t => ⟨⟨t.val,t.property.1⟩,Fin.ext t.property.2⟩
        invFun := fun t => ⟨t.val.val,t.val.property,congrArg Fin.val t.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  calc
    total PlaneAt r N = ∑ i : I, frequency PlaneAt N i.val * i.val^r := by
      exact (Fin.sum_univ_eq_sum_range (fun i => frequency PlaneAt N i * i^r) _).symm
    _ = ∑ i : I, ∑ t : {t : Plane N // measure t = i}, t.val.val.score^r := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hfiber, Fintype.card_eq_sum_ones, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro t _
      have hs : t.val.val.score = i.val := congrArg Fin.val t.property
      rw [one_mul, hs]
    _ = ∑ x : Σ i : I, {t : Plane N // measure t = i}, x.2.val.val.score^r :=
      (Fintype.sum_sigma (fun x : Σ i : I, {t : Plane N // measure t = i} => x.2.val.val.score^r)).symm
    _ = ∑ t : Plane N, t.val.score^r :=
      Fintype.sum_equiv (Equiv.sigmaFiberEquiv measure) _ _ (fun _ => rfl)

theorem planeTotal_zero (N : ℕ) : total PlaneAt 0 N = cat N := by
  calc
    total PlaneAt 0 N = Fintype.card (Plane N) := by
      rw [planeTotal_sum, Fintype.card_eq_sum_ones]
      simp only [pow_zero]
    _ = catalan N := by
      rw [Fintype.card_congr (planeEquiv N), Fintype.card_coe,
        BinaryTree.treesOfNumNodesEq_card_eq_catalan]
    _ = cat N := by rw [catalan_eq_centralBinom_div]; rfl

private def joinPlane (n : ℕ) (x : Σ i : Fin (n+1), Plane i.val × Plane (n-i.val)) :
    Plane (n+1) :=
  let ⟨i,l,r⟩ := x
  ⟨.fork l.val r.val, by
    change l.val.labels ++ r.val.labels = List.replicate (n+1+1) 0
    rw [show l.val.labels = _ from l.property, show r.val.labels = _ from r.property]
    rw [← List.replicate_add]
    congr 1
    have hi := i.isLt
    omega⟩

private theorem joinPlane_bijective (n : ℕ) : Function.Bijective (joinPlane n) := by
  constructor
  · rintro ⟨i,l,r⟩ ⟨j,l',r'⟩ h
    have h' := Tree.fork.inj (congrArg Subtype.val h)
    have hij : i=j := by
      apply Fin.ext
      have hl := plane_length l
      have hr := plane_length l'
      rw [h'.1, hr] at hl
      omega
    subst j
    cases Subtype.ext h'.1
    cases Subtype.ext h'.2
    rfl
  · rintro ⟨t,ht⟩
    cases t with
    | leaf a =>
      have h := (List.eq_replicate_iff.mp ht).1
      simp [Tree.labels] at h
    | fork l r =>
      obtain ⟨hlen, hleft, hright⟩ := List.append_eq_replicate_iff.mp ht
      have hL := leaves_pos l
      have hR := leaves_pos r
      let i : Fin (n+1) := ⟨l.labels.length-1, by omega⟩
      have hl' : l.labels.length = i.val+1 := by dsimp [i]; omega
      have hr' : r.labels.length = n-i.val+1 := by dsimp [i]; omega
      let left : Plane i.val := ⟨l, by simpa only [PlaneAt, hl'] using hleft⟩
      let right : Plane (n-i.val) := ⟨r, by simpa only [PlaneAt, hr'] using hright⟩
      exact ⟨⟨i,left,right⟩,rfl⟩

theorem planeTotal_succ (r n : ℕ) :
    total PlaneAt r (n+1) = ∑ i : Fin (n+1), ∑ l : Plane i.val, ∑ t : Plane (n-i.val),
      (l.val.score+t.val.score+Nat.dist i.val (n-i.val))^r := by
  let e := Equiv.ofBijective (joinPlane n) (joinPlane_bijective n)
  rw [planeTotal_sum,
    ← Fintype.sum_equiv e (fun x => (joinPlane n x).val.score^r) _ (fun _ => rfl)]
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type, joinPlane, Tree.score, plane_length]
  congr! 4 with i l t
  unfold Nat.dist
  omega

theorem planeTotal_at_leaf (r : ℕ) (hr : 0 < r) : total PlaneAt r 0 = 0 := by
  rw [planeTotal_sum]
  apply Finset.sum_eq_zero
  rintro ⟨t,ht⟩ _
  cases t with
  | leaf a => exact zero_pow hr.ne.symm
  | fork l t =>
    have hl := leaves_pos l
    have ht' := leaves_pos t
    have hlen := (List.eq_replicate_iff.mp ht).1
    change (l.labels ++ t.labels).length=1 at hlen
    rw [List.length_append] at hlen
    omega

end MomentSweep
