module

public import Bicomb.SignedRoute

@[expose] public noncomputable section

namespace Bicomb.Lift
open scoped Classical
open GroupElimination (fac fac_pos)

variable {w : ℕ → ℕ → ℝ} {p q : Law} {x a b c : Labels} {t u : Hierarchy}

theorem allocation_sum (hw : Allocation w) (x : Labels) :
    (∑ d ∈ x.powerset, w d.card (x.card-d.card)) = w 0 0 := by
  induction x using Finset.induction_on with
  | empty => simp
  | @insert i x hi ih =>
    rw [Finset.sum_powerset_insert hi,← Finset.sum_add_distrib,← ih]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hsub := Finset.mem_powerset.mp hd
    have h := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hi,Finset.card_insert_of_notMem (fun e => hi (hsub e)),
      Nat.add_sub_add_right,show x.card+1-d.card=x.card-d.card+1 by omega,add_comm,
      ← hw.down]

theorem allocation_unit (hw : Allocation w) {a b : ℕ}
    (hr : ∀ i j, i+j=a+b → w i j = if i=a then 1 else 0) :
    w 0 0 = (↑((a+b).choose a) : ℝ) := by
  rw [← allocation_sum hw (Finset.range (a+b)),Finset.card_range]
  calc
    _ = ∑ d ∈ (Finset.range (a+b)).powerset, if d.card = a then (1:ℝ) else 0 := by
      refine Finset.sum_congr rfl fun d hd => hr _ _ (Nat.add_sub_of_le ?_)
      simpa using Finset.card_le_card (Finset.mem_powerset.mp hd)
    _ = _ := by
      rw [← Finset.sum_filter,← Finset.powersetCard_eq_filter, Finset.sum_const,
        Finset.card_powersetCard,Finset.card_range,nsmul_eq_mul,mul_one]

theorem unit_route (hw : Allocation w) (p q : Law) :
    unit (route w p q) = w 0 0 * unit p * unit q := by
  unfold unit
  rw [route,branch_tip,Finset.card_singleton,hw.down 0 0]
  unfold unit
  ring

/-- A tree shape with an arbitrary order chosen at each fork. -/
inductive Form where
  | leaf
  | node (left right : Form)

namespace Form

def size : Form → ℕ
  | leaf => 1
  | node l r => size l + size r

theorem pos (f : Form) : 0 < f.size := by
  induction f with
  | leaf => exact Nat.zero_lt_one
  | node l r hl hr => exact Nat.add_pos_left hl _

/-- Each labelling is counted once, including labellings giving the same hierarchy. -/
def count : Form → Law
  | leaf => fun x t => if Binary x t ∧ x.card = 1 then 1 else 0
  | node l r => branch (fun _ _ => 1) l.count r.count

theorem count_node (l r : Form) (ht : Binary a t) (hu : Binary b u) (hd : Disjoint a b) :
    (node l r).count (a ∪ b) (fork a b t u) =
      l.count a t * r.count b u + l.count b u * r.count a t := by
  rw [count,branch_node _ _ _ ht hu hd,one_mul,one_mul]

theorem count_zero (f : Form) (h : ¬ Binary x t) : f.count x t = 0 := by
  cases f <;> simp [count,h,branch]

theorem count_size (f : Form) (h : x.card ≠ f.size) (t : Hierarchy) : f.count x t = 0 := by
  by_cases hb : Binary x t
  · induction f generalizing x t with
    | leaf => simp [count,show x.card ≠ 1 from h]
    | node l r hl hr =>
      cases hb with
      | leaf i => rw [count,branch_tip]
      | @node a b t u ht hu hd =>
        rw [count_node _ _ ht hu hd]
        rw [size,Finset.card_union_of_disjoint hd] at h
        have h₁ : l.count a t * r.count b u = 0 := by
          by_cases he : a.card = l.size
          · rw [hr (by omega) u hu,mul_zero]
          rw [hl he t ht,zero_mul]
        have h₂ : l.count b u * r.count a t = 0 := by
          by_cases he : b.card = l.size
          · rw [hr (by omega) t ht,mul_zero]
          rw [hl he u hu,zero_mul]
        rw [h₁,h₂,add_zero]
  exact f.count_zero hb

theorem exists_tilt (f : Form) :
    ∃ p : Law, Tilt p ∧ unit p = fac f.size ∧
      ∀ {x t}, Binary x t → x.card = f.size → p x t = f.count x t := by
  induction f with
  | leaf =>
    refine ⟨yuleLaw,yule_tilt,by norm_num [unit,leaf_mass yule_probability,size,fac],?_⟩
    intro x t ht hx
    obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp hx
    have he : t = {{i}} := by simpa [trees_singleton] using mem_trees.mpr ht
    rw [he,leaf_mass yule_probability]
    simp [count,Binary.leaf]
  | node l r hl hr =>
    obtain ⟨p,hp,pu,ph⟩ := hl
    obtain ⟨q,hq,qu,qh⟩ := hr
    obtain ⟨w,hw,hw'⟩ := selector l.size r.size
    refine ⟨_,tilt_route hw hp hq,?_,?_⟩
    · rw [unit_route hw,allocation_unit hw hw',pu,qu,size]
      simpa using GroupElimination.choose_fac (Nat.le_add_right l.size r.size)
    intro x t ht hx
    have h₁ := l.pos
    have h₂ := r.pos
    rw [size] at hx
    have left : w x.card 0 = 0 := by rw [hw' _ _ (by omega),ite_eq_right (by omega)]
    have right : w 0 x.card = 0 := by rw [hw' _ _ (by omega),ite_eq_right (by omega)]
    rw [route,left,right,zero_mul,zero_mul,zero_mul,zero_mul,add_zero,add_zero]
    have term {a b : Labels} {t u : Hierarchy} (ha : Binary a t) (hb : Binary b u)
        (he : a.card+b.card = l.size+r.size) :
        w a.card b.card * p a t * q b u = l.count a t * r.count b u := by
      rw [hw' _ _ he]
      split
      · rename_i e
        rw [one_mul,ph ha e,qh hb (by omega)]
      · rename_i e
        rw [zero_mul,zero_mul,l.count_size e,zero_mul]
    cases ht with
    | leaf i => rw [Finset.card_singleton] at hx; omega
    | node ha hb hd =>
      rw [Finset.card_union_of_disjoint hd] at hx
      rw [branch_node _ _ _ ha hb hd,count_node l r ha hb hd,term ha hb hx,term hb ha (by omega)]

theorem total_count (f : Form) (x : Labels) :
    total f.count x = if x.card = f.size then fac x.card else 0 := by
  split
  · rename_i e
    obtain ⟨p,hp,hu,h⟩ := f.exists_tilt
    have hx : x.Nonempty := Finset.card_pos.mp (e.symm ▸ f.pos)
    rw [e,← hu,← hp.total_eq hx]
    exact Finset.sum_congr rfl fun _ ht => (h (mem_trees.mp ht) e).symm
  · rename_i e
    exact Finset.sum_eq_zero fun _ _ => f.count_size e _

end Form
end Bicomb.Lift
