import EvenFive.Optimum

/-! An explicit leaf subset is a Boolean choice at every leaf. A node survives suppression precisely when both sides are occupied. -/
namespace EvenFive

open scoped Classical

/-- One Boolean for each leaf occurrence. -/
def Mask : RTree → Type
  | .leaf => Bool
  | .node l r => Mask l × Mask r

def masks : (t : RTree) → Finset (Mask t)
  | .leaf => (Finset.univ : Finset Bool)
  | .node l r => masks l ×ˢ masks r

def chosen : (t : RTree) → Mask t → ℕ
  | .leaf, x => Bool.toNat x
  | .node l r, x => chosen l (x : Mask l × Mask r).1 + chosen r (x : Mask l × Mask r).2

/-- Suppression skips an empty side. Each retained split must be balanced. -/
def inducesEven : (t : RTree) → Mask t → Prop
  | .leaf, _ => True
  | .node l r, x =>
      let a := (x : Mask l × Mask r).1
      let b := (x : Mask l × Mask r).2
      inducesEven l a ∧ inducesEven r b ∧
        (chosen l a = 0 ∨ chosen r b = 0 ∨
          (chosen l a ≤ chosen r b + 1 ∧ chosen r b ≤ chosen l a + 1))

noncomputable def selections (t : RTree) (k : ℕ) : Finset (Mask t) :=
  (masks t).filter (fun x => chosen t x=k ∧ inducesEven t x)

theorem masks_all (t : RTree) (x : Mask t) : x ∈ masks t := by
  induction t with
  | leaf => exact Finset.mem_univ (α:=Bool) x
  | node l r il ir => exact Finset.mem_product.mpr ⟨il _,ir _⟩

theorem selections_iff (t : RTree) (k : ℕ) (x : Mask t) :
    x ∈ selections t k ↔ chosen t x = k ∧ inducesEven t x := by
  simp [selections,masks_all]

private noncomputable def hit (t : RTree) (k : ℕ) (x : Mask t) : ℚ :=
  if chosen t x=k ∧ inducesEven t x then 1 else 0

private theorem hit_zero (l r : RTree) (x : Mask l) (y : Mask r) :
    hit (.node l r) 0 (x,y) = hit l 0 x * hit r 0 y := by
  unfold hit
  simp only [chosen,inducesEven,Nat.add_eq_zero_iff]
  split_ifs <;> first | norm_num1; done | tauto

private theorem hit_one (l r : RTree) (x : Mask l) (y : Mask r) :
    hit (.node l r) 1 (x,y) = hit l 1 x * hit r 0 y + hit l 0 x * hit r 1 y := by
  by_cases il : inducesEven l x
  · by_cases ir : inducesEven r y
    · simp only [hit,chosen,inducesEven,il,ir,true_and,and_true]
      split_ifs <;> first | norm_num1; done | omega
    · simp [hit,chosen,inducesEven,ir]
  · simp [hit,chosen,inducesEven,il]

private theorem joint_indicator (a b : Prop) [Decidable a] [Decidable b] :
    (if a then (1:ℚ) else 0) * (if b then (1:ℚ) else 0) =
    if a ∧ b then (1:ℚ) else 0 := by
  by_cases ha : a <;> simp [ha]

private theorem hit_large (l r : RTree) (k : ℕ) (hk : 2 ≤ k) (x : Mask l) (y : Mask r) :
    hit (.node l r) k (x,y) = hit l k x * hit r 0 y + hit l 0 x * hit r k y +
      weight k * (hit l (k/2) x * hit r ((k+1)/2) y + hit l ((k+1)/2) x * hit r (k/2) y) := by
  by_cases il : inducesEven l x
  · by_cases ir : inducesEven r y
    · have alt : (chosen l x + chosen r y = k ∧
          (chosen l x = 0 ∨ chosen r y = 0 ∨
           chosen l x ≤ chosen r y + 1 ∧ chosen r y ≤ chosen l x + 1)) ↔
          (chosen l x=k ∧ chosen r y=0) ∨ (chosen l x=0 ∧ chosen r y=k) ∨
          (chosen l x=k/2 ∧ chosen r y=(k+1)/2) ∨
          (chosen l x=(k+1)/2 ∧ chosen r y=k/2) := by omega
      simp only [hit,chosen,inducesEven,il,ir,true_and,and_true,alt,joint_indicator]
      by_cases e : k%2=0
      · simp only [weight,ite_eq_left e,show (k+1)/2=k/2 by omega]
        split_ifs <;> first | omega | norm_num
      · simp only [weight,ite_eq_right e]
        split_ifs <;> first | omega | norm_num
    · simp [hit,chosen,inducesEven,ir]
  · simp [hit,chosen,inducesEven,il]

private noncomputable def score (t : RTree) (k : ℕ) : ℚ := ∑ x ∈ masks t, hit t k x

private theorem score_zero (t : RTree) : score t 0=1 := by
  induction t with
  | leaf =>
    change (∑ x : Bool, hit RTree.leaf 0 x) = _
    simp [hit,chosen,inducesEven]
  | node l r hl hr =>
    change (∑ x ∈ masks l ×ˢ masks r, hit (.node l r) 0 x) = _
    erw [Finset.sum_product]
    simp only [hit_zero,← Finset.mul_sum,← Finset.sum_mul]
    change score l 0 * score r 0 = _
    rw [hl,hr,one_mul]

private theorem score_node (l r : RTree) (k : ℕ) (hk : 2 ≤ k) :
    score (.node l r) k = score l k + score r k +
      weight k * (score l (k/2) * score r ((k+1)/2) + score l ((k+1)/2) * score r (k/2)) := by
  unfold score
  change (∑ x ∈ masks l ×ˢ masks r, hit (.node l r) k x) = _
  erw [Finset.sum_product]
  simp only [hit_large _ _ k hk, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  have zl := score_zero l
  have zr := score_zero r
  unfold score at zl zr
  rw [zl,zr,mul_one,one_mul]

private theorem score_copies (t : RTree) (k : ℕ) (hk : 1 ≤ k) :
    score t k = copies t k := by
  induction t generalizing k with
  | leaf =>
    change (∑ x : Bool, hit RTree.leaf k x) = singletonRow k
    erw [Fintype.sum_bool]
    simp [hit,chosen,inducesEven,singletonRow,show k≠0 by omega,eq_comm]
  | node l r hl hr =>
    by_cases h : k=1
    · subst k
      change (∑ x ∈ masks l ×ˢ masks r, hit (.node l r) 1 x) = _
      erw [Finset.sum_product]
      simp only [hit_one,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul]
      change score l 1 * score r 0 + score l 0 * score r 1 = _
      rw [score_zero,score_zero,hl _ le_rfl, hr _ le_rfl]
      simp [copies,combine]
    · have hn : 2≤k := by omega
      rw [score_node l r k hn,hl _ hk,hr _ hk,hl _ (by omega),hr _ (by omega),
        hl _ (by omega),hr _ (by omega),copies,combine,ite_eq_left hn]
      rfl

theorem selections_count (t : RTree) (k : ℕ) (hk : 1 ≤ k) :
    ((selections t k).card : ℚ) = copies t k := by
  rw [←score_copies t k hk]
  simp [score,hit,selections]

theorem finite_even_subsets (k : ℕ) (e t : RTree) (hk : 1 ≤ k) (he : IsEven e)
    (hn : leaves t = leaves e) : (selections t k).card ≤ (selections e k).card := by
  have h := finite_even_all_patterns k e t hk he hn
  rw [←selections_count _ _ hk,←selections_count _ _ hk] at h
  exact_mod_cast h

theorem five_specialization (t : RTree) :
    copies t 1 = (leaves t : ℚ) ∧ copies t 2 = c2 (leaves t) ∧
    copies t 3 = c3 (leaves t) ∧ copies t 5 = q5 t := by
  induction t with
  | leaf => norm_num [copies,singletonRow,c2,c3,q5]
  | node l r hl hr =>
    rcases hl with ⟨l1,l2,l3,l5⟩
    rcases hr with ⟨r1,r2,r3,r5⟩
    norm_num [copies,combine,mixed,weight,q5,cross,l1,l2,l3,l5,r1,r2,r3,r5]
    simp only [c2,c3,Nat.cast_add]
    constructor <;> ring

theorem five_optimal_subsets (e t : RTree) (he : IsEven e) (hn : leaves t = leaves e) :
    (selections t 5).card ≤ (selections e 5).card ∧
    ((selections t 5).card = (selections e 5).card ↔ BalancedFromFive t) := by
  refine ⟨finite_even_subsets 5 e t (by decide) he hn,?_⟩
  have h := (finite_even_five_all_sizes e he t hn).2
  rw [←(five_specialization t).2.2.2,←(five_specialization e).2.2.2,
    ←selections_count _ _ (by decide),←selections_count _ _ (by decide)] at h
  exact_mod_cast h

end EvenFive
