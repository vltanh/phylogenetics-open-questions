module

public import Bicomb.LiftInterior

@[expose] public noncomputable section

namespace Bicomb.Lift.Form
open scoped Classical
open GroupElimination (fac)

variable {a b c x : Labels} {t u : Hierarchy}

theorem exchangeable (f : Form) : Exchangeable f.count := by
  induction f with
  | leaf =>
    intro x _ t σ
    simp only [count,binary_image_iff,Finset.card_image_of_injective _ σ.injective]
  | node l r hl hr => exact branch_exchangeable _ _ _ hl hr

def link (l r : Form) := if l.size ≤ r.size then node l r else node r l

theorem count_link (l r : Form) (ht : Binary a t) (hu : Binary b u) (hd : Disjoint a b) :
    (link l r).count (a ∪ b) (fork a b t u) =
      l.count a t * r.count b u + l.count b u * r.count a t := by
  unfold link
  split
  · exact count_node _ _ ht hu hd
  rw [count_node _ _ ht hu hd]
  ring

/-- One entry for each proper clade with k leaves, keeping multiplicities. -/
def prune (k : ℕ) : Form → List Form
  | leaf => []
  | node l r =>
    (if r.size = k then [l] else []) ++ (if l.size = k then [r] else []) ++
    (prune k l).map (fun z => link z r) ++ (prune k r).map (fun z => link l z)

def eval (L : List Form) (x : Labels) (t : Hierarchy) : ℝ :=
  (L.map fun f => f.count x t).sum

theorem eval_append (L M : List Form) (x : Labels) (t : Hierarchy) :
    eval (L ++ M) x t = eval L x t + eval M x t := by simp [eval]

theorem eval_single (f : Form) (e : Prop) [Decidable e] (x : Labels) (t : Hierarchy) :
    eval (if e then [f] else []) x t = if e then f.count x t else 0 := by
  split <;> simp [eval]

private theorem eval_left (L : List Form) (r : Form) (ht : Binary a t)
    (hu : Binary b u) (hd : Disjoint a b) :
    eval (L.map (fun z => link z r)) (a ∪ b) (fork a b t u) =
      eval L a t * r.count b u + eval L b u * r.count a t := by
  induction L with
  | nil => simp [eval]
  | cons f l ih =>
    simp only [eval,List.map_cons,List.sum_cons,count_link _ _ ht hu hd] at ih ⊢
    rw [ih]
    ring

private theorem eval_right (l : Form) (L : List Form) (ht : Binary a t)
    (hu : Binary b u) (hd : Disjoint a b) :
    eval (L.map (fun z => link l z)) (a ∪ b) (fork a b t u) =
      l.count a t * eval L b u + l.count b u * eval L a t := by
  induction L with
  | nil => simp [eval]
  | cons f s ih =>
    simp only [eval,List.map_cons,List.sum_cons,count_link _ _ ht hu hd] at ih ⊢
    rw [ih]
    ring

private theorem eval_link_tip (L : List Form) (g : Form → Form → Form)
    (h : ∀ l r : Form, g l r = node l r ∨ g l r = node r l) (r : Form) (i : ℕ) :
    eval (L.map (fun z => g z r)) {i} {{i}} = 0 := by
  induction L with
  | nil => simp [eval]
  | cons f s ih =>
    simp only [eval,List.map_cons,List.sum_cons] at ih ⊢
    rcases h f r with e|e <;> rw [ih,e,count,branch_tip,add_zero]

/-- The labelled insertion sum equals k! times the sum over shape deletions. -/
theorem cut_count (f : Form) (hc : c.Nonempty) (ht : Binary x t) (hd : Disjoint x c) :
    cut f.count c x t = fac c.card * eval (prune c.card f) x t := by
  induction f generalizing x t with
  | leaf =>
    have hm := positive_size ht
    have hn := Finset.card_pos.mpr hc
    have he : (x ∪ c).card ≠ leaf.size := by rw [Finset.card_union_of_disjoint hd,size]; omega
    simp [cut,leaf.count_size he,prune,eval]
  | node l r hl hr =>
    rw [prune,eval_append,eval_append,eval_append,eval_single,eval_single,count]
    cases ht with
    | leaf i =>
      rw [cut_branch_tip _ _ _ _ hd,l.total_count,r.total_count,
        eval_link_tip _ link (by intros; unfold link; split <;> simp),
        eval_link_tip _ (fun v z => link z v) (by intros; unfold link; split <;> simp)]
      by_cases h₁ : l.size = c.card <;> by_cases h₂ : r.size = c.card <;>
        simp [h₁,h₂,eq_comm (a := c.card)] <;> ring
    | @node a b t u ht hu hab =>
      obtain ⟨ha,hb⟩ := Finset.disjoint_union_left.mp hd
      rw [cut_branch _ _ _ ht hu hab hd,l.total_count,r.total_count,
        eval_left _ _ ht hu hab,eval_right _ _ ht hu hab,
        hl ht ha,hl hu hb,hr ht ha,hr hu hb]
      by_cases h₁ : l.size = c.card <;> by_cases h₂ : r.size = c.card <;>
        simp [h₁,h₂,eq_comm (a := c.card)] <;> ring

end Bicomb.Lift.Form
