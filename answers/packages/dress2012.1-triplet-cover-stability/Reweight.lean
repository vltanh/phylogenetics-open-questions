module

public import TripletStability

@[expose] public section
namespace TripletStability

variable {X : Type*} [DecidableEq X]

/-- Reassign internal depths on a fixed shape. The leaf set below each fork uniquely
identifies that fork in a properly labelled binary tree. -/
def reweight (w : Finset X → ℝ) : Branch X → Branch X
  | .leaf x => .leaf x
  | .fork _ l r => .fork (w (leaves l ∪ leaves r)) (reweight w l) (reweight w r)

@[simp] theorem leaves_reweight (w : Finset X → ℝ) (t : Branch X) : leaves (reweight w t)=leaves t := by
  induction t <;> simp [reweight,leaves, *]

@[simp] theorem proper_reweight (w : Finset X → ℝ) (t : Branch X) : Proper (reweight w t) ↔ Proper t := by
  induction t <;> simp [reweight,Proper, *]

@[simp] theorem covered_reweight (w : Finset X → ℝ) (U : Finset X) (E : X → X → Prop) (t : Branch X) :
    Covered U E (reweight w t) ↔ Covered U E t := by
  induction t <;> simp [reweight,Covered, *]

theorem difference_dist (p q : X → ℝ) (u v : Finset X → ℝ) (t : Branch X) (x y : X) :
    dist (p-q) (reweight (u-v) t) x y =
      dist p (reweight u t) x y - dist q (reweight v t) x y := by
  induction t with
  | leaf => simp [reweight,dist]
  | fork h l r il ir =>
    simp only [reweight,dist,leaves_reweight]
    split
    · exact il
    · split
      · exact ir
      · simp [Pi.sub_apply]; ring

def metric (o : X) (t : Branch X) (p : X → ℝ) (w : Finset X → ℝ) :=
  dist p (rooted o (reweight w t))

theorem metric_difference (o : X) (t : Branch X) (p q : X → ℝ) (w v : Finset X → ℝ) (x y : X) :
    metric o t (p-q) (w-v) x y = metric o t p w x y - metric o t q v x y := by
  simp only [metric,rooted,dist,leaves_reweight]
  split
  · simp
  · split
    · exact difference_dist _ _ _ _ _ _ _
    · simp [Pi.sub_apply]; ring

/-- The all-pairs discrepancy for two explicit weightings of exactly the same shape. -/
theorem two_weightings {ε : ℝ} (hε : 0 ≤ ε) (o : X) (h : ℝ) (l r : Branch X)
    (p q : X → ℝ) (w v : Finset X → ℝ) (E : X → X → Prop)
    (pr : Proper (rooted o (.fork h l r)))
    (cover : Covered (leaves (rooted o (.fork h l r))) E (.fork h l r))
    (measured : ∀ x y, E x y →
      |metric o (.fork h l r) p w x y - metric o (.fork h l r) q v x y| ≤ ε) :
    ∀ x ∈ leaves (rooted o (.fork h l r)), ∀ y ∈ leaves (rooted o (.fork h l r)), x ≠ y →
      |metric o (.fork h l r) p w x y - metric o (.fork h l r) q v x y| ≤
      (2*((leaves (rooted o (.fork h l r))).card : ℝ)-5)*ε := by
  let t := Branch.fork h l r
  let h' := (w-v) (leaves l ∪ leaves r)
  have eq : leaves (rooted o (reweight (w-v) t)) = leaves (rooted o t) := by simp [rooted,leaves]
  have pr' : Proper (rooted o (reweight (w-v) t)) := by simpa [t,rooted,Proper] using pr
  have cov' : Covered (leaves (rooted o (reweight (w-v) t))) E (reweight (w-v) t) := by
    rw [eq,covered_reweight]; exact cover
  have err : ∀ x y, E x y → |dist (p-q) (rooted o (reweight (w-v) t)) x y| ≤ ε :=
    by
      intro x y edge
      change |metric o t (p-q) (w-v) x y| ≤ ε
      rw [metric_difference]
      exact measured x y edge
  have bound := fixed_topology_bound hε o h' (reweight (w-v) l) (reweight (w-v) r) (p-q) E pr' cov' err
  change ∀ x ∈ leaves (rooted o (reweight (w-v) t)), ∀ y ∈ leaves (rooted o (reweight (w-v) t)), x ≠ y →
    |metric o t (p-q) (w-v) x y| ≤ (2*((leaves (rooted o (reweight (w-v) t))).card : ℝ)-5)*ε at bound
  simpa only [eq,metric_difference] using bound

end TripletStability
