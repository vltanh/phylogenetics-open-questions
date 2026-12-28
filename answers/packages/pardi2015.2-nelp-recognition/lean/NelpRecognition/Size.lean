module

public import NelpRecognition.Visible
public import NelpRecognition.Arms
public import NelpRecognition.Bounds

set_option autoImplicit false

@[expose] public noncomputable section
namespace NelpRecognition

open NelpRecognition.Metric NelpRecognition.Metric.Trace Finset
open scoped Classical

variable {n m : ℕ}
variable {N : Network n m} {S : Finset (FullTreeCode m)} {x : Fin m}
variable {u v : Vert n} {p q : Metric.WeightedPath n}

private theorem trail_bound (hf : FunnelFree N) (hs : isSignature N S)
    (hp : follows N.graph N.graph.root v p) (hq : follows N.graph v (N.labels x) q) :
    q.length ≤ ((forksAt S x).filter fun d => Metric.pathLength p < d).card + 1 := by
  induction q generalizing p v with
  | nil => simp
  | cons e q ih =>
    obtain ⟨a,w,b⟩ := e
    obtain ⟨eq,hw,hb⟩ := consPath.mp hq
    subst v
    by_cases z : q = []
    · simp [z]
    have arc' : arc N.graph a b := ⟨w,hw⟩
    have ne : b ≠ N.graph.root := fun e => N.noIncomingRoot a (e ▸ arc')
    have step : follows N.graph a b [(a,w,b)] := consPath.mpr ⟨rfl,hw,nilPath.mpr rfl⟩
    have hit := exposes hf hs (appendPath hp step) hb (branch_of_suffix hb hf ne z)
    have lt : Metric.pathLength p < Metric.pathLength (p ++ [(a,w,b)]) := by
      simpa using N.positive _ _ _ hw
    have smaller : ((forksAt S x).filter fun d => Metric.pathLength (p ++ [(a,w,b)]) < d)
        ⊂ ((forksAt S x).filter fun d => Metric.pathLength p < d) := by
      refine ⟨?_,?_⟩
      · intro d hd
        obtain ⟨h,ht⟩ := mem_filter.mp hd
        exact mem_filter.mpr ⟨h,lt.trans ht⟩
      · intro h
        exact lt_irrefl _ (mem_filter.mp (h (mem_filter.mpr ⟨hit,lt⟩))).2
    exact Nat.succ_le_succ ((ih (appendPath hp step) hb).trans (card_lt_card smaller))

theorem path_limit (hf : FunnelFree N) (hs : isSignature N S)
    (hp : follows N.graph N.graph.root (N.labels x) p) :
    p.length ≤ (forksAt S x).card + 1 ∧ (forksAt S x).card ≤ S.card * (m - 1) := by
  constructor
  · have e : follows N.graph N.graph.root N.graph.root [] := nilPath.mpr rfl
    exact (trail_bound hf hs e hp).trans (Nat.add_le_add_right (card_filter_le ..) 1)
  · refine card_biUnion_le.trans ?_
    rw [← smul_eq_mul]
    apply sum_le_card_nsmul
    intro t _
    exact card_image_le.trans (by simp [card_erase_of_mem])

theorem support_limit (hf : FunnelFree N) (hs : isSignature N S)
    (R : Finset (FullTreeCode m))
    (P : FullTreeCode m → Fin m → Metric.WeightedPath n)
    (chosen : ∀ t ∈ R, pathsMap N (P t)) :
    (R.biUnion fun t => footprint (P t)).card ≤ R.card * (m * (S.card * (m - 1) + 1)) ∧
    ∀ e ∈ R.biUnion (fun t => footprint (P t)), e.2.1 ∈ alphabet S := by
  constructor
  · refine card_biUnion_le.trans ?_
    rw [← smul_eq_mul]
    apply sum_le_card_nsmul
    intro t ht
    rw [footprint]
    refine card_biUnion_le.trans ?_
    apply le_trans (b := (univ : Finset (Fin m)).card • (S.card * (m - 1) + 1))
    · apply sum_le_card_nsmul
      intro x _
      obtain ⟨first,last⟩ := path_limit hf hs ((chosen t ht).1 x)
      exact (List.toFinset_card_le _).trans (first.trans (Nat.add_le_add_right last 1))
    · simp
  · intro e he
    obtain ⟨t,ht,h⟩ := mem_biUnion.mp he
    obtain ⟨x,_,hx⟩ := mem_biUnion.mp h
    exact option_observed hf hs ((chosen t ht).1 x) e (List.mem_toFinset.mp hx)

end NelpRecognition
