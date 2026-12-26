module
public import SShape.Main
public noncomputable section

namespace SShapeChallenge
open SShape
open scoped BigOperators

theorem hook_identity (t : Tree) : t.score=Real.log t.hook :=
  SShape.hook_identity t

theorem yule_probability (t : Tree) :
    (t.weight .yule : ℝ)/total .yule t.size=Real.exp (-t.score) :=
  SShape.yule_probability t

theorem finite_mean (M : Model) (n : ℕ) (hn : 1≤n) : mean M n=mu M n :=
  SShape.finite_mean M n hn

theorem finite_variance (M : Model) (n : ℕ) (hn : 1≤n) :
    variance M n=∑ k ∈ Finset.Icc 2 n, clade M n k*rootVar M k :=
  SShape.finite_variance M n hn

theorem externalTree_skeleton (t : Tree) : t.skeleton.externalTree = t :=
  SShape.externalTree_skeleton t

theorem skeleton_externalTree (s : Skeleton) : s.externalTree.skeleton = s :=
  SShape.skeleton_externalTree s

theorem skeleton_key_count (t : Tree) : t.skeleton.keys = t.size-1 :=
  SShape.skeleton_key_count t

theorem skeleton_score (t : Tree) : t.skeleton.shape = t.score :=
  SShape.skeleton_score t

theorem uniform_probability (t : Tree) :
    (t.weight .uniform : ℝ) / total .uniform t.size = 1 / cat (t.size-1) :=
  SShape.uniform_probability t

theorem likelihood_optimal (n : ℕ) (classifyYule : Tree → Bool) :
    error .yule n + error .uniform n ≤
      average .yule n (fun t => if classifyYule t then 0 else 1) +
        average .uniform n (fun t => if classifyYule t then 1 else 0) :=
  SShape.likelihood_optimal n classifyYule

theorem add_errors_transfer (n : ℕ) (classifyYule : Tree → Bool) (bound : ℝ)
    (hY : average .yule n (fun t => if classifyYule t then 0 else 1) ≤ bound)
    (hU : average .uniform n (fun t => if classifyYule t then 1 else 0) ≤ bound) :
    ∀ M, error M n ≤ 2*bound :=
  SShape.add_errors_transfer n classifyYule bound hY hU

end SShapeChallenge
