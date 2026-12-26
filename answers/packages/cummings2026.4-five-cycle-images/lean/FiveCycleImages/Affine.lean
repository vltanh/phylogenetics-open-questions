module

public import FiveCycleImages.FullDefs
public import FiveCycleImages.Central
public import FiveCycleImages.Next
public import FiveCycleImages.Pair
public import FiveCycleImages.Pendant

@[expose] public noncomputable section

namespace FiveCycleImages


lemma orient_twice (rev : Bool) (u : CF) : orient rev (orient rev u) = u := by
  cases rev
  · rfl
  funext i
  fin_cases i <;> rfl

lemma reduce_expand0 (q : Obs9) : reduce0 (expand0 q) = q := by
  unfold reduce0
  apply obs9_eq <;> simp [expand0] <;> ring

lemma reduce_expand1 (q : Obs8) : reduce1 (expand1 q) = q := by
  unfold reduce1
  apply obs8_eq <;> simp [expand1] <;> ring

lemma reduce_expand4 (q : Obs9) : reduce4 (expand4 q) = q := by
  unfold reduce4
  apply obs9_eq <;> simp [expand4] <;> ring

lemma reduce_expand5 (q : Obs9) : reduce5 (expand5 q) = q := by
  unfold reduce5
  apply obs9_eq <;> simp [expand5] <;> ring

lemma reduce_expand6 (q : Obs8) : reduce6 (expand6 q) = q := by
  unfold reduce6
  apply obs8_eq <;> simp [expand6] <;> ring

end FiveCycleImages
