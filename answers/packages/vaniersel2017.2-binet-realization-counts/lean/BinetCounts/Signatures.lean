module

public import BinetCounts.ParallelBridge
public import BinetCounts.BridgeDefs
public import BinetCounts.SeriesBridge

@[expose] public section

namespace BinetCounts

 theorem Signature.ext' {s t : Signature} (ht : s.taxa = t.taxa)
    (hr : ∀ a b, s.rel a b ↔ t.rel a b) : s = t := by
  cases s
  cases t
  simp only [Signature.mk.injEq]
  refine ⟨ht, ?_⟩
  funext a b
  exact propext (hr a b)

 theorem Signature.series_assoc (s t u : Signature) :
    (s.series t).series u = s.series (t.series u) := by
  apply Signature.ext'
  · exact Finset.union_assoc _ _ _
  · intro a b
    simp only [Signature.series, Finset.mem_union]
    tauto

 @[simp] theorem Signature.series_zero (s : Signature) : s.series .zero = s := by
  apply Signature.ext' <;> simp [Signature.series, Signature.zero]

 @[simp] theorem Signature.zero_series (s : Signature) : Signature.zero.series s = s := by
  apply Signature.ext' <;> simp [Signature.series, Signature.zero]

 theorem seriesSum_append (xs ys : List Signature) :
    seriesSum (xs ++ ys) = (seriesSum xs).series (seriesSum ys) := by
  induction xs with
  | nil => simp [seriesSum]
  | cons x xs ih =>
      simp [seriesSum, ih, Signature.series_assoc]

 @[simp] theorem Side.single_signature (n : Net) :
    (Side.single n).signature = n.signature := by
  apply Signature.ext'
  · simp [Side.signature, Side.single, Side.taxa, Net.signature, Net.taxa, labelsList]
  · intro a b
    simp [Side.signature, Side.single, Net.signature, relList]

/-- The new cross-relations are precisely the high-to-bottom binets. -/
 theorem attach_signature (s : Side) (b : Net) :
    (s.attach b).signature = s.signature.series b.signature := by
  apply Signature.ext'
  · exact gall_taxa s.head s.leftTail s.right b
  · intro a b
    simp only [Net.signature, Side.signature, Side.attach, Net.rel, Signature.series]
    tauto

/-- The actual binet relation of a decoded bracketing is its ordinal sum of
atomic profiles. Bracketing is consequently invisible to dense binet data. -/
 theorem decode_series_signature (t : SerialTree Side Net) :
    t.decode.signature = seriesSum t.signatures := by
  cases t with
  | node left right =>
      cases left with
      | inl side =>
          cases right with
          | inl n =>
              simpa [SerialTree.decode, SerialTree.signatures, seriesSum] using
                attach_signature side n
          | inr r =>
              rw [show (SerialTree.node (.inl side) (.inr r)).decode =
                  side.attach r.decode from rfl, attach_signature]
              simp [SerialTree.signatures, seriesSum, decode_series_signature r]
      | inr l =>
          cases right with
          | inl n =>
              rw [show (SerialTree.node (.inr l) (.inl n)).decode =
                  (Side.single l.decode).attach n from rfl, attach_signature,
                Side.single_signature, decode_series_signature l]
              simp [SerialTree.signatures, seriesSum_append, seriesSum]
          | inr r =>
              rw [show (SerialTree.node (.inr l) (.inr r)).decode =
                  (Side.single l.decode).attach r.decode from rfl, attach_signature,
                Side.single_signature, decode_series_signature l, decode_series_signature r]
              simp [SerialTree.signatures, seriesSum_append]
termination_by sizeOf t

end BinetCounts
