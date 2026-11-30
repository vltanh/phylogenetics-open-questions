module

public import BinetCounts.ParallelBridge
public import BinetCounts.SeriesBridge

@[expose] public section

namespace BinetCounts

/-- A labelled binet profile; pairs absent in both directions have tree type. -/
structure Signature where
  taxa : Finset ℕ
  rel : ℕ → ℕ → Prop

 theorem Signature.ext' {s t : Signature} (ht : s.taxa = t.taxa)
    (hr : ∀ a b, s.rel a b ↔ t.rel a b) : s = t := by
  cases s
  cases t
  simp only [Signature.mk.injEq]
  refine ⟨ht, ?_⟩
  funext a b
  exact propext (hr a b)

 def Signature.zero : Signature := ⟨∅, fun _ _ => False⟩

 def Signature.parallel (s t : Signature) : Signature :=
  ⟨s.taxa ∪ t.taxa, fun a b => s.rel a b ∨ t.rel a b⟩

 def Signature.series (s t : Signature) : Signature :=
  ⟨s.taxa ∪ t.taxa,
    fun a b => s.rel a b ∨ t.rel a b ∨ (a ∈ s.taxa ∧ b ∈ t.taxa)⟩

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

 def seriesSum : List Signature → Signature
  | [] => .zero
  | s :: ss => s.series (seriesSum ss)

 theorem seriesSum_append (xs ys : List Signature) :
    seriesSum (xs ++ ys) = (seriesSum xs).series (seriesSum ys) := by
  induction xs with
  | nil => simp [seriesSum]
  | cons x xs ih =>
      simp [seriesSum, ih, Signature.series_assoc]

 def Net.signature (n : Net) : Signature := ⟨n.taxa, n.rel⟩

 def Side.signature (s : Side) : Signature :=
  ⟨s.taxa, fun a b => s.head.rel a b ∨ relList s.leftTail a b ∨ relList s.right a b⟩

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

/-- Atomic profiles in their forced series order. -/
 def SerialTree.signatures : SerialTree Side Net → List Signature
  | .node left right =>
      (match left with
        | .inl s => [s.signature]
        | .inr t => t.signatures) ++
      (match right with
        | .inl n => [n.signature]
        | .inr t => t.signatures)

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
