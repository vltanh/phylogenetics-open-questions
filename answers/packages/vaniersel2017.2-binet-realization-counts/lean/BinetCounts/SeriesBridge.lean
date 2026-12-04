module

public import BinetCounts.BridgeDefs

@[expose] public section

namespace BinetCounts

/-- A network is a terminal series factor precisely when its root is not a gall. -/
theorem encodeSeries_inl_iff (n m : Net) :
    n.encodeSeries = .inl m ↔ n = m ∧ n.SeriesAtom := by
  cases n <;> simp [Net.encodeSeries, Net.SeriesAtom]

 theorem encodeSeries_of_atom (n : Net) (h : n.SeriesAtom) :
    n.encodeSeries = .inl n := by
  exact (encodeSeries_inl_iff n n).2 ⟨rfl, h⟩

/-- Absorbing a singleton series subtree loses no structural information. -/
theorem decodeHigh_highFrom (h : Net) (lt rt : List Net)
    (encoded : Net ⊕ SerialTree Side Net) (he : decodeLow encoded = h) :
    decodeHigh (highFrom h lt rt encoded) = Side.mk h lt rt := by
  unfold highFrom
  split
  next hempty =>
    rcases hempty with ⟨rfl, rfl⟩
    cases encoded with
    | inl n => rfl
    | inr tree =>
        simpa [decodeHigh, Side.single, decodeLow] using congrArg
          (fun n => Side.mk n [] []) he
  next => rfl

/-- Every raw network is recovered exactly, including the order of all side
attachments and every original tree and gall root. -/
theorem decode_encodeSeries (n : Net) : decodeLow n.encodeSeries = n := by
  cases n with
  | leaf a => rfl
  | fork l r => rfl
  | gall h lt rt b =>
      rw [Net.encodeSeries, decodeLow, SerialTree.decode.eq_def]
      change (decodeHigh (highFrom h lt rt h.encodeSeries)).attach
        (decodeLow b.encodeSeries) = Net.gall h lt rt b
      rw [decodeHigh_highFrom h lt rt h.encodeSeries (decode_encodeSeries h),
          decode_encodeSeries b]
      rfl
termination_by sizeOf n

/-- The only series decompositions absorbed from a high side are singleton
attachments whose one subtree itself has a gall root. -/
theorem highFrom_of_atom (s : Side) (hs : s.SeriesAtom) :
    highFrom s.head s.leftTail s.right s.head.encodeSeries = .inl s := by
  rcases s with ⟨h, lt, rt⟩
  unfold highFrom
  split
  next he =>
    rcases he with ⟨rfl, rfl⟩
    have ha : h.SeriesAtom := by
      simpa [Side.SeriesAtom] using hs
    rw [encodeSeries_of_atom h ha]
  next => rfl

/-- The encoding has no residual series-composite terminal pieces. -/
theorem encodeSeries_reduced (n : Net) : LowReduced n.encodeSeries := by
  cases n with
  | leaf a => trivial
  | fork l r => trivial
  | gall h lt rt b =>
      rw [Net.encodeSeries, LowReduced, SerialTree.Reduced.eq_def]
      change HighReduced (highFrom h lt rt h.encodeSeries) ∧ LowReduced b.encodeSeries
      constructor
      · have hh := encodeSeries_reduced h
        unfold highFrom
        split
        next he =>
          cases hec : h.encodeSeries with
          | inl m =>
              have ha : h.SeriesAtom := ((encodeSeries_inl_iff h m).1 hec).2
              exact Or.inr (Or.inr ha)
          | inr tree => simpa [LowReduced, HighReduced, hec] using hh
        next he =>
          change lt ≠ [] ∨ rt ≠ [] ∨ h.SeriesAtom
          tauto
      · exact encodeSeries_reduced b
termination_by sizeOf n

/-- Decoding a reduced series bracketing and encoding it again is the identity. -/
theorem encode_decodeSeries (t : SerialTree Side Net) (ht : t.Reduced) :
    t.decode.encodeSeries = .inr t := by
  cases t with
  | node left right =>
      rw [SerialTree.Reduced.eq_def] at ht
      rcases ht with ⟨hl, hr⟩
      cases left with
      | inl s =>
          cases right with
          | inl b =>
              rw [SerialTree.decode.eq_def]
              simp only [Side.attach, Side.single, Net.encodeSeries]
              change Sum.inr (SerialTree.node
                (highFrom s.head s.leftTail s.right s.head.encodeSeries)
                b.encodeSeries) = _
              rw [highFrom_of_atom s hl, encodeSeries_of_atom b hr]
          | inr r =>
              rw [SerialTree.decode.eq_def]
              simp only [Side.attach, Side.single, Net.encodeSeries]
              change Sum.inr (SerialTree.node
                (highFrom s.head s.leftTail s.right s.head.encodeSeries)
                r.decode.encodeSeries) = _
              rw [highFrom_of_atom s hl, encode_decodeSeries r hr]
      | inr l =>
          cases right with
          | inl b =>
              rw [SerialTree.decode.eq_def]
              simp only [Side.attach, Side.single, Net.encodeSeries]
              change Sum.inr (SerialTree.node
                (highFrom l.decode [] [] l.decode.encodeSeries)
                b.encodeSeries) = _
              rw [encode_decodeSeries l hl, encodeSeries_of_atom b hr]
              rfl
          | inr r =>
              rw [SerialTree.decode.eq_def]
              simp only [Side.attach, Side.single, Net.encodeSeries]
              change Sum.inr (SerialTree.node
                (highFrom l.decode [] [] l.decode.encodeSeries)
                r.decode.encodeSeries) = _
              rw [encode_decodeSeries l hl, encode_decodeSeries r hr]
              rfl
termination_by sizeOf t

/-- Exact serial factorization, with a concrete inverse, of the published
root-component grammar. In particular there is no collision of distinct
bracketings, and no original network is omitted. -/
def seriesEquiv : Net ≃ {x : Net ⊕ SerialTree Side Net // LowReduced x} where
  toFun n := ⟨n.encodeSeries, encodeSeries_reduced n⟩
  invFun x := decodeLow x.1
  left_inv := decode_encodeSeries
  right_inv x := by
    apply Subtype.ext
    rcases x with ⟨x, hx⟩
    cases x with
    | inl n => exact encodeSeries_of_atom n hx
    | inr t => exact encode_decodeSeries t hx

/-- Restricting to canonical labelled networks preserves the exact bijection.
Validity is tested on the actual decoded network, not on an arbitrary count. -/
def validSeriesEquiv : {n : Net // n.Valid} ≃
    {x : {x : Net ⊕ SerialTree Side Net // LowReduced x} //
      (decodeLow x.1).Valid} where
  toFun n := ⟨seriesEquiv n.1, by simpa [seriesEquiv, decode_encodeSeries] using n.2⟩
  invFun x := ⟨decodeLow x.1.1, x.2⟩
  left_inv n := by apply Subtype.ext; exact decode_encodeSeries n.1
  right_inv x := by
    apply Subtype.ext
    exact seriesEquiv.right_inv x.1

end BinetCounts
