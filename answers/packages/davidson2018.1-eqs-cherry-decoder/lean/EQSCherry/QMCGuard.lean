module

public import EQSCherry.Recovery

@[expose] public section

namespace EQSCherry
open Finset
variable {α : Type*} [DecidableEq α]

/-- The ordinary QMC right-child routing for a two-leaf cut is precisely the
cherry quotient, after naming that child's artificial taxon `x`. -/
theorem qmc_pair_projection {U : Finset α} {x y : α} {Q : List (Quartet α)}
    (valid : ∀ q ∈ Q, q.In U) :
    qmcSideRecords (U \ {x,y}) x Q = quotientRecords (collapse x y) Q := by
  have point (z : α) (hz : z ∈ U) :
      (if z ∈ U \ {x,y} then z else x) = collapse x y z := by
    by_cases zx : z = x <;> by_cases zy : z = y <;>
      simp_all [collapse]
  unfold qmcSideRecords quotientRecords
  congr 1
  apply List.map_congr_left
  intro q hq
  obtain ⟨ha,hb,hc,hd⟩ := valid q hq
  cases q with
  | mk a b c d =>
    simp only [Quartet.map]
    rw [point a ha,point b hb,point c hc,point d hd]

/-- No four-distinct-label record can enter the three-leaf child of a pair cut. -/
theorem qmc_pair_left_empty (x y : α) (Q : List (Quartet α)) :
    quotientRecords (qmcPairLeftMap x y) Q = [] := by
  have bad (q : Quartet α) : ¬(q.map (qmcPairLeftMap x y)).Distinct := by
    let f := qmcPairLeftMap x y
    have range (z : α) : f z = some x ∨ f z = some y ∨ f z = none := by
      by_cases zx : z = x
      · subst z; exact Or.inl (by simp [f,qmcPairLeftMap])
      · by_cases zy : z = y
        · subst z; exact Or.inr (Or.inl (by simp [f,qmcPairLeftMap]))
        · exact Or.inr (Or.inr (by simp [f,qmcPairLeftMap,zx,zy]))
    have ha := range q.a
    have hb := range q.b
    have hc := range q.c
    have hd := range q.d
    change ¬(f q.a ≠ f q.b ∧ f q.a ≠ f q.c ∧ f q.a ≠ f q.d ∧
      f q.b ≠ f q.c ∧ f q.b ≠ f q.d ∧ f q.c ≠ f q.d)
    rcases ha with ha|ha|ha <;> rcases hb with hb|hb|hb <;>
      rcases hc with hc|hc|hc <;> rcases hd with hd|hd|hd <;> simp_all
  unfold quotientRecords
  apply List.filter_eq_nil_iff.mpr
  intro r hr
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
  simp [bad q]

/-- Literal split-family grafting of QMC's terminal pair child agrees with
cherry expansion, for every binary right child on the appropriate leaf set. -/
theorem qmc_pair_graft {U : Finset α} {x y : α} {R : Finset (Finset α)}
    (hx : x ∈ U) (hy : y ∈ U) (ne : x ≠ y)
    (hR : BinarySystem (U.erase y) R) :
    qmcPairGraft U x y R = expandSides U x y R := by
  let V : Finset (Option α) := {some x,some y,none}
  let f := qmcPairLeftMap x y
  have px : pull U f {some x} = {x} := by
    ext z
    by_cases zx : z = x <;> by_cases zy : z = y <;>
      simp_all [pull,f,qmcPairLeftMap]
  have py : pull U f {some y} = {y} := by
    ext z
    by_cases zx : z = x <;> by_cases zy : z = y <;>
      simp_all [pull,f,qmcPairLeftMap]
  have pn : pull U f {none} = U \ {x,y} := by
    ext z
    by_cases zx : z = x <;> by_cases zy : z = y <;>
      simp_all [pull,f,qmcPairLeftMap]
  have cx : pull U f (V \ {some x}) = U \ {x} := by
    ext z
    by_cases zx : z = x <;> by_cases zy : z = y <;>
      simp_all [pull,f,qmcPairLeftMap,V]
  have cy : pull U f (V \ {some y}) = U \ {y} := by
    ext z
    by_cases zx : z = x <;> by_cases zy : z = y <;>
      simp_all [pull,f,qmcPairLeftMap,V]
  have cn : pull U f (V \ {none}) = {x,y} := by
    ext z
    by_cases zx : z = x <;> by_cases zy : z = y <;>
      simp_all [pull,f,qmcPairLeftMap,V]
  have left : (trivialSides V).image (pull U f) =
      {{x},{y},U \ {x,y},U \ {x},U \ {y},{x,y}} := by
    simp only [trivialSides,V,Finset.image_union,Finset.image_insert,
      Finset.image_singleton]
    rw [px,py,pn,cx,cy,cn]
    ext A
    simp only [mem_union,mem_insert,mem_singleton]
    tauto
  have xu : x ∈ U.erase y := by simp [hx,ne]
  have p : pull U (collapse x y) {x} = {x,y} := by
    ext z
    by_cases zx : z = x <;> by_cases zy : z = y <;>
      simp_all [pull,collapse]
  have c : pull U (collapse x y) ((U.erase y) \ {x}) = U \ {x,y} := by
    ext z
    by_cases zx : z = x <;> by_cases zy : z = y <;>
      simp_all [pull,collapse]
  have rp : {x,y} ∈ R.image (pull U (collapse x y)) :=
    mem_image.mpr ⟨{x},hR.singleton x xu,p⟩
  have rc : U \ {x,y} ∈ R.image (pull U (collapse x y)) :=
    mem_image.mpr ⟨(U.erase y) \ {x},hR.complement _ (hR.singleton x xu),c⟩
  change (trivialSides V).image (pull U f) ∪
    R.image (pull U (collapse x y)) = expandSides U x y R
  rw [left]
  ext A
  simp only [expandSides,mem_union,mem_insert,mem_singleton]
  aesop

/-- Every guarded QMC execution on a path-covering system returns the hidden
tree, and the ordinary cut oracle is never called. The fallback is unrestricted. -/
theorem guarded_qmc_correct {U : Finset α} {S R : Finset (Finset α)}
    {Q : List (Quartet α)} {calls : ℕ}
    (hS : BinarySystem U S) (hQ : PathCover U S Q)
    (run : GuardedQMC U Q R calls) : R = S ∧ calls = 0 := by
  induction run generalizing S with
  | stop U Q hn => exact ⟨(three_taxon_sides hS hn).symm,rfl⟩
  | @guard U Q R x y calls large hx hy ne zero right ih =>
    have ch := (zeroGood_iff_cherry hS large hQ hx hy ne).mp zero
    have fib := cherry_side_fibers hS hx hy ch
    have hs := quotient_system hS (collapse x y) fib
    have hq := quotient_pathCover hS (collapse x y) fib hQ
    rw [collapse_image hx hy ne] at hs hq
    have route := qmc_pair_projection (x := x) (y := y) (fun q h => (hQ.displayed q h).2.1)
    have hq' : PathCover (U.erase y) (quotientSides U (collapse x y) S)
        (qmcSideRecords (U \ {x,y}) x Q) := by rw [route]; exact hq
    obtain ⟨eq,hcalls⟩ := ih hs hq'
    refine ⟨?_,hcalls⟩
    rw [eq,qmc_pair_graft hx hy ne hs]
    exact expand_quotient hS hx hy ch
  | @fallback U Q R large unguarded furtherCalls =>
    obtain ⟨x,hx,y,hy,ch⟩ := cherry_exists hS (by omega)
    have zero := (zeroGood_iff_cherry hS large hQ hx hy ch.1).mpr ch
    exact (unguarded x hx y hy ch.1 zero).elim

/-- Guarded QMC has a complete zero-oracle-call execution on every path-covering
system, with no fixed bound on the number of taxa. -/
theorem guarded_qmc_exists {U : Finset α} {S : Finset (Finset α)}
    {Q : List (Quartet α)} (hS : BinarySystem U S) (hn : 3 ≤ U.card)
    (hQ : PathCover U S Q) : GuardedQMC U Q S 0 := by
  induction hncard : U.card using Nat.strong_induction_on generalizing U S Q with
  | ind n ih =>
    by_cases three : U.card = 3
    · rw [three_taxon_sides hS three]
      exact .stop U Q three
    have large : 4 ≤ U.card := by omega
    obtain ⟨x,hx,y,hy,ch⟩ := cherry_exists hS hn
    have fib := cherry_side_fibers hS hx hy ch
    have hs := quotient_system hS (collapse x y) fib
    have hq := quotient_pathCover hS (collapse x y) fib hQ
    rw [collapse_image hx hy ch.1] at hs hq
    have size : (U.erase y).card + 1 = U.card := card_erase_add_one hy
    have right := ih (U.erase y).card (by omega) hs (by omega) hq rfl
    have route := qmc_pair_projection (x := x) (y := y) (fun q h => (hQ.displayed q h).2.1)
    have right' : GuardedQMC (U.erase y) (qmcSideRecords (U \ {x,y}) x Q)
        (quotientSides U (collapse x y) S) 0 := by rw [route]; exact right
    have run := GuardedQMC.guard large hx hy ch.1
      ((zeroGood_iff_cherry hS large hQ hx hy ch.1).mpr ch) right'
    have graft : qmcPairGraft U x y (quotientSides U (collapse x y) S) = S := by
      rw [qmc_pair_graft hx hy ch.1 hs]
      exact expand_quotient hS hx hy ch
    exact graft ▸ run

end EQSCherry
