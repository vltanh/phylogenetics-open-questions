import QuadraticConsensus.Main

/-! Same target statements as Challenge, with proof bodies. Never imports Challenge. -/

namespace QuadraticConsensusChallenge
open QuadraticConsensus
variable {n m : ℕ}

theorem parent_iff_next (d : Data n m) (hd : Valid d) (hs : Sorted d) (u v : Fin m) :
    parent d hd u = some v ↔ next d u v := by
  exact QuadraticConsensus.parent_iff_next d hd hs u v

theorem representative_independent (d : Data n m) (hd : Valid d) (hs : Sorted d)
    (u : Fin m) (x : Fin n) (hx : x ∈ d.S u) :
    lastSeen d x u.val = parent d hd u := by
  exact QuadraticConsensus.representative_independent d hd hs u x hx

theorem head_cover_iff (d : Data n m) (hd : Valid d) {h p : Fin m} (hh : isHead d h) :
    cover d h p ↔ d.H p = d.S h ∧ fibreMinimal d p := by
  exact QuadraticConsensus.head_cover_iff d hd hh

theorem nonhead_cover_iff (d : Data n m) (hd : Valid d) {p q : Fin m} (hp : ¬ isHead d p) :
    cover d p q ↔ next d p q := by
  exact QuadraticConsensus.nonhead_cover_iff d hd hp

theorem unmarked_iff_minimal (d : Data n m) (hd : Valid d) (hs : Sorted d)
    (q : Fin m) (hq : (d.H q).Nonempty) :
    ¬ marked d hd q ↔ fibreMinimal d q := by
  exact QuadraticConsensus.unmarked_iff_minimal d hd hs q hq

theorem minima_at_most_two (d : Data n m) (hd : Valid d) (hs : Sorted d) (h : Fin m) :
    (minima d hd h).card ≤ 2 := by
  exact QuadraticConsensus.minima_at_most_two d hd hs h

theorem outsideNext_iff_next (d : Data n m) (hd : Valid d) {h p u : Fin m}
    (hh : d.H h = ∅) (hp : d.H p = d.S h) (hn : (d.H p).Nonempty) :
    outsideNext d p u ↔ next d h u := by
  exact QuadraticConsensus.outsideNext_iff_next d hd hh hp hn

theorem exact_directed_graph (d : Data n m) (hd : Valid d) (hs : Sorted d) :
    fastArc d hd = sourceArc d := by
  exact QuadraticConsensus.exact_directed_graph d hd hs

theorem exact_source_algorithm3 (d : Data n m) (hd : Valid d) (hs : Sorted d) :
    fastArc d hd = literalSourceArc d := by
  exact QuadraticConsensus.exact_source_algorithm3 d hd hs

theorem pointer_writes_bound (d : Data n m) :
    pointerWrites d ≤ m*n := by
  exact QuadraticConsensus.pointer_writes_bound d

theorem quadratic_budget (hn : 1 ≤ n) (hm : m ≤ 3*n) :
    reconstructionBudget n m ≤ 7*n*n := by
  exact QuadraticConsensus.quadratic_budget hn hm

theorem consensus_budget_bound {t : ℕ} (ht : 1 ≤ t) (hn : 1 ≤ n) (hm : m ≤ 3*n) :
    consensusBudget t n m ≤ 8*t*n*n := by
  exact QuadraticConsensus.consensus_budget_bound ht hn hm

end QuadraticConsensusChallenge
