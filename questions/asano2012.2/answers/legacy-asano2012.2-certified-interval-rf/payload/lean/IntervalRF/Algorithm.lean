module

public import IntervalRF.Geometry
public import IntervalRF.Distance
public import IntervalRF.Prefix

@[expose] public section

namespace IntervalRF

open Finset

variable {α G : Type*} [Fintype α] [DecidableEq α]

/-- An encoded cluster carries the disjointness invariant required by range counting.
The positions need not be common among rows. -/
structure EncodedCluster (α : Type*) [Fintype α] where
  position : α → ℕ
  intervals : Finset Interval
  disjoint : DisjointBlocks position intervals

namespace EncodedCluster

def decode (r : EncodedCluster α) : Finset α := cluster r.position r.intervals

def empty : EncodedCluster α where
  position := fun _ => 0
  intervals := ∅
  disjoint := by simp [DisjointBlocks]

end EncodedCluster

variable [AddCommGroup G] [DecidableEq G]

def rowKey (w : α → G) (r : EncodedCluster α) : G := fingerprint w r.decode

/-- The executable specification chooses the first row in a key bucket.
The fast implementation forms all buckets in one sorting pass. -/
def firstRepresentative (rows : List (EncodedCluster α)) (w : α → G) (key : G) :
    EncodedCluster α :=
  (rows.find? fun r => decide (rowKey w r = key)).getD EncodedCluster.empty

/-- Verify one exact rectangle certificate per row against its bucket representative. -/
def certificateChecker (rows : List (EncodedCluster α)) (w : α → G) : Bool :=
  rows.all fun r =>
    let rep := firstRepresentative rows w (rowKey w r)
    decide (EqualityCertificate r.position rep.position r.intervals rep.intervals)

/-- One randomized trial, with rejection represented by `none`. -/
def certifiedTrial (A B : List (EncodedCluster α)) (w : α → G) : Option ℕ :=
  if certificateChecker (A ++ B) w then
    some (rfTwice ((A : Multiset (EncodedCluster α)).map (rowKey w))
      ((B : Multiset (EncodedCluster α)).map (rowKey w)))
  else none

/-- The bucket lookup always returns an input row with the requested input key. -/
theorem firstRepresentative_mem_key (rows : List (EncodedCluster α)) (w : α → G)
    (r : EncodedCluster α) (hr : r ∈ rows) :
    firstRepresentative rows w (rowKey w r) ∈ rows ∧
      rowKey w (firstRepresentative rows w (rowKey w r)) = rowKey w r := by
  unfold firstRepresentative
  cases hfind : rows.find? (fun s => decide (rowKey w s = rowKey w r)) with
  | none =>
      have hn := List.find?_eq_none.mp hfind r hr
      simp at hn
  | some s =>
      simp only [Option.getD_some]
      exact ⟨List.mem_of_find?_eq_some hfind, by simpa using List.find?_some hfind⟩

/-- An accepted check proves equality of each decoded row with its representative. -/
theorem checker_row_eq (rows : List (EncodedCluster α)) (w : α → G)
    (h : certificateChecker rows w = true) (r : EncodedCluster α) (hr : r ∈ rows) :
    r.decode = (firstRepresentative rows w (rowKey w r)).decode := by
  have hc := List.all_eq_true.mp h r hr
  have he : EqualityCertificate r.position
      (firstRepresentative rows w (rowKey w r)).position r.intervals
      (firstRepresentative rows w (rowKey w r)).intervals := by
    exact of_decide_eq_true hc
  exact (equality_certificate_iff _ _ _ _ r.disjoint
    (firstRepresentative rows w (rowKey w r)).disjoint).mp he

/-- The checker accepts every seed that has no collision on different input clusters. -/
theorem checker_accepts_of_collisionFree (rows : List (EncodedCluster α)) (w : α → G)
    (h : Set.InjOn (fingerprint w) {C | C ∈ rows.map EncodedCluster.decode}) :
    certificateChecker rows w = true := by
  apply List.all_eq_true.mpr
  intro r hr
  apply decide_eq_true
  apply (equality_certificate_iff _ _ _ _ r.disjoint
    (firstRepresentative rows w (rowKey w r)).disjoint).mpr
  apply h
  · exact List.mem_map.mpr ⟨r, hr, rfl⟩
  · exact List.mem_map.mpr ⟨_, (firstRepresentative_mem_key rows w r hr).1, rfl⟩
  · exact (firstRepresentative_mem_key rows w r hr).2.symm

/-- The checker rejects exactly those seeds that merge different input clusters. -/
theorem checker_accepts_iff (rows : List (EncodedCluster α)) (w : α → G) :
    certificateChecker rows w = true ↔
      Set.InjOn (fingerprint w) {C | C ∈ rows.map EncodedCluster.decode} := by
  constructor
  · intro h C hC D hD hkey
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hC
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hD
    have hc' := checker_row_eq rows w h c hc
    have hd' := checker_row_eq rows w h d hd
    exact hc'.trans ((congrArg
      (fun k => (firstRepresentative rows w k).decode) hkey).trans hd'.symm)
  · exact checker_accepts_of_collisionFree rows w

/-- No accepted trial can return a wrong multiset Robinson--Foulds distance. -/
theorem certifiedTrial_sound (A B : List (EncodedCluster α)) (w : α → G) (d : ℕ)
    (h : certifiedTrial A B w = some d) :
    d = rfTwice ((A : Multiset (EncodedCluster α)).map EncodedCluster.decode)
      ((B : Multiset (EncodedCluster α)).map EncodedCluster.decode) := by
  unfold certifiedTrial at h
  split at h
  next hcheck =>
    have hi := (checker_accepts_iff (A ++ B) w).mp hcheck
    have hid : Set.InjOn (fingerprint w)
        {C | C ∈ (A : Multiset (EncodedCluster α)).map EncodedCluster.decode +
          (B : Multiset (EncodedCluster α)).map EncodedCluster.decode} := by
      simpa only [Multiset.mem_add, Multiset.mem_coe, Multiset.map_coe,
        List.map_append, List.mem_append] using hi
    have he := rfTwice_map_of_injOn (fingerprint w)
      ((A : Multiset (EncodedCluster α)).map EncodedCluster.decode)
      ((B : Multiset (EncodedCluster α)).map EncodedCluster.decode) hid
    simp only [Multiset.map_map] at he
    have hd := Option.some.inj h
    exact hd.symm.trans he
  next hcheck => simp at h

/-- Exact rectangle-query count for the executable checker specification. -/
def trialQueries (rows : List (EncodedCluster α)) (w : α → G) : ℕ :=
  (rows.map fun r => r.intervals.card *
    (firstRepresentative rows w (rowKey w r)).intervals.card).sum

/-- At most `M s²` rectangle queries are needed when every row has at most `s` intervals. -/
theorem trialQueries_bound (rows : List (EncodedCluster α)) (w : α → G) (s : ℕ)
    (hs : ∀ r ∈ rows, r.intervals.card ≤ s) :
    trialQueries rows w ≤ rows.length * (s * s) := by
  unfold trialQueries
  have hpoint : ∀ r ∈ rows,
      r.intervals.card * (firstRepresentative rows w (rowKey w r)).intervals.card ≤ s * s := by
    intro r hr
    exact Nat.mul_le_mul (hs r hr)
      (hs _ (firstRepresentative_mem_key rows w r hr).1)
  have bound (L : List (EncodedCluster α)) (f : EncodedCluster α → ℕ)
      (hf : ∀ r ∈ L, f r ≤ s * s) : (L.map f).sum ≤ L.length * (s * s) := by
    induction L with
    | nil => simp
    | cons a L ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have hhead := hf a (List.mem_cons_self ..)
        have htail := ih (fun r hr => hf r (List.mem_cons_of_mem a hr))
        simpa [Nat.succ_mul, Nat.add_comm] using Nat.add_le_add hhead htail
  exact bound rows _ hpoint

end IntervalRF
