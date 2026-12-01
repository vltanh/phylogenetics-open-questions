module

public import CaterpillarFilter

@[expose] public section

namespace CaterpillarProjection

variable {V : Type*}

structure QuartetVote (V : Type*) where
  a : V
  b : V
  c : V
  d : V
  distinct : [a,b,c,d].Nodup
  weight : ℤ

/-- Two positive betweenness predicates expressing the complement of the given middle. -/
def otherMiddles (a v b : ℕ) : ℕ := between v a b + between a b v

theorem unique_middle (a v b : ℕ) (h : [a,v,b].Nodup) :
    between a v b + otherMiddles a v b = 1 := by
  simp [List.nodup_cons] at h
  unfold otherMiddles between
  split_ifs <;> omega

def positiveVotes (a b c d : ℕ) : ℕ :=
  otherMiddles a c b + otherMiddles a d b + otherMiddles c a d + otherMiddles c b d

def quartetScore (rank : V → ℕ) (q : QuartetVote V) : ℤ :=
  q.weight * separated (rank q.a) (rank q.b) (rank q.c) (rank q.d)

def positiveScore (rank : V → ℕ) (q : QuartetVote V) : ℤ :=
  q.weight * positiveVotes (rank q.a) (rank q.b) (rank q.c) (rank q.d)

theorem local_score (rank : V → ℕ) (inj : Function.Injective rank) (q : QuartetVote V) :
    2 * quartetScore rank q + 2*q.weight = positiveScore rank q := by
  obtain ⟨a,b,c,d,distinct,w⟩ := q
  have nd : [rank a,rank b,rank c,rank d].Nodup := distinct.map inj
  have h₀ := interval_identity _ _ _ _ nd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
    and_true, not_or] at nd
  have choice (x y z:ℕ) (h : [x,y,z].Nodup) := unique_middle x y z h
  have h₁ := choice (rank a) (rank c) (rank b) (by simp_all [List.nodup_cons]; aesop)
  have h₂ := choice (rank a) (rank d) (rank b) (by simp_all [List.nodup_cons]; aesop)
  have h₃ := choice (rank c) (rank a) (rank d) (by simp_all [List.nodup_cons]; aesop)
  have h₄ := choice (rank c) (rank b) (rank d) (by simp_all [List.nodup_cons]; aesop)
  have hp : 2 * separated (rank a) (rank b) (rank c) (rank d) + 2 =
      positiveVotes (rank a) (rank b) (rank c) (rank d) := by unfold positiveVotes; omega
  have hz : (2:ℤ) * (separated (rank a) (rank b) (rank c) (rank d) : ℤ) + 2 =
      (positiveVotes (rank a) (rank b) (rank c) (rank d) : ℤ) := by exact_mod_cast hp
  simp only [quartetScore, positiveScore]
  linear_combination w * hz

/-- For every finite vote list and every leaf order, eight positive ternary votes per
weighted row preserve twice the centered quartet objective. -/
theorem projection_score (rows : List (QuartetVote V)) (rank : V → ℕ)
    (inj : Function.Injective rank) :
    2 * (3*(rows.map (quartetScore rank)).sum - (rows.map QuartetVote.weight).sum) =
    3*(rows.map (positiveScore rank)).sum - 8*(rows.map QuartetVote.weight).sum := by
  induction rows with
  | nil => simp
  | cons q rows ih =>
    simp only [List.map_cons, List.sum_cons]
    linarith [local_score rank inj q]

theorem certificate_iff (rows : List (QuartetVote V)) (rank : V → ℕ)
    (inj : Function.Injective rank) (k : ℤ) :
    3 * (rows.map (quartetScore rank)).sum ≥ (rows.map QuartetVote.weight).sum + 3*k ↔
    3 * (rows.map (positiveScore rank)).sum ≥ 8*(rows.map QuartetVote.weight).sum + 6*k := by
  have h := projection_score rows rank inj
  omega

end CaterpillarProjection
