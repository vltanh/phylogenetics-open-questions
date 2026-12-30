module

public import BlobQueries.Columns
public import BlobQueries.LowerBound

@[expose] public section

noncomputable section

namespace BlobQueries.Network.Hard

open Finset

variable {n : ℕ}


def clean (a b : Fin n) (q : QuartetRequest (Fin n)) : Answer :=
  if [q.a,q.b,q.c,q.d].Nodup then (model a b).oracle q else .unresolved

theorem clean_honest (a b : Fin n) : (model a b).Honest (clean a b) := by
  have hv {q : QuartetRequest (Fin n)} (h : q.Valid) :
      clean a b q = (model a b).oracle q := ite_eq_left h
  exact ⟨fun h => by rw [hv h]; exact (model a b).oracle_honest.first h,
    fun h => by rw [hv h]; exact (model a b).oracle_honest.second h,
    fun h => by rw [hv h]; exact (model a b).oracle_honest.third h⟩

theorem reply (a b : Fin n) (q : QuartetRequest (Fin n)) (h : clean a b q ≠ .unresolved) :
    a ∈ [q.a,q.b,q.c,q.d] ∧ b ∈ [q.a,q.b,q.c,q.d] ∧ a ≠ b := by
  obtain ⟨i,j,k,l⟩ := q
  have hv : [i,j,k,l].Nodup := by
    by_contra hn
    exact h (ite_eq_right hn)
  have ht : (QuartetRequest.mk i j k l).Valid := hv
  cases he : clean a b ⟨i,j,k,l⟩ with
  | first => exact resolved_pair (((clean_honest a b).first ht).mp he) hv
  | second =>
    have h' : [i,k,j,l].Nodup := by simp at hv ⊢; grind
    have hh := resolved_pair (((clean_honest a b).second ht).mp he) h'
    simpa only [List.mem_cons, or_left_comm, or_assoc, or_comm]
      using hh
  | third =>
    have h' : [i,l,j,k].Nodup := by simp at hv ⊢; grind
    have hh := resolved_pair (((clean_honest a b).third ht).mp he) h'
    simpa only [List.mem_cons, or_left_comm, or_assoc, or_comm] using hh
  | unresolved => exact (h he).elim

theorem star (a : Fin n) : clean a a = fun _ => .unresolved := by
  funext q
  by_contra h
  exact (reply a a q h).2.2 rfl

/-- `thm:lower` A binary network family forces at least one request per twelve ordered pairs. -/
theorem lower_network (hn : 4 ≤ n)
    (p : OracleProgram (QuartetRequest (Fin n)) (Finset (Finset (Fin n))))
    (hc : ∀ (N : Model (Fin n) (Vertex n)) (O : QuartetRequest (Fin n) → Answer),
      N.Honest O → (evalOracle O p).value = N.sides univ) :
    (∃ N : Model (Fin n) (Vertex n), N.Honest (fun _ => .unresolved)) ∧
    n * n - n ≤ 12 * (evalOracle (fun _ => .unresolved) p).queries.length := by
  classical
  let z : Fin n := ⟨0, by omega⟩
  have hz := clean_honest z z
  rw [star] at hz
  refine ⟨⟨_, hz⟩, ?_⟩
  have lower := Consensus.pair_cover_bound (univ : Finset (Fin n)) p
    (fun _ => .unresolved) (by
      intro a _ b _ hab
      refine ⟨clean a b, ?_, fun q hq => ⟨(reply a b q hq).1, (reply a b q hq).2.1⟩⟩
      rw [hc _ _ (clean_honest a b), hc _ _ hz]
      intro heq
      have hpair : {a,b} ∈ (model a b).sides univ :=
        mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), pair_split a b hn⟩
      exact star_missing z hab hn (heq ▸ hpair))
  simpa using lower

end BlobQueries.Network.Hard
