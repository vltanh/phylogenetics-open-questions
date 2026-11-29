module

public import BlobQueries.Main

@[expose] public section

namespace BlobQueriesChallenge

open BlobQueries

theorem tournament_certificate {α : Type} (query : α → α → α → Answer)
    (xs : List α) (target : α) (hquery : Responsive query target)
    (hnd : xs.Nodup) (htarget : target ∈ xs) :
    target ∈ (reduce query xs.length xs).survivors ∧
    (reduce query xs.length xs).survivors.length ≤ 2 ∧
    (reduce query xs.length xs).calls ≤ xs.length := by
  exact BlobQueries.tournament_certificate query xs target hquery hnd htarget

theorem responsive_of_cut {α : Type} (query : α → α → α → Answer) (target : α)
    (hcyclic : ∀ a b c, query b c a = rotate (query a b c))
    (hcut : ∀ b c, target ≠ b → target ≠ c → b ≠ c → query target b c = .first) :
    Responsive query target := by
  exact BlobQueries.responsive_of_cut query target hcyclic hcut

theorem compressed_test_iff {α : Type} (Q : α → Prop) (A : α → Prop)
    (rep : α → α) (anchor : α)
    (hside : ∀ z, A z → A (rep z))
    (hautomatic : ∀ z, A z → z ≠ anchor → rep z = anchor → Q z)
    (hsubstitute : ∀ z, A z → rep z ≠ anchor → (Q z ↔ Q (rep z))) :
    (∀ z, A z → z ≠ anchor → Q z) ↔
      (∀ z, A z → rep z ≠ anchor → Q (rep z)) := by
  exact BlobQueries.compressed_test_iff Q A rep anchor hside hautomatic hsubstitute

theorem compressed_size_contraction (old next : Nat)
    (hlarge : 4 ≤ old) (hhalf : 2 * next ≤ old + 2) :
    4 * next ≤ 3 * old := by
  exact BlobQueries.compressed_size_contraction old next hlarge hhalf

theorem compressed_localStep_sound {σ β ρ : Type} (I : Interface σ β ρ)
    (Valid : σ → Prop) (Correct : ρ → Prop) (size : σ → Nat)
    (hresponsive : ∀ s, Valid s → ∀ b ∈ I.branches s,
      exceptional (I.classify s b) = true → Responsive (I.query s) b)
    (haway : ∀ s, Valid s → ∀ b ∈ I.branches s, I.classify s b = .away →
      Valid (I.child s b) ∧ 4 * size (I.child s b) ≤ 3 * size s)
    (hstrong : ∀ s, Valid s → ∀ b ∈ I.branches s, I.classify s b = .strong →
      Correct (I.strongAnswer s b))
    (hpivot : ∀ s, Valid s →
      (∀ b ∈ I.branches s, exceptional (I.classify s b) = false) →
      Correct (I.pivotAnswer s)) :
    LinearStepSound (localStep I) Valid Correct size := by
  exact BlobQueries.compressed_localStep_sound I Valid Correct size hresponsive haway hstrong hpivot

theorem linear_search {σ β ρ : Type} (I : Interface σ β ρ)
    (Valid : σ → Prop) (Correct : ρ → Prop) (size : σ → Nat)
    (hsound : LinearStepSound (localStep I) Valid Correct size)
    (hpositive : ∀ s, Valid s → 0 < size s)
    (hdegree : ∀ s, Valid s → (I.branches s).length ≤ size s)
    (s : σ) (hs : Valid s) :
    (∃ answer, (run (localStep I) (size s + 1) s).answer = some answer ∧
      Correct answer) ∧
    runCost (localStep I)
      (fun t => (reduce (I.query t) (I.branches t).length (I.branches t)).calls +
        (reduce (I.query t) (I.branches t).length (I.branches t)).survivors.length * size t)
      (size s + 1) s ≤ 12 * size s := by
  exact BlobQueries.linear_search I Valid Correct size hsound hpositive hdegree s hs

theorem ledger_conservation {before after : Nat} {removed : List Nat}
    (h : Ledger before after removed) :
    after + removed.sum ≤ before + removed.length := by
  exact BlobQueries.ledger_conservation h

theorem quadratic_reconstruction_budget (n after : Nat) (stages : List Stage)
    (hstage : ∀ s ∈ stages, StageBound n s)
    (hledger : Ledger 0 after (removedEdges stages))
    (hcount : stages.length ≤ n) : totalCalls stages ≤ 14 * n * n := by
  exact BlobQueries.quadratic_reconstruction_budget n after stages hstage hledger hcount

end BlobQueriesChallenge
