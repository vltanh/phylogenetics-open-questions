module
public import Decision
public import QuartetBellman

@[expose] public noncomputable section
namespace CompleteQuartets
open Finset
variable {X : Type*} [DecidableEq X] [Fintype X]

theorem row_count (B:Complete X) : B.rows.card=(Fintype.card X).choose 4 := by
  classical
  have eq : B.rows.image support=(univ : Finset X).powersetCard 4 := by
    ext S
    simp only [mem_powersetCard,subset_univ,true_and,mem_image]
    constructor
    · rintro ⟨q,_,rfl⟩; exact card_sup q
    · exact B.total S
  have injective : Set.InjOn support (B.rows : Set (Vote X)) := by
    intro q hq z hz same; exact B.unique hq hz same
  have size := congrArg Finset.card eq
  simpa [card_image_of_injOn injective] using size

def optimizedDecision (B:Complete X) (k:ℕ) : Bool :=
  if 96*k≤(Fintype.card X/4)^2 then true
  else decide (B.rows.card+3*k ≤ 3*Bellman.best B (Fintype.card X) univ)

/-- The large-instance certificate and the subset-table value together decide the
existential predicate on literal proper trees over the full input label set. -/
theorem optimized_correct (B:Complete X) (k:ℕ) (hn:4≤Fintype.card X) :
    optimizedDecision B k=true ↔ feasible B k := by
  unfold optimizedDecision
  split
  · rename_i yes
    exact iff_of_true rfl (square_cutoff B hn k yes)
  · have : Nonempty X := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨t,ht,hf,et,hi⟩ := Bellman.optimal_score B
    rw [decide_eq_true_eq,←et]
    constructor
    · intro ok; exact ⟨t,ht,hf,ok⟩
    · rintro ⟨u,hu,fu,ok⟩; have best := hi u hu fu; omega

end CompleteQuartets
