import EightReduction

namespace CherryPickingCovers.EightReduction
open Finset

/-- Finite specification of the two external enumeration tasks. It deliberately
enumerates all five edge sets; the two executable search programs implement
the much smaller symmetry-reduced searches described in the paper. -/
def tuples (D : Taxa) : Finset (Fin 5 → Edges) :=
  Fintype.piFinset fun _=> (D.powersetCard 2).powerset

theorem mem_tuples {D} {G:Fin 5 → Edges} (f:∀ i,ForestOn D (G i)) : G∈tuples D := by
  apply Fintype.mem_piFinset.mpr;intro i
  apply mem_powerset.mpr;intro e em
  exact mem_powersetCard.mpr ((f i).1 e em)

instance (D E) : Decidable (ForestOn D E) := decidable_of_iff
  ((∀ e∈E,e⊆D ∧ e.card=2) ∧ ∀ A∈Finset.powerset D,Finset.Nonempty A → (induced E A).card+1≤A.card)
  (by simp only [ForestOn,mem_powerset])

instance (D E) : Decidable (TreeOn D E) := by unfold TreeOn;infer_instance
instance (G D) : Decidable (bounded G D) := by unfold bounded;infer_instance
instance (G D) : Decidable (spanned G D) := by unfold spanned;infer_instance

def sevenTable : Bool := decide (∀ D∈(range 8).powerset,D.card=7 → ∀ G∈tuples D,
  (∀ i,ForestOn D (G i)) → (∃ i,(G i).card≤2) → ¬spanned G D)

def lowTableOn (D : Taxa) : Bool := decide (∀ G∈tuples D, (∀ i,TreeOn D (G i)) →
  bounded G D → ¬(∀ A∈demands D,A.card≤3 → ∃ i,(induced (G i) A).card+1=A.card))

def lowTable := lowTableOn (range 8)

theorem seven_table_iff : sevenTable=true ↔ SevenObstruction := by
  rw [sevenTable,decide_eq_true_eq];simp only [mem_powerset]
  exact ⟨fun h D sub sz G f=>h D sub sz G (mem_tuples f) f,
    fun h D sub sz G _=>h D sub sz G⟩

theorem low_table_on_iff (D : Taxa) : lowTableOn D=true ↔
    ∀ G : Fin 5→Edges, (∀ i,TreeOn D (G i)) → bounded G D →
    ¬(∀ A∈demands D,A.card≤3 → ∃ i,(induced (G i) A).card+1=A.card) := by
  rw [lowTableOn,decide_eq_true_eq];constructor
  · intro h G trees;exact h G (mem_tuples (D:=D) (G:=G) (fun i=>(trees i).1)) trees
  · intro h G _;exact h G

theorem low_table_iff : lowTable=true ↔ LowDegreeObstruction :=
  low_table_on_iff (range 8)

theorem exact_of_tables (seven:sevenTable=true) (low:lowTable=true) :
    minimumCover ∅ (range 8) (demands (range 8))=6 :=
  star_eight_exact (seven_table_iff.mp seven) (low_table_iff.mp low)

theorem eight_taxon_minimum_lower (seven:sevenTable=true) (low:lowTable=true)
    (H : Hierarchy) (lam:Laminar H) : 6≤minimumCover H (range 8) (demands (range 8)) := by
  rw [←exact_of_tables seven low]
  exact minimum_coarser (empty_subset _) lam (by simp [Laminar]) _ (by decide) _

end CherryPickingCovers.EightReduction
