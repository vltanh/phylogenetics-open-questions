module
public import BNNICertificates.Recovery
@[expose] public noncomputable section
namespace BNNICertificates
open scoped Classical
open Finset

def rank (n : ℕ) (D : Matrix) (F : Topology) :=
  ((«universe» n).powerset.powerset.filter fun V => score n V D < score n F D).card

theorem descent_rank {n : ℕ} {D : Matrix} {F G : Topology} (h : step n D F G) :
    rank n D G < rank n D F := by
  apply card_lt_card
  have inside : G ∈ («universe» n).powerset.powerset :=
    mem_powerset.mpr fun s hs => mem_powerset.mpr (h.1.2.1.2.2.1 s hs).1
  refine ⟨?_,fun back => ?_⟩
  · intro V hv
    exact mem_filter.mpr ⟨(mem_filter.mp hv).1, (mem_filter.mp hv).2.trans h.2⟩
  exact (lt_irrefl _) (mem_filter.mp (back (mem_filter.mpr ⟨inside,h.2⟩))).2

theorem no_infinite (n : ℕ) (D : Matrix) (run : ℕ → Topology) :
    ¬ ∀ i, step n D (run i) (run (i+1)) := by
  intro h
  have bound (i) : rank n D (run i) + i ≤ rank n D (run 0) := by
    induction i with
    | zero => exact le_rfl
    | succ i ih => have := descent_rank (h i); omega
  have := bound (rank n D (run 0) + 1)
  omega

theorem reaches_terminal (n : ℕ) (D : Matrix) (W : Topology) :
    ∃ V, Relation.ReflTransGen (step n D) W V ∧ terminal n D V := by
  by_cases done : terminal n D W
  · exact ⟨W,.refl,done⟩
  unfold terminal at done
  push Not at done
  obtain ⟨U,hu⟩ := done
  obtain ⟨V,a,b⟩ := reaches_terminal n D U
  exact ⟨V,a.head hu,b⟩
termination_by rank n D W
decreasing_by exact descent_rank hu

theorem reaches_truth (d : ℕ) (test : Table d)
    (n : ℕ) (T W : Topology) (D : Matrix) (ℓ : Side → ℝ)
    (p : ℕ → ℝ) (μ δ : ℝ) (hT : binary n T) (hW : binary n W)
    (hw : widthAtMost d n T W) (hm : 0 < μ) (hl : ∀ s ∈ T, μ ≤ ℓ s)
    (herr : close n D (trueDistance T ℓ p) δ) (hδ : δ < μ / 6) :
    Relation.ReflTransGen (step n D) W T ∧ terminal n D T := by
  obtain ⟨V,path,stop⟩ := reaches_terminal n D W
  have eq := recovery_from_table d test n T W V D ℓ p μ δ hT hW hw hm hl herr hδ path stop
  exact eq ▸ (show Relation.ReflTransGen (step n D) W V ∧ terminal n D V from ⟨path,stop⟩)

end BNNICertificates
