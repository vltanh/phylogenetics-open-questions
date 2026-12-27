module
public import SiteConsistency.Geometry
@[expose] public noncomputable section
namespace SiteConsistency.DP

theorem feasible_iff (B : Finset Span) (a b : Nat) (H : Finset Span) :
    H∈feasible B a b ↔ H⊆available B a b ∧ laminar H := by
  classical
  simp only [feasible,Finset.mem_filter,Finset.mem_powerset]

theorem feasible_subset {B : Finset Span} {a b : Nat} {H : Finset Span}
    (member : H∈feasible B a b) : H⊆B := by
  intro e he
  exact (Finset.mem_filter.mp (((feasible_iff B a b H).mp member).1 he)).1

theorem feasible_bounds {B : Finset Span} {a b : Nat} {H : Finset Span}
    (member : H∈feasible B a b) {e : Span} (he : e∈H) : a≤e.1 ∧ e.2≤b :=
  (Finset.mem_filter.mp (((feasible_iff B a b H).mp member).1 he)).2

theorem feasible_laminar {B : Finset Span} {a b : Nat} {H : Finset Span}
    (member : H∈feasible B a b) : laminar H := ((feasible_iff B a b H).mp member).2

theorem feasible_empty (B : Finset Span) (a b : Nat) : ∅∈feasible B a b := by
  rw [feasible_iff]
  exact ⟨Finset.empty_subset _,by simp [laminar]⟩

theorem feasible_of_subset {B : Finset Span} {a b c d : Nat} {H J : Finset Span}
    (member : J∈feasible B a b) (sub : H⊆J)
    (bounds : ∀ e∈H,c≤e.1 ∧ e.2≤d) : H∈feasible B c d := by
  rw [feasible_iff]
  refine ⟨?_,?_⟩
  · intro e he
    exact Finset.mem_filter.mpr ⟨feasible_subset member (sub he),bounds e he⟩
  · intro e he f hf
    exact feasible_laminar member e (sub he) f (sub hf)

theorem score_le_opt {B : Finset Span} {w : Span → Nat} {a b : Nat} {H : Finset Span}
    (member : H∈feasible B a b) : score w H≤optimum B w a b := Finset.le_sup member

theorem optimum_attained (B : Finset Span) (w : Span → Nat) (a b : Nat) :
    ∃ H∈feasible B a b,score w H=optimum B w a b := by
  obtain ⟨H,member,equal⟩ := Finset.exists_mem_eq_sup (feasible B a b) ⟨∅,feasible_empty B a b⟩ (score w)
  exact ⟨H,member,equal.symm⟩

theorem best_iff (B : Finset Span) (w : Span → Nat) (a b : Nat) (H : Finset Span) :
    H∈bestSets B w a b ↔ H∈feasible B a b ∧ score w H=optimum B w a b := by
  classical
  simp only [bestSets,Finset.mem_filter]

theorem best_attained (B : Finset Span) (w : Span → Nat) (a b : Nat) : (bestSets B w a b).Nonempty := by
  obtain ⟨H,member,equal⟩ := optimum_attained B w a b
  exact ⟨H,(best_iff B w a b H).mpr ⟨member,equal⟩⟩

def restore (B : Finset Span) (a b : Nat) (H : Finset Span) :=
  if (a,b)∈B then insert (a,b) H else H

theorem restore_feasible {B : Finset Span} {a b : Nat} {H : Finset Span}
    (member : H∈feasible B a b) : restore B a b H∈feasible B a b := by
  classical
  by_cases edge : (a,b)∈B
  · rw [restore,ite_eq_left edge,feasible_iff]
    refine ⟨Finset.insert_subset (Finset.mem_filter.mpr ⟨edge,le_rfl,le_rfl⟩)
      ((feasible_iff B a b H).mp member).1,?_⟩
    intro e he f hf
    rcases Finset.mem_insert.mp he with rfl | he <;> rcases Finset.mem_insert.mp hf with rfl | hf
    · exact Or.inr (Or.inr (Or.inl ⟨le_rfl,le_rfl⟩))
    · exact Or.inr (Or.inr (Or.inl (feasible_bounds member hf)))
    · exact Or.inr (Or.inr (Or.inr (feasible_bounds member he)))
    · exact feasible_laminar member e he f hf
  · simpa only [restore,ite_eq_right edge] using member

theorem restore_score (B : Finset Span) (w : Span → Nat) (a b : Nat) (H : Finset Span)
    (absent : (a,b)∉H) : score w (restore B a b H)=whole B w a b+score w H := by
  classical
  by_cases edge : (a,b)∈B
  · simp only [restore,whole,ite_eq_left edge,score,Finset.sum_insert absent]
  · simp only [restore,whole,ite_eq_right edge,Nat.zero_add]

theorem erase_restore (B : Finset Span) (a b : Nat) (H : Finset Span) (absent : (a,b)∉H) :
    (restore B a b H).erase (a,b)=H := by
  classical
  by_cases edge : (a,b)∈B <;> simp [restore,edge,absent]

theorem restore_injective (B : Finset Span) (a b : Nat) {H J : Finset Span}
    (hH : (a,b)∉H) (hJ : (a,b)∉J) (same : restore B a b H=restore B a b J) : H=J := by
  have equal := congrArg (fun h : Finset Span => h.erase (a,b)) same
  simpa only [erase_restore B a b H hH,erase_restore B a b J hJ] using equal

theorem restore_erase_best (B : Finset Span) (w : Span → Nat) (pos : ∀ e∈B,0<w e)
    (a b : Nat) (H : Finset Span) (member : H∈bestSets B w a b) :
    restore B a b (H.erase (a,b))=H := by
  classical
  by_cases edge : (a,b)∈B
  · simp only [restore,ite_eq_left edge]
    exact Finset.insert_erase (forced_whole B w pos a b edge H member)
  · have absent : (a,b)∉H := fun he => edge (feasible_subset ((best_iff B w a b H).mp member).1 he)
    simp only [restore,ite_eq_right edge,Finset.erase_eq_of_notMem absent]

end SiteConsistency.DP
