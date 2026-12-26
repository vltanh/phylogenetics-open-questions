import AnchoredCycle.Main

namespace AnchoredCycleChallenge
open AnchoredCycle
variable {α : Type*}

theorem displayed_implies_between {n : Cactus α} {t : Triple α}
    (h : Displays n t) : Between (frontier n) t := by
  exact AnchoredCycle.displayed_implies_between h

theorem singleCycle_displays_iff (l : List α) (t : Triple α) :
    Displays (singleCycle l) t ↔ Between l t := by
  exact AnchoredCycle.singleCycle_displays_iff l t

theorem single_cycle_normal_form [DecidableEq α] {U : Finset α}
    (n : Cactus α) (hn : On U n) (hsize : 3 ≤ U.card) :
    On U (singleCycle (frontier n)) ∧
    ∀ t : Triple α, Displays n t → Displays (singleCycle (frontier n)) t := by
  exact AnchoredCycle.single_cycle_normal_form n hn hsize

theorem compatibility_iff_betweenness [DecidableEq α]
    (U : Finset α) (F : Finset (Triple α)) (hsize : 3 ≤ U.card) :
    (∃ n : Cactus α, On U n ∧ ∀ t ∈ F, Displays n t) ↔
    (∃ l : List α, l.Nodup ∧ l.toFinset = U ∧ ∀ t ∈ F, Between l t) := by
  exact AnchoredCycle.compatibility_iff_betweenness U F hsize

theorem weighted_threshold_equivalence [DecidableEq α]
    (U : Finset α) (F : Finset (Triple α)) (w : Triple α → ℚ)
    (hw : ∀ t ∈ F, 0 ≤ w t) (hsize : 3 ≤ U.card) (v : ℚ) :
    (∃ n : Cactus α, On U n ∧ v ≤ networkScore F w n) ↔
    (∃ l : List α, l.Nodup ∧ l.toFinset = U ∧ v ≤ orderScore F w l) := by
  exact AnchoredCycle.weighted_threshold_equivalence U F w hw hsize v

theorem sparse_support_closed [DecidableEq α] {F : Finset (CycleQ α)}
    (hs : SparseSupport F) : CL3Closed F := by
  exact AnchoredCycle.sparse_support_closed hs

theorem lift_closed_iff [DecidableEq α] (F : Finset (CycleQ α)) :
    QnetClosed (liftCycles F) ↔ CL3Closed F := by
  exact AnchoredCycle.lift_closed_iff F

theorem fano_support_injective :
    Function.Injective (fun i : Fin 7 => (fanoInput i).support) := by
  exact AnchoredCycle.fano_support_injective

theorem fano_support_intersection (i j : Fin 7) (h : i ≠ j) :
    ((fanoInput i).support ∩ (fanoInput j).support).card = 2 := by
  exact AnchoredCycle.fano_support_intersection i j h

theorem fano_size : fanoSystem.card = 7 := by
  exact AnchoredCycle.fano_size

theorem fano_all_rules_closed : QnetClosed (liftCycles fanoSystem) := by
  exact AnchoredCycle.fano_all_rules_closed

theorem fano_no_network (n : Cactus (Fin 7)) (hn : On Finset.univ n) :
    ¬ ∀ i : Fin 7, Displays n (fanoTriple i) := by
  exact AnchoredCycle.fano_no_network n hn

theorem fano_exact_maximum :
    IsGreatest {s : ℕ | ∃ l : List (Fin 7), l.Perm fanoLabels ∧
      (Finset.univ.filter (fun i : Fin 7 => Between l (fanoTriple i))).card = s} 5 := by
  exact AnchoredCycle.fano_exact_maximum

theorem fano_network_exact_maximum :
    IsGreatest {s : ℚ | ∃ n : Cactus (Fin 7), On Finset.univ n ∧
      networkScore fanoConstraints fanoWeight n = s} 5 := by
  exact AnchoredCycle.fano_network_exact_maximum

end AnchoredCycleChallenge
