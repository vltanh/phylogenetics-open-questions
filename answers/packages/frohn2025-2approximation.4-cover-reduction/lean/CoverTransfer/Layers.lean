module
public import CoverTransfer.Recovery
@[expose] public noncomputable section
namespace CoverTransfer
open Finset
open scoped Classical

theorem minimumTrace {V E : Type} [Fintype V] [Fintype E] (H : E → Finset V)
    (D : Finset V) (hit : hits H D) (least : ∀ d, hits H d → D.card ≤ d.card) :
    IsLeast {s | ∃ T, legal H T ∧ coverCost T = s} (2*D.card) := by
  refine ⟨coverTrace H D hit, ?_⟩
  rintro _ ⟨T,h,rfl⟩
  obtain ⟨a,b⟩ := patch H T h
  exact le_trans (Nat.mul_le_mul_left _ (least _ a)) b

theorem transfer {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (H : E → Finset V) (T : Trace V E) (s t : ℕ) (α : ℝ)
    (h : legal H T) (cost : coverCost T ≤ s) (ratio : (s:ℝ) ≤ α * (2*t)) :
    hits H (patched H T) ∧ ((patched H T).card : ℝ) ≤ α*t := by
  obtain ⟨a,b⟩ := patch H T h
  have c : 2*((patched H T).card:ℝ) ≤ s := by exact_mod_cast b.trans cost
  exact ⟨a,by linarith⟩

theorem extract {V E : Type} [Fintype V] [Fintype E] (H : E → Finset V)
    (T : Trace V E) (h : legal H T) (freeLayer : layer T = 0) :
    proper H (fun v => firstState (T.word v)) := by
  intro e i
  obtain ⟨m,p⟩ := h e i
  refine ⟨_,m,?_⟩
  unfold layer at freeLayer
  obtain ⟨a,b⟩ := Nat.add_eq_zero_iff.mp freeLayer
  have zero : flips (firstState (T.word (T.pick e i))) (T.word (T.pick e i)) = 0 :=
    Nat.eq_zero_of_le_zero (le_trans
      (single_le_sum (f := fun v => flips (firstState (T.word v)) (T.word v))
        (fun _ _ => Nat.zero_le _) (mem_univ _)) a.le)
  exact (along _ _ _ zero p).trans (by
    by_contra ne
    have c := (costAt T id e i).trans b.le
    exact Nat.not_succ_le_zero 0 ((paid _ _ _ ne).trans c))

theorem feasible {V E : Type} [Fintype V] [Fintype E] (H : E → Finset V)
    (f : V → Bool) (h : proper H f) :
    ∃ T, legal H T ∧ layer T = 0 := by
  unfold proper at h
  choose g hg w using h
  refine ⟨constantTrace f g,legalConstant H f g hg,?_⟩
  unfold layer
  rw [free f g id w]
  simp [constantTrace,flips,move,firstState]

theorem repeatGap {V E : Type} [Fintype V] [Fintype E] (H : E → Finset V)
    (k : ℕ) (T : Fin k → Trace V E) (s : ℕ) (h : ∀ i, legal H (T i))
    (cover : 1 + (∑ i, layer (T i)) ≤ s) (bad : ¬∃ f, proper H f) :
    1 + k ≤ s := by
  have one (i : Fin k) : 1 ≤ layer (T i) := by
    by_contra! a
    exact bad ⟨_,extract H (T i) (h i) (by omega)⟩
  have low : (∑ _i : Fin k, (1:ℕ)) ≤ ∑ i, layer (T i) :=
    sum_le_sum (fun i _ => one i)
  simp at low
  omega

theorem layerTest {V E : Type} [Fintype V] [Fintype E] (H : E → Finset V)
    (k : ℕ) (pos : 0 < k) :
    (∃ T : Fin k → Trace V E, (∀ i, legal H (T i)) ∧
      1 + (∑ i, layer (T i)) < 1 + k) ↔ ∃ f, proper H f := by
  constructor
  · rintro ⟨T,h,s⟩
    by_contra b
    exact s.not_ge (repeatGap H k T _ h le_rfl b)
  rintro ⟨f,h⟩
  obtain ⟨T,a,b⟩ := feasible H f h
  exact ⟨fun _ => T,fun _ => a,by simp [b,pos]⟩

end CoverTransfer
