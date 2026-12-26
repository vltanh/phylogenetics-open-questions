module
public import RMNetwork.Keys
import Mathlib.Tactic
@[expose] public noncomputable section
namespace RMLogDet
open Finset Filter MeasureTheory ProbabilityTheory
open scoped Classical

theorem tripleRead (d : Fin 3 → ℝ) (s : Shape) (key : realizesShape d s) :
    readTriple 0 d = some s := by
  cases s with
  | cherry i =>
    obtain ⟨a,b⟩ := key
    fin_cases i
    · have h := b 1 2 (by decide) (by decide)
      simp [readTriple,h,sub_eq_zero]
      exact a _ (by decide)
    · have h := b 0 2 (by decide) (by decide)
      simp [readTriple,h,sub_eq_zero]
      exact a _ (by decide)
    · have h := b 0 1 (by decide) (by decide)
      simp [readTriple,h,sub_eq_zero]
      exact a _ (by decide)
  | fourCycle i =>
    obtain ⟨inj,least⟩ := key
    have a : d 0 ≠ d 1 := inj.ne (by decide)
    have b : d 0 ≠ d 2 := inj.ne (by decide)
    have c : d 1 ≠ d 2 := inj.ne (by decide)
    fin_cases i
    · have u : d 0 < d 1 := least 1 (by decide)
      have v : d 0 < d 2 := least 2 (by decide)
      simp [readTriple,sub_eq_zero,a,b,c,u,v]
    · have u : d 1 < d 0 := least 0 (by decide)
      have v : d 1 < d 2 := least 2 (by decide)
      simp [readTriple,sub_eq_zero,a,b,c,u,v,u.not_gt]
    · have u : d 2 < d 0 := least 0 (by decide)
      have v : d 2 < d 1 := least 1 (by decide)
      simp [readTriple,sub_eq_zero,a,b,c,u.not_gt,v.not_gt]

theorem lookupCorrect {n : ℕ} {Y : Type*}
    (rows : List ((Triple n → Shape) × Y)) (key : Triple n → Shape) (truth : Y)
    (hit : (key,truth) ∈ rows)
    (unique : ∀ v, (key,v) ∈ rows → v = truth) :
    lookupKey rows (fun t => some (key t)) = some truth := by
  let f (row : (Triple n → Shape) × Y) := decide (∀ t, some (key t) = some (row.1 t))
  change ((rows.find? f).map Prod.snd) = some truth
  cases e : rows.find? f with
  | none => exact ((List.find?_eq_none.mp e) _ hit (by simp [f])).elim
  | some row =>
    obtain ⟨v,t⟩ := row
    have ok := List.find?_some e
    have same : key = v := by simpa [f,funext_iff] using ok
    subst v
    simp [unique t (List.mem_of_find?_eq_some e)]

theorem finiteGap {n k : ℕ} (target : Pair n → Table k) :
    ∃ Δ, separated target Δ := by
  let g (a : Triple n × Fin 3 × Fin 3) :=
    |(target (triplePair a.1 a.2.1)).det - (target (triplePair a.1 a.2.2)).det|
  let S := insert (1:ℝ) ((univ.image g).filter (0 < ·))
  have h : S.Nonempty := ⟨1,mem_insert_self ..⟩
  refine ⟨S.min' h,?_,?_⟩
  · rcases mem_insert.mp (S.min'_mem h) with eq|m
    · rw [eq]; exact one_pos
    · exact (mem_filter.mp m).2
  · intro t i j d ne
    apply S.min'_le
    exact mem_insert_of_mem (mem_filter.mpr ⟨mem_image.mpr ⟨(t,i,j),mem_univ _,rfl⟩,
      abs_pos.mpr (sub_ne_zero.mpr ne)⟩)

end RMLogDet
