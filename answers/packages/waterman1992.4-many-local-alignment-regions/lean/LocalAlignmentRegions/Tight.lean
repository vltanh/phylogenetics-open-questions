module
public import LocalAlignmentRegions.Ties
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LocalAlignmentRegions
open Finset
open scoped Classical

variable {V E : Type} {src dst : E → V} {w : E → ℝ} {active : E → Prop}

theorem telescope {a b : V} {p : List E} (walk : Walk src dst a b p)
    (h : V → ℝ) (le : ∀ e, h (src e) + w e ≤ h (dst e)) :
    h a + weight w p ≤ h b ∧
    (h a + weight w p = h b ↔ ∀ e ∈ p, h (src e) + w e = h (dst e)) := by
  induction walk with
  | nil v => simp [weight]
  | @cons e v es _ ih =>
    have bound := le e
    have step : weight w (e :: es) = w e + weight w es := by simp [weight]
    rw [step, List.forall_mem_cons, ← ih.2]
    constructor
    · linarith [ih.1]
    · constructor
      · intro eq
        constructor <;> linarith [ih.1]
      · rintro ⟨a,b⟩
        linarith

theorem certified {a b : V} {paths : Finset (List E)}
    (walk : ∀ p ∈ paths, Walk src dst a b p)
    (somePath : ∃ p ∈ paths, Uses active p)
    (h : V → ℝ) (cert : Certificate src dst w active h) :
    Exact paths w active := by
  have le (e : E) : h (src e) + w e ≤ h (dst e) := by
    specialize cert e
    split at cert <;> linarith
  have tight (e : E) : h (src e) + w e = h (dst e) ↔ active e := by
    specialize cert e
    split at cert
    next t => exact iff_of_true cert.symm t
    next f => exact iff_of_false cert.ne f
  have all (p) (hp : p ∈ paths) : h a + weight w p ≤ h b ∧
      (h a + weight w p = h b ↔ Uses active p) := by
    simpa only [tight,Uses] using telescope (walk p hp) h le
  obtain ⟨r,hr,good⟩ := somePath
  intro p hp
  rw [← (all _ hp).2]
  constructor
  · intro best
    linarith [(all _ hr).2.mpr good, best _ hr, (all _ hp).1]
  · intro e q hq
    linarith [(all _ hq).1]

theorem potentials (src dst : E → V) (a b : V)
    (tails : V → Finset (List E)) (nonempty : ∀ v, (tails v).Nonempty)
    (base : tails b = {[]}) (extend : ∀ e p, p ∈ tails (dst e) → e :: p ∈ tails (src e))
    (w : E → ℝ) (opt : ℝ) (upper : ∀ p ∈ tails a, weight w p ≤ opt) :
    ∃ h : V → ℝ, h b ≤ h a + opt ∧ ∀ e, h (src e) + w e ≤ h (dst e) := by
  choose p mem best using fun v => exists_max_image (tails v) (weight w) (nonempty v)
  have last := mem b
  rw [base, mem_singleton] at last
  refine ⟨fun v => -weight w (p v),?_,?_⟩
  · simp only [last, show weight w [] = 0 by simp [weight]]
    linarith [upper _ (mem a)]
  · intro e
    have h := best (src e) _ (extend e _ (mem (dst e)))
    rw [show weight w (e :: p (dst e)) = w e + weight w (p (dst e)) by simp [weight]] at h
    linarith

theorem penalize {paths : Finset (List E)} {r : List E} (hr : r ∈ paths)
    (use : Uses active r) (ex : Exact paths w active) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ paths,
       weight (fun e => if active e then w e else w e + δ) p ≤ weight w r := by
  let bump (t : ℝ) (e : E) := if active e then w e else w e + t
  have cont (p : List E) : Continuous (fun t => weight (bump t) p) := by
    induction p with
    | nil => simp [weight]; exact continuous_const
    | cons e p ih =>
      have c : Continuous (fun t => bump t e) := by
        unfold bump
        by_cases h : active e <;> simp [h] <;> fun_prop
      simpa [weight] using c.add ih |>.congr (g := fun t => bump t e + weight (bump t) p) (fun _ => rfl)
  have h : ∀ᶠ t in nhds (0:ℝ), ∀ p ∈ paths, weight (bump t) p ≤ weight w r := by
    apply (Filter.eventually_all_finset _).mpr
    intro p hp
    have hi := (ex _ hr).mpr use p hp
    by_cases good : Uses active p
    · apply Filter.Eventually.of_forall
      intro t
      have eq : p.map (bump t) = p.map w :=
        List.map_congr_left fun e he => ite_eq_left (good _ he)
      simpa only [weight,eq] using hi
    · have strict : weight (bump 0) p < weight w r := by
        have e : bump 0 = w := by ext i; simp [bump]
        rw [e]
        exact lt_of_le_of_ne hi (fun tie =>
          good ((ex _ hp).mp (fun q hq => tie.symm ▸ (ex _ hr).mpr use q hq)))
      exact ((cont p).continuousAt.eventually (gt_mem_nhds strict)).mono fun _ lt => lt.le
  have q := h.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  have pos : ∀ᶠ t in nhdsWithin 0 (Set.Ioi (0:ℝ)), 0 < t := self_mem_nhdsWithin
  exact (pos.and q).exists

end LocalAlignmentRegions
