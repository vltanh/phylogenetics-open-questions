module

public import FastFlank.Observable
import all FastFlank.LengthLaws
import all FastFlank.Variation
import all FastFlank.Observable

/-! Finite leaf-emitting machines and exact three-phase path factorization. -/

public noncomputable section
namespace FastFlank

open scoped BigOperators Classical

/-- A single-zone machine with nonnegative weights for finite leaf-emitting paths. -/
structure SingleZoneHMM (A : Type) (k : ℕ) where
  states : ℕ
  first : Fin states
  step : Fin states → Fin states → Column A k → ℝ
  finish : Fin states → ℝ
  step_nonnegative : ∀ x y c, 0 ≤ step x y c
  finish_nonnegative : ∀ x, 0 ≤ finish x

def SingleZoneHMM.pathWeight {A : Type} {k : ℕ} (h : SingleZoneHMM A k) :
    Fin h.states → List (Fin h.states × Column A k) → ℝ
  | x, [] => h.finish x
  | x, (y,c) :: tail => h.step x y c * h.pathWeight y tail

def SingleZoneHMM.pathWords {A : Type} {k : ℕ} (h : SingleZoneHMM A k)
    (path : List (Fin h.states × Column A k)) : LeafWords A k :=
  fun i => path.filterMap fun (_,c) => c i

private abbrev PhaseState {A : Type} {k : ℕ} (H : Fin 3 → SingleZoneHMM A k) :=
  Σ z : Fin 3, Fin (H z).states

private def silence (A : Type) (k : ℕ) : Column A k := fun _ => none

private def phaseFirst {A : Type} {k : ℕ} (H : Fin 3 → SingleZoneHMM A k) (j : Fin 3) : PhaseState H :=
  ⟨j,(H j).first⟩

private def phaseStep {A : Type} {k : ℕ} (H : Fin 3 → SingleZoneHMM A k)
    (x y : PhaseState H) (c : Column A k) : ℝ :=
  if phase : x.1 = y.1 then
    (H x.1).step x.2 (phase.symm ▸ y.2) c
  else if (y.1:ℕ) = (x.1:ℕ)+1 ∧ y.2 = (H y.1).first ∧ c = silence A k then
    (H x.1).finish x.2
  else 0

private def phaseFinish {A : Type} {k : ℕ} (H : Fin 3 → SingleZoneHMM A k) (x : PhaseState H) : ℝ :=
  if x.1 = 2 then (H x.1).finish x.2 else 0

private def phaseIndex {A : Type} {k : ℕ} (H : Fin 3 → SingleZoneHMM A k) :=
  Fintype.equivFin (PhaseState H)

def stitchZones {A : Type} {k : ℕ} (H : Fin 3 → SingleZoneHMM A k) : ZonedHMM A k where
  states := Fintype.card (PhaseState H)
  first := phaseIndex H (phaseFirst H 0)
  phase x := ((phaseIndex H).symm x).1
  step x y c := phaseStep H ((phaseIndex H).symm x) ((phaseIndex H).symm y) c
  finish x := phaseFinish H ((phaseIndex H).symm x)

theorem stitchZones_ordered {A : Type} {k : ℕ} (H : Fin 3 → SingleZoneHMM A k) :
    (stitchZones H).Ordered := by
  constructor
  · simp [stitchZones,phaseFirst]
  constructor
  · intro x
    let x' := (phaseIndex H).symm x
    change 0 ≤ phaseFinish H x' ∧ (0 < phaseFinish H x' → x'.1 = 2)
    unfold phaseFinish
    split
    · next e => exact ⟨(H _).finish_nonnegative _, fun _ => e⟩
    · simp
  · intro x y c
    let x' := (phaseIndex H).symm x
    let y' := (phaseIndex H).symm y
    change 0 ≤ phaseStep H x' y' c ∧ (0 < phaseStep H x' y' c →
      x'.1 ≤ y'.1 ∧ (y'.1:ℕ) ≤ (x'.1:ℕ)+1 ∧ (x'.1 ≠ y'.1 → ∀ i, c i = none))
    unfold phaseStep
    split
    · next e =>
      exact ⟨(H x'.1).step_nonnegative _ _ _,fun _ =>
        ⟨e.le,by rw [← e]; omega,fun ne => (ne e).elim⟩⟩
    · split
      · next e =>
        refine ⟨(H x'.1).finish_nonnegative _,fun _ => ⟨?_,e.1.le,fun _ i => ?_⟩⟩
        · change (x'.1:ℕ) ≤ (y'.1:ℕ)
          omega
        · exact congrFun e.2.2 i
      · simp

private def embedPhase {A : Type} {k : ℕ} (H : Fin 3 → SingleZoneHMM A k)
    (z : Fin 3) (x : Fin (H z).states) : Fin (stitchZones H).states := phaseIndex H ⟨z,x⟩

private def embedPath {A : Type} {k : ℕ} (H : Fin 3 → SingleZoneHMM A k) (z : Fin 3)
    (p : List (Fin (H z).states × Column A k)) : List (Fin (stitchZones H).states × Column A k) :=
  p.map (fun (x,c) => (embedPhase H z x,c))

private theorem embedPhase_label {A : Type} {k : ℕ} (H : Fin 3 → SingleZoneHMM A k) (z : Fin 3)
    (x : Fin (H z).states) : (stitchZones H).phase (embedPhase H z x) = z := by
  simp [stitchZones,embedPhase]

private theorem embedPhase_step {A : Type} {k : ℕ} (H : Fin 3 → SingleZoneHMM A k) (z : Fin 3)
    (x y : Fin (H z).states) (c : Column A k) :
    (stitchZones H).step (embedPhase H z x) (embedPhase H z y) c = (H z).step x y c := by
  change phaseStep H ((phaseIndex H).symm ((phaseIndex H) ⟨z,x⟩))
    ((phaseIndex H).symm ((phaseIndex H) ⟨z,y⟩)) c = _
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  simp [phaseStep]

private theorem embedPhase_finish {A : Type} {k : ℕ} (H : Fin 3 → SingleZoneHMM A k)
    (x : Fin (H 2).states) : (stitchZones H).finish (embedPhase H 2 x) = (H 2).finish x := by
  change phaseFinish H ((phaseIndex H).symm ((phaseIndex H) ⟨2,x⟩)) = _
  rw [Equiv.symm_apply_apply]
  simp [phaseFinish]

private theorem embedPhase_connector {A : Type} {k : ℕ} (H : Fin 3 → SingleZoneHMM A k)
    (z w : Fin 3) (next : (w:ℕ) = (z:ℕ)+1) (x : Fin (H z).states) :
    (stitchZones H).step (embedPhase H z x) (embedPhase H w (H w).first) (silence A k) = (H z).finish x := by
  have ne : z ≠ w := by
    intro eq
    rw [← eq] at next
    omega
  change phaseStep H ((phaseIndex H).symm ((phaseIndex H) ⟨z,x⟩))
    ((phaseIndex H).symm ((phaseIndex H) ⟨w,(H w).first⟩)) (silence A k) = _
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  simp [phaseStep,ne,next]

private theorem last_phase_path_weight {A : Type} {k : ℕ} (H : Fin 3 → SingleZoneHMM A k)
    (x : Fin (H 2).states) (p : List (Fin (H 2).states × Column A k)) :
    (stitchZones H).pathWeight (embedPhase H 2 x) (embedPath H 2 p) = (H 2).pathWeight x p := by
  induction p generalizing x with
  | nil => exact embedPhase_finish H x
  | cons item tail ih =>
    rcases item with ⟨y,c⟩
    change (stitchZones H).step (embedPhase H 2 x) (embedPhase H 2 y) c *
      (stitchZones H).pathWeight (embedPhase H 2 y) (embedPath H 2 tail) = _
    rw [embedPhase_step,ih]
    rfl

private theorem terminating_phase_path_weight {A : Type} {k : ℕ} (H : Fin 3 → SingleZoneHMM A k)
    (z w : Fin 3) (next : (w:ℕ) = (z:ℕ)+1) (x : Fin (H z).states)
    (p : List (Fin (H z).states × Column A k)) (tail : List (Fin (stitchZones H).states × Column A k)) :
    (stitchZones H).pathWeight (embedPhase H z x)
      (embedPath H z p ++ [(embedPhase H w (H w).first,silence A k)] ++ tail) =
        (H z).pathWeight x p * (stitchZones H).pathWeight (embedPhase H w (H w).first) tail := by
  induction p generalizing x with
  | nil =>
    change (stitchZones H).step (embedPhase H z x) (embedPhase H w (H w).first) (silence A k) *
      (stitchZones H).pathWeight (embedPhase H w (H w).first) tail = _
    rw [embedPhase_connector H z w next x]
    rfl
  | cons item p ih =>
    rcases item with ⟨y,c⟩
    change (stitchZones H).step (embedPhase H z x) (embedPhase H z y) c *
      (stitchZones H).pathWeight (embedPhase H z y)
        (embedPath H z p ++ [(embedPhase H w (H w).first,silence A k)] ++ tail) = _
    rw [embedPhase_step,ih,SingleZoneHMM.pathWeight,mul_assoc]

private def stitchPath {A : Type} {k : ℕ} (H : Fin 3 → SingleZoneHMM A k)
    (p₀ : List (Fin (H 0).states × Column A k)) (p₁ : List (Fin (H 1).states × Column A k))
    (p₂ : List (Fin (H 2).states × Column A k)) : List (Fin (stitchZones H).states × Column A k) :=
  (embedPath H 0 p₀ ++ [(embedPhase H 1 (H 1).first,silence A k)]) ++
    ((embedPath H 1 p₁ ++ [(embedPhase H 2 (H 2).first,silence A k)]) ++ embedPath H 2 p₂)

private theorem stitchPath_weight {A : Type} {k : ℕ} (H : Fin 3 → SingleZoneHMM A k)
    (p₀ : List (Fin (H 0).states × Column A k)) (p₁ : List (Fin (H 1).states × Column A k))
    (p₂ : List (Fin (H 2).states × Column A k)) :
    (stitchZones H).pathWeight (stitchZones H).first (stitchPath H p₀ p₁ p₂) =
      (H 0).pathWeight (H 0).first p₀ * ((H 1).pathWeight (H 1).first p₁ * (H 2).pathWeight (H 2).first p₂) := by
  change (stitchZones H).pathWeight (embedPhase H 0 (H 0).first) (stitchPath H p₀ p₁ p₂) = _
  unfold stitchPath
  rw [terminating_phase_path_weight H 0 1 (by decide),terminating_phase_path_weight H 1 2 (by decide),
    last_phase_path_weight]

private theorem embedPath_words {A : Type} {k : ℕ} (H : Fin 3 → SingleZoneHMM A k) (z j : Fin 3)
    (p : List (Fin (H z).states × Column A k)) (i : Fin k) :
    (stitchZones H).pathWords (embedPath H z p) j i =
      if z = j then (H z).pathWords p i else [] := by
  by_cases e : z = j
  · simp [ZonedHMM.pathWords,embedPath,List.filterMap_map,embedPhase_label,e,
      SingleZoneHMM.pathWords]
  · simp [ZonedHMM.pathWords,embedPath,List.filterMap_map,embedPhase_label,e]

private theorem stitchPath_words {A : Type} {k : ℕ} (H : Fin 3 → SingleZoneHMM A k)
    (p₀ : List (Fin (H 0).states × Column A k)) (p₁ : List (Fin (H 1).states × Column A k))
    (p₂ : List (Fin (H 2).states × Column A k)) :
    (stitchZones H).pathWords (stitchPath H p₀ p₁ p₂) 0 = (H 0).pathWords p₀ ∧
    (stitchZones H).pathWords (stitchPath H p₀ p₁ p₂) 1 = (H 1).pathWords p₁ ∧
    (stitchZones H).pathWords (stitchPath H p₀ p₁ p₂) 2 = (H 2).pathWords p₂ := by
  have joined (p q : List (Fin (stitchZones H).states × Column A k)) (j : Fin 3) (i : Fin k) :
      (stitchZones H).pathWords (p++q) j i =
        (stitchZones H).pathWords p j i ++ (stitchZones H).pathWords q j i := by
    simp [ZonedHMM.pathWords,List.filterMap_append]
  have absent (y : Fin (stitchZones H).states) (j : Fin 3) (i : Fin k) :
      (stitchZones H).pathWords [(y,silence A k)] j i = [] := by
    by_cases e : (stitchZones H).phase y = j <;> simp [ZonedHMM.pathWords,silence,e]
  refine ⟨?_,?_,?_⟩ <;> funext i <;> unfold stitchPath <;>
    norm_num only [joined,absent,embedPath_words] <;> simp

private theorem stitchWeight_nonnegative {A : Type} {k : ℕ} (H : Fin 3 → SingleZoneHMM A k)
    (x : Fin (stitchZones H).states) (p : List (Fin (stitchZones H).states × Column A k)) :
    0 ≤ (stitchZones H).pathWeight x p := by
  have ordered := stitchZones_ordered H
  induction p generalizing x with
  | nil => exact (ordered.2.1 x).1
  | cons a p ih =>
    exact mul_nonneg (ordered.2.2 x a.1 a.2).1 (ih a.1)

private theorem positive_phase_step {A : Type} {k : ℕ} (H : Fin 3 → SingleZoneHMM A k)
    (z : Fin 3) (x : Fin (H z).states) (y : Fin (stitchZones H).states) (c : Column A k)
    (positive : 0 < (stitchZones H).step (embedPhase H z x) y c) :
    (∃ y' : Fin (H z).states, y = embedPhase H z y') ∨
      (∃ w : Fin 3, (w:ℕ) = (z:ℕ)+1 ∧ y = embedPhase H w (H w).first ∧ c = silence A k) := by
  let E := phaseIndex H
  rcases h : E.symm y with ⟨w,localState⟩
  have repr : y = E ⟨w,localState⟩ := by
    exact (E.apply_symm_apply y).symm.trans (congrArg E h)
  rw [repr] at positive ⊢
  change 0 < phaseStep H (E.symm (E ⟨z,x⟩)) (E.symm (E ⟨w,localState⟩)) c at positive
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply] at positive
  by_cases same : z = w
  · subst w
    exact Or.inl ⟨localState,rfl⟩
  · right
    have connector : (w:ℕ)=(z:ℕ)+1 ∧ localState=(H w).first ∧ c=silence A k := by
      by_contra no
      simp [phaseStep,same,no] at positive
    rcases connector with ⟨advance,rfl,empty⟩
    exact ⟨w,advance,rfl,empty⟩

private theorem positive_stitch_rest {A : Type} {k : ℕ} (H : Fin 3 → SingleZoneHMM A k)
    (z : Fin 3) (x : Fin (H z).states) (a : Fin (stitchZones H).states × Column A k)
    (p : List (Fin (stitchZones H).states × Column A k))
    (positive : 0 < (stitchZones H).pathWeight (embedPhase H z x) (a::p)) :
    0 < (stitchZones H).step (embedPhase H z x) a.1 a.2 ∧
      0 < (stitchZones H).pathWeight a.1 p := by
  have nonnegative := (stitchZones_ordered H).2.2 (embedPhase H z x) a.1 a.2 |>.1
  change 0 < (stitchZones H).step (embedPhase H z x) a.1 a.2 * (stitchZones H).pathWeight a.1 p at positive
  exact ⟨pos_of_mul_pos_left positive (stitchWeight_nonnegative _ _ _),
    pos_of_mul_pos_right positive nonnegative⟩

private theorem positive_last_path {A : Type} {k : ℕ} (H : Fin 3 → SingleZoneHMM A k)
    (x : Fin (H 2).states) (path : List (Fin (stitchZones H).states × Column A k))
    (positive : 0 < (stitchZones H).pathWeight (embedPhase H 2 x) path) :
    ∃ p : List (Fin (H 2).states × Column A k), path = embedPath H 2 p := by
  induction path generalizing x with
  | nil => exact ⟨[],rfl⟩
  | cons a path ih =>
    rcases a with ⟨y,c⟩
    obtain ⟨step,rest⟩ := positive_stitch_rest H 2 x (y,c) path positive
    obtain same | advance := positive_phase_step H 2 x y c step
    · obtain ⟨u,rfl⟩ := same
      obtain ⟨suffix,rfl⟩ := ih u rest
      exact ⟨(u,c)::suffix,rfl⟩
    · obtain ⟨w,h,_,_⟩ := advance
      have bad : (w:ℕ) < 3 := w.isLt
      change (w:ℕ) = 3 at h
      omega

private theorem positive_connector_path {A : Type} {k : ℕ} (H : Fin 3 → SingleZoneHMM A k)
    (z w : Fin 3) (advance : (w:ℕ) = (z:ℕ)+1) (x : Fin (H z).states)
    (path : List (Fin (stitchZones H).states × Column A k))
    (positive : 0 < (stitchZones H).pathWeight (embedPhase H z x) path) :
    ∃ p : List (Fin (H z).states × Column A k), ∃ suffix,
      path = embedPath H z p ++ [(embedPhase H w (H w).first,silence A k)] ++ suffix ∧
        0 < (stitchZones H).pathWeight (embedPhase H w (H w).first) suffix := by
  induction path generalizing x with
  | nil =>
    have finished := (stitchZones_ordered H).2.1 (embedPhase H z x) |>.2 positive
    rw [embedPhase_label] at finished
    have bad := w.isLt
    rw [finished] at advance
    omega
  | cons a path ih =>
    rcases a with ⟨y,c⟩
    obtain ⟨step,rest⟩ := positive_stitch_rest H z x (y,c) path positive
    obtain same | jump := positive_phase_step H z x y c step
    · obtain ⟨u,rfl⟩ := same
      obtain ⟨p,suffix,h,positiveSuffix⟩ := ih u rest
      exact ⟨(u,c)::p,suffix,congrArg ((embedPhase H z u,c) :: ·) h,positiveSuffix⟩
    · obtain ⟨w',advance',rfl,rfl⟩ := jump
      have same : w' = w := Fin.ext (advance'.trans advance.symm)
      subst w'
      exact ⟨[],path,rfl,rest⟩

private theorem stitchPath_covers_positive {A : Type} {k : ℕ} (H : Fin 3 → SingleZoneHMM A k)
    (path : List (Fin (stitchZones H).states × Column A k))
    (positive : 0 < (stitchZones H).pathWeight (stitchZones H).first path) :
    ∃ p₀ p₁ p₂, path = stitchPath H p₀ p₁ p₂ := by
  obtain ⟨p₀,suffix₀,h₀,positive₀⟩ := positive_connector_path H 0 1 (by decide) (H 0).first path positive
  obtain ⟨p₁,suffix₁,h₁,positive₁⟩ := positive_connector_path H 1 2 (by decide) (H 1).first suffix₀ positive₀
  obtain ⟨p₂,h₂⟩ := positive_last_path H (H 2).first suffix₁ positive₁
  exact ⟨p₀,p₁,p₂,by rw [h₀,h₁,h₂]; rfl⟩

private def phaseFilter {A : Type} {k : ℕ} (H : Fin 3 → SingleZoneHMM A k) (j : Fin 3)
    (p : List (Fin (stitchZones H).states × Column A k)) :=
  p.filter (fun a => (stitchZones H).phase a.1 = j)

private theorem phaseFilter_append {A : Type} {k : ℕ} (H : Fin 3 → SingleZoneHMM A k) (j : Fin 3)
    (p q : List (Fin (stitchZones H).states × Column A k)) :
    phaseFilter H j (p++q) = phaseFilter H j p ++ phaseFilter H j q := by
  simp [phaseFilter,List.filter_append]

private theorem phaseFilter_embedded {A : Type} {k : ℕ} (H : Fin 3 → SingleZoneHMM A k) (j z : Fin 3)
    (p : List (Fin (H z).states × Column A k)) :
    phaseFilter H j (embedPath H z p) = if z = j then embedPath H z p else [] := by
  by_cases e : z = j <;> simp [phaseFilter,embedPath,List.filter_map,Function.comp_def,embedPhase_label,e]

private theorem phaseFilter_connector {A : Type} {k : ℕ} (H : Fin 3 → SingleZoneHMM A k) (j z : Fin 3) :
    phaseFilter H j [(embedPhase H z (H z).first,silence A k)] =
      if z = j then [(embedPhase H z (H z).first,silence A k)] else [] := by
  by_cases e : z = j <;> simp [phaseFilter,embedPhase_label,e]

private theorem embedPath_injective {A : Type} {k : ℕ} (H : Fin 3 → SingleZoneHMM A k) (z : Fin 3) :
    Function.Injective (embedPath H z) := by
  apply List.map_injective_iff.mpr
  intro u v eq
  rcases u with ⟨ux,uc⟩
  rcases v with ⟨vx,vc⟩
  have cols : uc = vc := congrArg Prod.snd eq
  have states := (phaseIndex H).injective (congrArg Prod.fst eq)
  have localEq : ux = vx := by simpa only [Sigma.mk.injEq,heq_eq_eq,true_and] using states
  exact Prod.ext localEq cols

private theorem stitchPath_injective {A : Type} {k : ℕ} (H : Fin 3 → SingleZoneHMM A k) :
    Function.Injective (fun p : List (Fin (H 0).states × Column A k) ×
      (List (Fin (H 1).states × Column A k) × List (Fin (H 2).states × Column A k)) =>
      stitchPath H p.1 p.2.1 p.2.2) := by
  intro p q equal
  have pieces (x : List (Fin (H 0).states × Column A k) ×
      (List (Fin (H 1).states × Column A k) × List (Fin (H 2).states × Column A k))) :
      phaseFilter H 0 (stitchPath H x.1 x.2.1 x.2.2) = embedPath H 0 x.1 ∧
      (phaseFilter H 1 (stitchPath H x.1 x.2.1 x.2.2)).drop 1 = embedPath H 1 x.2.1 ∧
      (phaseFilter H 2 (stitchPath H x.1 x.2.1 x.2.2)).drop 1 = embedPath H 2 x.2.2 := by
    unfold stitchPath
    simp only [phaseFilter_append,phaseFilter_embedded,phaseFilter_connector]
    norm_num
  apply Prod.ext
  · apply embedPath_injective H 0
    simpa only [(pieces p).1,(pieces q).1] using congrArg (phaseFilter H 0) equal
  · apply Prod.ext
    · apply embedPath_injective H 1
      simpa only [(pieces p).2.1,(pieces q).2.1] using congrArg (fun x => (phaseFilter H 1 x).drop 1) equal
    · apply embedPath_injective H 2
      simpa only [(pieces p).2.2,(pieces q).2.2] using congrArg (fun x => (phaseFilter H 2 x).drop 1) equal

private abbrev MachinePath {A : Type} {k : ℕ} (h : SingleZoneHMM A k) :=
  List (Fin h.states × Column A k)

private abbrev ThreePaths {A : Type} {k : ℕ} (H : Fin 3 → SingleZoneHMM A k) :=
  MachinePath (H 0) × (MachinePath (H 1) × MachinePath (H 2))

def SingleZoneHMM.emittedLaw {A : Type} [DecidableEq A] {k : ℕ} (h : SingleZoneHMM A k) :
    Law (LeafWords A k) := pushforward h.pathWords (h.pathWeight h.first)

/-- The single-zone path distribution is normalized and realizes the given word law. -/
def SingleZoneHMM.Realizes {A : Type} [DecidableEq A] {k : ℕ} (h : SingleZoneHMM A k)
    (p : Law (LeafWords A k)) : Prop := HasSum (h.pathWeight h.first) 1 ∧ h.emittedLaw = p

private theorem singlePath_nonnegative {A : Type} {k : ℕ} (h : SingleZoneHMM A k)
    (x : Fin h.states) (p : MachinePath h) : 0 ≤ h.pathWeight x p := by
  induction p generalizing x with
  | nil => exact h.finish_nonnegative x
  | cons a p ih => exact mul_nonneg (h.step_nonnegative _ _ _) (ih a.1)

private theorem stitch_expectation {A : Type} [DecidableEq A] {k : ℕ}
    (H : Fin 3 → SingleZoneHMM A k) (p : Fin 3 → Law (LeafWords A k))
    (realized : ∀ j, (H j).Realizes (p j)) (test : SegmentedWords A k → ℝ)
    (hTest : ∀ z, test z ∈ Set.Icc (0:ℝ) 1) :
    (∑' x, (stitchZones H).pathWeight (stitchZones H).first x * test ((stitchZones H).pathWords x)) =
      ∑' z, (∏ j, p j (z j))*test z := by
  let E := zonesEquiv (LeafWords A k)
  let join (x : ThreePaths H) := stitchPath H x.1 x.2.1 x.2.2
  let outTail (x : MachinePath (H 1) × MachinePath (H 2)) := ((H 1).pathWords x.1,(H 2).pathWords x.2)
  let out (x : ThreePaths H) := ((H 0).pathWords x.1,outTail x.2)
  let a (j : Fin 3) := (H j).pathWeight (H j).first
  have aProb (j : Fin 3) : IsProbability (a j) := ⟨singlePath_nonnegative _ _,(realized j).1⟩
  let law := productLaw (a 0) (productLaw (a 1) (a 2))
  let weighted (x : List (Fin (stitchZones H).states × Column A k)) :=
    (stitchZones H).pathWeight (stitchZones H).first x * test ((stitchZones H).pathWords x)
  have support : Function.support weighted ⊆ Set.range join := by
    intro x nonzero
    have weightNonzero : (stitchZones H).pathWeight (stitchZones H).first x ≠ 0 := by
      intro zero
      apply nonzero
      simp [weighted,zero]
    obtain ⟨x₀,x₁,x₂,form⟩ := stitchPath_covers_positive H x
      (lt_of_le_of_ne (stitchWeight_nonnegative _ _ _) weightNonzero.symm)
    exact ⟨(x₀,x₁,x₂),form.symm⟩
  have localPaths : (∑' x, weighted x) = ∑' x : ThreePaths H, weighted (join x) :=
    ((stitchPath_injective H).tsum_eq support).symm
  have weighted_form (x : ThreePaths H) : weighted (join x) = law x * test (E.symm (out x)) := by
    have phase := stitchPath_words H x.1 x.2.1 x.2.2
    have words : (stitchZones H).pathWords (join x) = E.symm (out x) := by
      funext j
      fin_cases j
      · exact phase.1
      · exact phase.2.1
      · exact phase.2.2
    unfold weighted join
    rw [stitchPath_weight]
    exact congrArg (fun value => law x*test value) words
  simp_rw [weighted_form] at localPaths
  have lawProb := product_isProbability _ _ (aProb 0) (product_isProbability _ _ (aProb 1) (aProb 2))
  have copied := pushforward_expectation out law (fun w => test (E.symm w)) lawProb.2.summable lawProb.1
    (fun _ => hTest _)
  have spell : pushforward out law = productLaw (p 0) (productLaw (p 1) (p 2)) := by
    change pushforward (fun x : ThreePaths H => ((H 0).pathWords x.1,outTail x.2)) law = _
    rw [show law = productLaw (a 0) (productLaw (a 1) (a 2)) from rfl,
      pushforward_product_local (H 0).pathWords outTail _ _ (aProb 0)
        (product_isProbability _ _ (aProb 1) (aProb 2))]
    change productLaw (H 0).emittedLaw
      (pushforward (fun x : MachinePath (H 1) × MachinePath (H 2) => ((H 1).pathWords x.1,(H 2).pathWords x.2))
        (productLaw (a 1) (a 2))) = _
    rw [pushforward_product_local (H 1).pathWords (H 2).pathWords _ _ (aProb 1) (aProb 2)]
    change productLaw (H 0).emittedLaw (productLaw (H 1).emittedLaw (H 2).emittedLaw) = _
    rw [(realized 0).2,(realized 1).2,(realized 2).2]
  have final : (∑' z, (∏ j, p j (z j))*test z) =
      ∑' w, productLaw (p 0) (productLaw (p 1) (p 2)) w * test (E.symm w) := by
    have reindexed := E.tsum_eq (fun w => productLaw (p 0) (productLaw (p 1) (p 2)) w*test (E.symm w))
    have equal (z : SegmentedWords A k) : productLaw (p 0) (productLaw (p 1) (p 2)) (E z) =
        ∏ j, p j (z j) := by
      change p 0 (z 0)*(p 1 (z 1)*p 2 (z 2)) = _
      simp [Fin.prod_univ_three,mul_assoc]
    simpa only [equal,Equiv.symm_apply_apply] using reindexed
  have copied' := copied.tsum_eq
  rw [spell] at copied'
  exact localPaths.trans (copied'.symm.trans final.symm)

theorem stitch_matches_segmented {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (t : Tree k) (m : Zones A) (H : Fin 3 → SingleZoneHMM A k)
    (realized : ∀ j, (H j).Realizes (zoneMass t (m.params j) (m.clock j)))
    (event : SegmentedWords A k → Prop) :
    (∑' x, if event ((stitchZones H).pathWords x) then (stitchZones H).pathWeight (stitchZones H).first x else 0) =
      ∑' z, if event z then segmentedMass t m z else 0 := by
  have expected := stitch_expectation H (fun j => zoneMass t (m.params j) (m.clock j))
    realized (eventScore event) (eventScore_unit event)
  have form (a : ℝ) (z : SegmentedWords A k) : a*eventScore event z = if event z then a else 0 := by
    by_cases e : event z <;> simp [eventScore,e]
  simp_rw [form] at expected
  exact expected

end FastFlank
