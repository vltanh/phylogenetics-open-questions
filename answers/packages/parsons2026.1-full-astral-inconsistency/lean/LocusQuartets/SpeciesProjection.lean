module

public import LocusQuartets.SpeciesDisplay
public import LocusQuartets.SpeciesJoin
public import LocusQuartets.SpeciesMinimum

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets.Species

open Kingman.Bounded

/-- Incoming lineage counts after running the populations of subtrees
with at most one marked species. Only the maximal such subtrees enter
the schedule. -/
structure Counts (α : Type*) where
  read : Finset α → ℕ
  lower : ∀ U, U.Nonempty → 1 ≤ read U
  upper : ∀ U, read U ≤ U.card

variable {α : Type*}

/-- Keep all incoming lineages separate. -/
def Counts.separate (α : Type*) : Counts α :=
  ⟨Finset.card, fun _ h => Finset.card_pos.mpr h, fun _ => le_rfl⟩

/-- Coalesce each incoming subtree completely. -/
def Counts.single (α : Type*) : Counts α :=
  ⟨fun U => min 1 U.card, fun _ h => le_min le_rfl (Finset.card_pos.mpr h), fun _ => min_le_right _ _⟩

namespace Cut

/-- Orient the restricted history at its first pair. -/
def finish (q : Cut α) (h : q.arity = 3 ∨ q.arity = 4) : Finset α × Schedule := by
  cases q with
  | triple A l g k p => exact (A,third l g k p)
  | quartet A s => exact (A,s)
  | _ => simp [arity] at h

theorem finish_spec (q : Cut α) (h : q.arity = 3 ∨ q.arity = 4) :
    q.chosen = some (q.finish h).1 ∧ (q.finish h).2.internal = q.distance ∧
      (q.finish h).2.capacity.val = q.budget := by
  cases q <;> simp [arity] at h
  · simp [finish,third,chosen,Schedule.internal,Kingman.Bounded.distance,distance,length,
      Schedule.capacity,Limb.bound,Crown.incoming,arrivals,budget]
  · exact ⟨rfl,rfl,rfl⟩

end Cut

namespace Tree

variable [DecidableEq α]

/-- Traverse the marked subtree, retaining each neutral arrival at its
species join and each intervening interval in coalescent units. -/
def project (ν : Counts α) (M : Finset α) : Tree α → Cut α
  | leaf a => if a ∈ M then .single 0 else .empty 1
  | fork l e r f => Cut.join ((fork l e r f).marks M) (ν.read (fork l e r f).tips)
      ((l.project ν M).step ⟨0,e.units⟩) ((r.project ν M).step ⟨0,f.units⟩)

variable {t : Tree α} {M : Finset α} (ν : Counts α)

theorem project_arity (hv : t.Valid) (hm : t.count M ≤ 4) :
    (t.project ν M).arity = t.count M := by
  induction t with
  | leaf a =>
    by_cases h : a ∈ M
    · simp [project,h,Cut.arity,count,marks,tips]
    · simp [project,h,Cut.arity,count,marks,tips,Finset.singleton_inter_of_notMem h]
  | fork l e r f ih jh =>
    obtain ⟨hl,hr,hd⟩ := hv
    rw [count_fork hd] at hm ⊢
    have ha := ih hl (by omega)
    have hb := jh hr (by omega)
    rw [project, Cut.join_arity _ (by simpa [Cut.step_arity,ha,hb] using hm),
      Cut.step_arity, Cut.step_arity, ha, hb]

theorem project_budget (hv : t.Valid) (M : Finset α) :
    (t.project ν M).budget ≤ t.tips.card := by
  induction t with
  | leaf a =>
    rw [project]
    split <;> simp [tips,Cut.budget]
  | fork l e r f ih jh =>
    obtain ⟨hl,hr,hd⟩ := hv
    rw [card_fork hd,project]
    apply Cut.join_budget _ _ _ (ν.lower _ (fork l e r f).tips_nonempty)
    · rw [← card_fork (e := e) (f := f) hd]
      exact ν.upper _
    · exact (Cut.step_budget _ _).trans ((Nat.add_zero _).le.trans (ih hl))
    · exact (Cut.step_budget _ _).trans ((Nat.add_zero _).le.trans (jh hr))

theorem project_distance (hv : t.Valid) (hm : t.count M ≤ 4) :
    (t.project ν M).distance = t.span M := by
  unfold span
  induction t with
  | leaf a =>
    rw [project]
    split <;> rfl
  | fork l e r f ih jh =>
    obtain ⟨hl,hr,hd⟩ := hv
    rw [count_fork hd] at hm
    have ha := project_arity (M := M) ν hl (by omega)
    have hb := project_arity (M := M) ν hr (by omega)
    rw [project, Cut.join_distance _ (by simpa [Cut.step_arity,ha,hb] using hm),
      Cut.step_distance,Cut.step_distance,ha,hb,ih hl (by omega),jh hr (by omega)]
    rfl

private theorem chosen_branch {A : Finset α} (hv : t.Valid) (hm : t.count M ≤ 4)
    (h : (t.project ν M).chosen = some A) :
    (t.count M = 2 ∧ A = t.marks M) ∨ t.PairOn M A := by
  induction t with
  | leaf a =>
    rw [project] at h
    split at h <;> contradiction
  | fork l e r f ih jh =>
    obtain ⟨hl,hr,hd⟩ := hv
    rw [count_fork hd] at hm ⊢
    have ha := project_arity (M := M) ν hl (by omega)
    have hb := project_arity (M := M) ν hr (by omega)
    rw [project] at h
    have hh := Cut.join_chosen _ _ h
    simp only [Cut.step_arity,Cut.step_chosen,ha,hb] at hh
    rcases hh with q | q | q
    · exact .inl q
    · right
      rcases ih hl (by omega) q with ⟨hc,rfl⟩ | ⟨hc,b,hm,hb⟩
      · exact ⟨hc,(l.tips,e),by simp [branches],rfl⟩
      · exact ⟨hc,b,by simp [branches,hm],hb⟩
    · right
      rcases jh hr (by omega) q with ⟨hc,rfl⟩ | ⟨hc,b,hm,hb⟩
      · exact ⟨hc,(r.tips,f),by simp [branches],rfl⟩
      · exact ⟨hc,b,by simp [branches,hm],hb⟩

def restrict (hv : t.Valid) (hm : t.count M = 3 ∨ t.count M = 4) : Finset α × Schedule :=
  (t.project ν M).finish (by rw [project_arity ν hv (by omega)]; exact hm)

theorem restrict_spec (hv : t.Valid) (hm : t.count M = 3 ∨ t.count M = 4) :
    t.PairOn M (restrict ν hv hm).1 ∧ (restrict ν hv hm).2.internal = t.span M ∧
      (restrict ν hv hm).2.capacity.val ≤ t.tips.card := by
  have h : (t.project ν M).arity = 3 ∨ (t.project ν M).arity = 4 := by
    rw [project_arity ν hv (by omega)]
    exact hm
  obtain ⟨hc,hd,hb⟩ := (t.project ν M).finish_spec h
  refine ⟨?_,hd.trans (project_distance ν hv (by omega)),hb.le.trans (project_budget ν hv _)⟩
  exact (chosen_branch ν hv (by omega) hc).resolve_left (fun q => by omega)

end Tree

variable [DecidableEq α]

def Full.schedule (B : Full α) (ν : Counts α) (f : Frame α) : Schedule :=
  (Tree.restrict (M := focus f) ν B.valid (.inr (by rw [B.count,focus_card]))).2

theorem Full.spec (B : Full α) (ν : Counts α) (f : Frame α) :
    (B.schedule ν f).internal = B.tree.span (focus f) ∧
      (B.schedule ν f).capacity.val ≤ B.tree.tips.card :=
  (Tree.restrict_spec (M := focus f) ν B.valid (.inr (by rw [B.count,focus_card]))).2

theorem Full.true_pair (B : Full α) (ν : Counts α) {f : Frame α} (h : f.Shows B.topology) :
    Side f (Tree.restrict (M := focus f) ν B.valid (.inr (by rw [B.count,focus_card]))).1 :=
  true_side h (Tree.restrict_spec ν B.valid _).1

theorem Full.minimum (B : Full α) (ν : Counts α) (f : Frame α) :
    (B.tree.internal Population.units).min'
      (Tree.internal_nonempty (M := focus f) B.valid (by rw [B.count,focus_card]) _) ≤
        (B.schedule ν f).internal := by
  rw [(B.spec ν f).1]
  exact Tree.minimum_le_length B.valid (by rw [B.count,focus_card]) Population.units

end LocusQuartets.Species
