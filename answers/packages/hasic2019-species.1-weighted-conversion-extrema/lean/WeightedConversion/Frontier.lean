import WeightedConversion.FrontierDefs
import WeightedConversion.GeneralBound
import WeightedConversion.GeneralCost
import WeightedConversion.FrontierCost

namespace WeightedConversion
namespace Frontier

variable {α : Type*} [DecidableEq α]

@[simp] theorem dups_append {S : Tree α} (Rs Qs : Forest S) :
    dups (Rs++Qs) = dups Rs+dups Qs := by
  induction Rs with
  | nil => simp [dups]
  | cons R Rs ih => simp [dups,ih,add_assoc]

@[simp] theorem losses_append {S : Tree α} (Rs Qs : Forest S) :
    losses (Rs++Qs) = losses Rs+losses Qs := by
  induction Rs with
  | nil => simp [losses]
  | cons R Rs ih => simp [losses,ih,add_assoc]

@[simp] theorem liveRoots_append {S : Tree α} (Rs Qs : Forest S) :
    liveRoots (Rs++Qs) = liveRoots Rs++liveRoots Qs := by
  induction Rs with
  | nil => simp [liveRoots]
  | cons R Rs ih => cases hp : R.project <;> simp [liveRoots,hp,ih]

@[simp] theorem deadRoots_append {S : Tree α} (Rs Qs : Forest S) :
    deadRoots (Rs++Qs) = deadRoots Rs+deadRoots Qs := by
  induction Rs with
  | nil => simp [deadRoots]
  | cons R Rs ih => simp [deadRoots,ih,Nat.add_assoc]

theorem root_count {S : Tree α} (Rs : Forest S) :
    (liveRoots Rs).length+deadRoots Rs = Rs.length := by
  induction Rs with
  | nil => simp [liveRoots,deadRoots]
  | cons R Rs ih => cases hp : R.project <;> simp [liveRoots,deadRoots,hp] <;> omega

theorem dead_liveRoots {S : Tree α} (Rs : Forest S) (h : Dead Rs) : liveRoots Rs = [] := by
  induction Rs with
  | nil => rfl
  | cons R Rs ih =>
    have hp := h R (by simp)
    have ht : Dead Rs := fun Q hQ => h Q (by simp [hQ])
    simp [liveRoots,hp,ih ht]

theorem dead_count {S : Tree α} (Rs : Forest S) (h : Dead Rs) : deadRoots Rs = Rs.length := by
  simpa only [dead_liveRoots Rs h,List.length_nil,zero_add] using root_count Rs

theorem matches_live {S : Tree α} {Rs : Forest S} {F : List (Tree α)} (h : Matches Rs F) :
    List.Forall₂ Cone.Iso (liveRoots Rs) F ∧ deadRoots Rs = 0 := by
  induction h with
  | nil => exact ⟨.nil,rfl⟩
  | @cons R G Rs F hR hRs ih =>
    cases hp : R.project with
    | none => simp [Cone.OptionIso,hp] at hR
    | some T =>
      have hi : Cone.Iso T G := by simpa [Cone.OptionIso,hp] using hR
      exact ⟨by simpa [liveRoots,hp] using List.Forall₂.cons hi ih.1,
        by simp [deadRoots,hp,ih.2]⟩

theorem cut_length {G : Tree α} {J : List (Tree α)} {q : ℕ} (h : Cut G J q) :
    J.length = q+1 := by
  induction h with
  | stop _ => simp
  | fork h₁ h₂ i₁ i₂ => simp only [List.length_append,i₁,i₂]; omega
  | crossed h₁ h₂ i₁ i₂ => simp only [List.length_append,i₁,i₂]; omega

theorem cuts_length {F J : List (Tree α)} {q : ℕ} (h : Cuts F J q) :
    J.length = F.length+q := by
  induction h with
  | nil => simp
  | cons h₁ h₂ i₂ =>
    have i₁ := cut_length h₁
    simp only [List.length_append,List.length_cons,i₁,i₂]
    omega

theorem cuts_append {F J F' J' : List (Tree α)} {q r : ℕ}
    (h : Cuts F J q) (h' : Cuts F' J' r) : Cuts (F++F') (J++J') (q+r) := by
  induction h with
  | nil => simpa using h'
  | cons h₁ h₂ ih =>
    simpa [List.append_assoc,Nat.add_assoc] using Cuts.cons h₁ ih

theorem cell_partition {S : Tree α} (R : History S) : cellD R = cellN R+cellH R := by
  induction R with
  | loss S => rfl
  | tip a => rfl
  | split R Q ihR ihQ => rfl
  | dup R Q ihR ihQ =>
    cases hp : R.project <;> cases hq : Q.project <;>
      simp [cellD,cellN,cellH,hp,hq,ihR,ihQ] <;> omega

theorem exits_dup_identity {S : Tree α} (R : History S) :
    R.dups = Multiset.replicate (cellD R) S+dups (exits R) := by
  induction R with
  | loss S => simp [exits,cellD,dups,History.dups]
  | tip a => simp [exits,cellD,dups,History.dups]
  | split R Q ihR ihQ => simp [exits,cellD,dups,History.dups]
  | dup R Q ihR ihQ =>
    simp [exits,cellD,dups_append,History.dups,ihR,ihQ,
      Multiset.replicate_add,Multiset.replicate_succ,← Multiset.singleton_add,
      add_assoc,add_left_comm,add_comm]

theorem exits_loss_identity {S : Tree α} (R : History S) : losses (exits R) = R.losses := by
  induction R with
  | loss S => simp [exits,losses,History.losses]
  | tip a => simp [exits,losses,History.losses]
  | split R Q ihR ihQ => simp [exits,losses,History.losses]
  | dup R Q ihR ihQ => simp [exits,losses_append,History.losses,ihR,ihQ]

theorem exits_dead {S : Tree α} (R : History S) (h : R.project = none) :
    liveRoots (exits R) = [] ∧ cellN R = 0 := by
  induction R with
  | loss S => simp [exits,liveRoots,History.project,cellN]
  | tip a => simp [History.project] at h
  | split R Q ihR ihQ => simp [exits,liveRoots,h,cellN]
  | dup R Q ihR ihQ =>
    have hh := (Cone.merge_none_iff R.project Q.project).mp h
    have hr := ihR hh.1
    have hq := ihQ hh.2
    simp [exits,liveRoots_append,hr.1,hq.1,cellN,hh.1,hh.2,hr.2,hq.2]

/-- Removing current-cell hidden branches exposes an actual cut of the
observed projection, with exactly one native duplication per cut expansion. -/
theorem exits_cut {S : Tree α} (R : History S) (G : Tree α) (h : R.project = some G) :
    Cut G (liveRoots (exits R)) (cellN R) := by
  induction R generalizing G with
  | loss S => simp [History.project] at h
  | tip a =>
    have he : G = .leaf a := by simpa [History.project] using h.symm
    subst G
    simpa [exits,liveRoots,History.project,cellN] using Cut.stop (Tree.leaf a)
  | split R Q ihR ihQ =>
    simpa [exits,liveRoots,h,cellN] using Cut.stop G
  | dup R Q ihR ihQ =>
    cases hp : R.project with
    | none =>
      cases hq : Q.project with
      | none => simp [History.project,hp,hq,merge] at h
      | some B =>
        have he : G = B := by simpa [History.project,hp,hq,merge] using h.symm
        subst G
        have hz := exits_dead R hp
        simpa [exits,liveRoots_append,hz.1,cellN,hp,hq,hz.2] using ihQ B hq
    | some A =>
      cases hq : Q.project with
      | none =>
        have he : G = A := by simpa [History.project,hp,hq,merge] using h.symm
        subst G
        have hz := exits_dead Q hq
        simpa [exits,liveRoots_append,hz.1,cellN,hp,hq,hz.2] using ihR A hp
      | some B =>
        have he : G = .fork A B := by simpa [History.project,hp,hq,merge] using h.symm
        subst G
        simpa [exits,liveRoots_append,cellN,hp,hq] using Cut.fork (ihR A hp) (ihQ B hq)

theorem forest_cuts {S : Tree α} (Rs : Forest S) :
    Cuts (liveRoots Rs) (liveRoots (flatten Rs)) ((Rs.map cellN).sum) := by
  induction Rs with
  | nil => exact Cuts.nil
  | cons R Rs ih =>
    cases hp : R.project with
    | none =>
      have hz := exits_dead R hp
      simpa [liveRoots,hp,flatten,liveRoots_append,hz.1,hz.2] using ih
    | some G =>
      simpa [liveRoots,hp,flatten,liveRoots_append] using Cuts.cons (exits_cut R G hp) ih

theorem local_lineage_balance {S : Tree α} (R : History S) :
    (if R.project.isSome then 0 else 1)+cellH R = cellL R+passingDead R := by
  induction R with
  | loss S => simp [History.project,cellH,cellL,passingDead]
  | tip a => simp [History.project,cellH,cellL,passingDead]
  | dup R Q ihR ihQ =>
    cases hp : R.project <;> cases hq : Q.project <;>
      simp [History.project,merge,cellH,cellL,passingDead,hp,hq] at * <;> omega
  | split R Q ihR ihQ =>
    cases hp : R.project <;> cases hq : Q.project <;>
      simp [History.project,merge,cellH,cellL,passingDead,hp,hq]

theorem child_anonymous_counts {A B : Tree α} (R : History (.fork A B)) :
    deadRoots (leftChildren R) = passingDead R+extraLeft R ∧
    deadRoots (rightChildren R) = passingDead R+extraRight R := by
  cases R with
  | loss S => simp [leftChildren,rightChildren,deadRoots,passingDead,extraLeft,extraRight]
  | dup R Q =>
    have ihR := child_anonymous_counts R
    have ihQ := child_anonymous_counts Q
    simp [leftChildren,rightChildren,deadRoots_append,passingDead,extraLeft,extraRight,
      ihR.1,ihR.2,ihQ.1,ihQ.2,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  | split R Q =>
    cases hp : R.project <;> cases hq : Q.project <;>
      simp [leftChildren,rightChildren,deadRoots,passingDead,extraLeft,extraRight,hp,hq]
termination_by General.historyNodes R
decreasing_by all_goals simp_wf <;> (try subst_vars) <;> simp only [General.historyNodes] <;> omega

theorem forest_lineage_balance {S : Tree α} (Rs : Forest S) :
    deadRoots Rs+(Rs.map cellH).sum = (Rs.map cellL).sum+(Rs.map passingDead).sum := by
  induction Rs with
  | nil => simp [deadRoots]
  | cons R Rs ih =>
    have hr := local_lineage_balance R
    simp only [deadRoots,List.map_cons,List.sum_cons]
    omega

theorem matches_split {S : Tree α} (Rs : Forest S) (F J : List (Tree α))
    (h : Matches Rs (F++J)) :
    ∃ Us Vs : Forest S, Rs = Us++Vs ∧ Matches Us F ∧ Matches Vs J :=
  ⟨Rs.take F.length,Rs.drop F.length,(List.take_append_drop _ _).symm,
    List.forall₂_take_append _ _ _ h,List.forall₂_drop_append _ _ _ h⟩

/-- A native frontier cut is realized by literal current-cell duplications
of the supplied terminal histories. No reconciliation oracle is assumed. -/
theorem cut_graft {S G : Tree α} {J : List (Tree α)} {q : ℕ}
    (h : Cut G J q) (Ts : Forest S) (ht : Matches Ts J) :
    ∃ R : History S, Cone.OptionIso R.project (some G) ∧
      R.dups = Multiset.replicate q S+dups Ts ∧ R.losses = losses Ts := by
  induction h generalizing Ts with
  | stop G =>
    cases ht with
    | cons hR hRs =>
      cases hRs
      exact ⟨_,hR,by simp [dups],by simp [losses]⟩
  | @fork A B F J q r hA hB ihA ihB =>
    obtain ⟨Us,Vs,rfl,hu,hv⟩ := matches_split Ts F J ht
    obtain ⟨R,hR,hD,hL⟩ := ihA Us hu
    obtain ⟨Q,hQ,hD',hL'⟩ := ihB Vs hv
    refine ⟨.dup R Q,?_,?_,?_⟩
    · simpa [History.project,merge] using Cone.merge_congr hR hQ
    · simp [History.dups,hD,hD',dups_append,Multiset.replicate_add,
        Multiset.replicate_succ,← Multiset.singleton_add,add_assoc,add_left_comm,add_comm]
    · simp [History.losses,hL,hL',losses_append]
  | @crossed A B F J q r hA hB ihA ihB =>
    obtain ⟨Vs,Us,rfl,hv,hu⟩ := matches_split Ts J F ht
    obtain ⟨R,hR,hD,hL⟩ := ihA Us hu
    obtain ⟨Q,hQ,hD',hL'⟩ := ihB Vs hv
    refine ⟨.dup R Q,?_,?_,?_⟩
    · simpa [History.project,merge] using Cone.merge_congr hR hQ
    · simp [History.dups,hD,hD',dups_append,Multiset.replicate_add,
        Multiset.replicate_succ,← Multiset.singleton_add,add_assoc,add_left_comm,add_comm]
    · simp [History.losses,hL,hL',losses_append,add_comm]

theorem cuts_graft {S : Tree α} {F J : List (Tree α)} {q : ℕ}
    (h : Cuts F J q) (Ts : Forest S) (ht : Matches Ts J) :
    ∃ Rs : Forest S, Matches Rs F ∧
      dups Rs = Multiset.replicate q S+dups Ts ∧ losses Rs = losses Ts := by
  induction h generalizing Ts with
  | nil =>
    have he : Ts = [] := List.forall₂_nil_right_iff.mp ht
    subst Ts
    exact ⟨[],.nil,by simp [dups],rfl⟩
  | @cons G F J K q r hcut hcuts ih =>
    obtain ⟨Us,Vs,rfl,hu,hv⟩ := matches_split Ts J K ht
    obtain ⟨R,hR,hD,hL⟩ := cut_graft hcut Us hu
    obtain ⟨Rs,hRs,hD',hL'⟩ := ih Vs hv
    refine ⟨R::Rs,List.Forall₂.cons hR hRs,?_,?_⟩
    · simp [dups,hD,hD',dups_append,Multiset.replicate_add,
        add_assoc,add_left_comm,add_comm]
    · simp [losses,hL,hL',losses_append]

theorem attachDead_project {S : Tree α} (R : History S) (Es : Forest S) (he : Dead Es) :
    (attachDead R Es).project = R.project := by
  induction Es with
  | nil => rfl
  | cons E Es ih =>
    have hp := he E (by simp)
    have ht : Dead Es := fun Q hQ => he Q (by simp [hQ])
    simp [attachDead,History.project,hp,ih ht,Cone.merge_none_right]

theorem attachDead_events {S : Tree α} (R : History S) (Es : Forest S) :
    (attachDead R Es).dups = R.dups+dups Es+Multiset.replicate Es.length S ∧
    (attachDead R Es).losses = R.losses+losses Es := by
  induction Es with
  | nil => simp [attachDead,dups,losses]
  | cons E Es ih =>
    simp [attachDead,History.dups,History.losses,dups,losses,ih.1,ih.2,
      Multiset.replicate_add,add_assoc,add_left_comm,add_comm]

theorem loss_forest (S : Tree α) (k : ℕ) :
    Dead (List.replicate k (History.loss S)) ∧
    dups (List.replicate k (History.loss S)) = 0 ∧
    losses (List.replicate k (History.loss S)) = Multiset.replicate k S := by
  induction k with
  | zero => simp [Dead,dups,losses]
  | succ k ih =>
    refine ⟨?_,?_,?_⟩
    · intro R hR
      have he : R = History.loss S := List.eq_of_mem_replicate hR
      subst R; rfl
    · simp [List.replicate_succ,dups,History.dups,ih.2.1]
    · simp [List.replicate_succ,losses,History.losses,ih.2.2,
        Multiset.replicate_succ,Multiset.singleton_add]

theorem anonymous_empty (S : Tree α) (k : ℕ) :
    anonymous S k [] = List.replicate k (History.loss S) := by
  cases k with
  | zero => rfl
  | succ k => cases k <;> rfl

/-- The canonical anonymous-lineage transition is realized by actual trees.
Every positive requested root count is allowed, with no external source. -/
theorem anonymous_spec (S : Tree α) (Es : Forest S) (he : Dead Es) (k : ℕ) (hk : 0 < k) :
    Dead (anonymous S k Es) ∧ (anonymous S k Es).length = k ∧
    dups (anonymous S k Es) = dups Es+Multiset.replicate (Es.length-k) S ∧
    losses (anonymous S k Es) = losses Es+Multiset.replicate (k-Es.length) S := by
  induction Es generalizing k with
  | nil =>
    rw [anonymous_empty]
    have hs := loss_forest S k
    simpa [dups,losses] using And.intro hs.1
      (And.intro (List.length_replicate (n:=k) (a:=History.loss S)) hs.2)
  | cons E Es ih =>
    have hp := he E (by simp)
    have ht : Dead Es := fun Q hQ => he Q (by simp [hQ])
    cases k with
    | zero => omega
    | succ k =>
      cases k with
      | zero =>
        have hp' := (attachDead_project E Es ht).trans hp
        have hc := attachDead_events E Es
        refine ⟨?_,by simp [anonymous],?_,?_⟩
        · intro R hR
          have hr : R = attachDead E Es := by simpa [anonymous] using hR
          simpa [hr] using hp'
        · simpa [anonymous,dups,List.length_cons,add_assoc] using hc.1
        · simpa [anonymous,losses,List.length_cons] using hc.2
      | succ k =>
        have hi := ih ht (k+1) (by omega)
        have hD : (E::Es).length-(k+2) = Es.length-(k+1) := by simp only [List.length_cons]; omega
        have hL : (k+2)-(E::Es).length = (k+1)-Es.length := by simp only [List.length_cons]; omega
        refine ⟨?_,?_,?_,?_⟩
        · intro R hR
          have hm : R = E ∨ R ∈ anonymous S (k+1) Es := by simpa [anonymous] using hR
          rcases hm with rfl | hm
          · exact hp
          · exact hi.1 R hm
        · simpa [anonymous,hi.2.1]
        · simp [anonymous,dups,hi.2.2.1,hD,add_assoc]
        · simp [anonymous,losses,hi.2.2.2,hL,add_assoc]

/-- Given a native cut and concrete live/dead passing histories, assemble
an actual parent forest with the canonical current-cell event counts.
The last hypothesis excludes spontaneous lineages at an empty state. -/
theorem canonical_assembly {S : Tree α} {F J : List (Tree α)} {q : ℕ}
    (hcut : Cuts F J q) (Ts Es : Forest S) (ht : Matches Ts J) (he : Dead Es)
    (k : ℕ) (hseed : F = [] → k = 0 → Es = []) :
    ∃ Rs : Forest S, Realizes Rs F k ∧
      dups Rs = Multiset.replicate (q+(Es.length-k)) S+dups Ts+dups Es ∧
      losses Rs = Multiset.replicate (k-Es.length) S+losses Ts+losses Es := by
  obtain ⟨Ls,hLs,hD,hL⟩ := cuts_graft hcut Ts ht
  have hlive := matches_live hLs
  by_cases hk : k = 0
  · subst k
    by_cases hE : Es = []
    · subst Es
      exact ⟨Ls,⟨hlive.1,hlive.2⟩,by simpa [dups] using hD,
        by simpa [losses] using hL⟩
    · cases hlist : Ls with
      | nil =>
        have hf : F = [] := by simpa [hlist,Matches] using hLs
        exact False.elim (hE (hseed hf rfl))
      | cons R Rs =>
        have hp := attachDead_project R Es he
        have hc := attachDead_events R Es
        refine ⟨attachDead R Es::Rs,?_,?_,?_⟩
        · have hobs : liveRoots (attachDead R Es::Rs) = liveRoots Ls := by
            simp [liveRoots,hp,hlist]
          have hdead : deadRoots (attachDead R Es::Rs) = deadRoots Ls := by
            simp [deadRoots,hp,hlist]
          exact ⟨by simpa only [hobs] using hlive.1,by simpa only [hdead] using hlive.2⟩
        · have hD' : R.dups+dups Rs = Multiset.replicate q S+dups Ts := by
            simpa [hlist,dups] using hD
          simp only [dups,hc.1,Nat.sub_zero]
          rw [Multiset.replicate_add]
          calc
            R.dups+dups Es+Multiset.replicate Es.length S+dups Rs =
                (R.dups+dups Rs)+Multiset.replicate Es.length S+dups Es := by ac_rfl
            _ = _ := by rw [hD']; ac_rfl
        · have hL' : R.losses+losses Rs = losses Ts := by simpa [hlist,losses] using hL
          simp only [losses,hc.2,Nat.zero_sub,Multiset.replicate_zero,zero_add]
          calc
            R.losses+losses Es+losses Rs = (R.losses+losses Rs)+losses Es := by ac_rfl
            _ = _ := by rw [hL']
  · have hk' : 0 < k := Nat.pos_of_ne_zero hk
    have ha := anonymous_spec S Es he k hk'
    refine ⟨Ls++anonymous S k Es,?_,?_,?_⟩
    · refine ⟨?_,?_⟩
      · simpa [liveRoots_append,dead_liveRoots _ ha.1] using hlive.1
      · simp [deadRoots_append,hlive.2,dead_count _ ha.1,ha.2.1]
    · simp [dups_append,hD,ha.2.2.1,Multiset.replicate_add,
        add_assoc,add_left_comm,add_comm]
    · simp [losses_append,hL,ha.2.2.2,add_assoc,add_left_comm,add_comm]

@[simp] theorem taskLive_append (Ps Qs : List (Option (Tree α))) :
    taskLive (Ps++Qs) = taskLive Ps++taskLive Qs := by
  induction Ps with
  | nil => rfl
  | cons p Ps ih => cases p <;> simp [taskLive,ih]

@[simp] theorem taskDead_append (Ps Qs : List (Option (Tree α))) :
    taskDead (Ps++Qs) = taskDead Ps+taskDead Qs := by
  induction Ps with
  | nil => simp [taskDead]
  | cons p Ps ih => cases p <;> simp only [List.cons_append,taskDead,ih] <;> omega

@[simp] theorem taskLive_none (r : ℕ) : taskLive (List.replicate r (none : Option (Tree α))) = [] := by
  induction r with
  | zero => rfl
  | succ r ih => simp [List.replicate_succ,taskLive,ih]

@[simp] theorem taskDead_none (r : ℕ) : taskDead (List.replicate r (none : Option (Tree α))) = r := by
  induction r with
  | zero => rfl
  | succ r ih => simp [List.replicate_succ,taskDead,ih]

theorem taskMatches_realizes {S : Tree α} {Rs : Forest S} {Ps : List (Option (Tree α))}
    (h : TaskMatches Rs Ps) : Realizes Rs (taskLive Ps) (taskDead Ps) := by
  induction h with
  | nil => exact ⟨.nil,rfl⟩
  | @cons R p Rs Ps hR hRs ih =>
    cases p with
    | none =>
      have hp : R.project = none := by cases he : R.project <;> simp_all [Cone.OptionIso]
      exact ⟨by simpa [liveRoots,taskLive,hp] using ih.1,
        by simpa [deadRoots,taskDead,hp,Nat.add_comm] using ih.2⟩
    | some G =>
      cases hp : R.project with
      | none => simp [Cone.OptionIso,hp] at hR
      | some H =>
        have hi : Cone.Iso H G := by simpa [Cone.OptionIso,hp] using hR
        exact ⟨by simpa [liveRoots,taskLive,hp] using List.Forall₂.cons hi ih.1,
          by simpa [deadRoots,taskDead,hp] using ih.2⟩

theorem extract_dead {S : Tree α} (Rs : Forest S) (h : 0 < deadRoots Rs) :
    ∃ E : History S, ∃ Qs : Forest S,
      E.project = none ∧ liveRoots Qs = liveRoots Rs ∧
      deadRoots Qs+1 = deadRoots Rs ∧ Rs.Perm (E::Qs) := by
  induction Rs with
  | nil => simp [deadRoots] at h
  | cons R Rs ih =>
    cases hp : R.project with
    | none =>
      exact ⟨R,Rs,hp,by simp [liveRoots,hp],by simp [deadRoots,hp,Nat.add_comm],.refl _⟩
    | some G =>
      have ht : 0 < deadRoots Rs := by simpa [deadRoots,hp] using h
      obtain ⟨E,Qs,he,hl,hk,hperm⟩ := ih ht
      refine ⟨E,R::Qs,he,?_,?_,?_⟩
      · simp [liveRoots,hp,hl]
      · simpa [deadRoots,hp] using hk
      · exact (List.Perm.cons R hperm).trans (List.Perm.swap _ _ _)

theorem extract_live {S : Tree α} (Rs : Forest S) (G : Tree α) (F : List (Tree α))
    (h : List.Forall₂ Cone.Iso (liveRoots Rs) (G::F)) :
    ∃ E : History S, ∃ Qs : Forest S,
      Cone.OptionIso E.project (some G) ∧ List.Forall₂ Cone.Iso (liveRoots Qs) F ∧
      deadRoots Qs = deadRoots Rs ∧ Rs.Perm (E::Qs) := by
  induction Rs with
  | nil => cases h
  | cons R Rs ih =>
    cases hp : R.project with
    | none =>
      have ht : List.Forall₂ Cone.Iso (liveRoots Rs) (G::F) := by simpa [liveRoots,hp] using h
      obtain ⟨E,Qs,he,hl,hk,hperm⟩ := ih ht
      refine ⟨E,R::Qs,he,?_,?_,?_⟩
      · simpa [liveRoots,hp] using hl
      · simp [deadRoots,hp,hk]
      · exact (List.Perm.cons R hperm).trans (List.Perm.swap _ _ _)
    | some H =>
      have ht : List.Forall₂ Cone.Iso (H::liveRoots Rs) (G::F) := by simpa [liveRoots,hp] using h
      cases ht with
      | cons hi hs =>
        exact ⟨R,Rs,by simpa [Cone.OptionIso,hp] using hi,hs,
          by simp [deadRoots,hp],.refl _⟩

/-- Incoming forests can be placed into any prescribed live/dead task order.
Only an actual permutation is used, so all events and lineage caps survive. -/
theorem align_tasks {S : Tree α} (Ps : List (Option (Tree α))) (Rs : Forest S)
    (h : Realizes Rs (taskLive Ps) (taskDead Ps)) :
    ∃ Qs : Forest S, TaskMatches Qs Ps ∧ Qs.Perm Rs := by
  induction Ps generalizing Rs with
  | nil =>
    have hl : liveRoots Rs = [] := List.forall₂_nil_right_iff.mp h.1
    have hk : deadRoots Rs = 0 := h.2
    have he : Rs = [] := List.eq_nil_of_length_eq_zero (by have hc := root_count Rs; simp [hl,hk] at hc; omega)
    subst Rs
    exact ⟨[],.nil,.refl _⟩
  | cons p Ps ih =>
    cases p with
    | none =>
      have hk : 0 < deadRoots Rs := by have hh := h.2; simp only [taskDead] at hh; omega
      obtain ⟨E,Ts,he,hl,ht,hperm⟩ := extract_dead Rs hk
      have hT : Realizes Ts (taskLive Ps) (taskDead Ps) := by
        refine ⟨?_,?_⟩
        · simpa only [hl,taskLive] using h.1
        · have hh := h.2; simp only [taskDead] at hh; omega
      obtain ⟨Us,hu,huperm⟩ := ih Ts hT
      refine ⟨E::Us,List.Forall₂.cons ?_ hu,?_⟩
      · simp [Cone.OptionIso,he]
      · exact (List.Perm.cons E huperm).trans hperm.symm
    | some G =>
      have hl : List.Forall₂ Cone.Iso (liveRoots Rs) (G::taskLive Ps) := h.1
      obtain ⟨E,Ts,he,ht,hk,hperm⟩ := extract_live Rs G (taskLive Ps) hl
      have hT : Realizes Ts (taskLive Ps) (taskDead Ps) :=
        ⟨ht,by simpa only [hk,taskDead] using h.2⟩
      obtain ⟨Us,hu,huperm⟩ := ih Ts hT
      exact ⟨E::Us,List.Forall₂.cons he hu,(List.Perm.cons E huperm).trans hperm.symm⟩

theorem forestCapped_perm {S : Tree α} {Rs Qs : Forest S} (h : Rs.Perm Qs)
    {B : ℕ} (hc : ForestCapped Rs B) : ForestCapped Qs B := by
  intro U
  have he := (h.map (General.lostEntries U)).sum_eq
  simpa only [he] using hc U

theorem cut_transport {G : Tree α} {J : List (Tree α)} {q : ℕ}
    (h : Cut G J q) (G' : Tree α) (hi : Cone.Iso G G') :
    ∃ J', Cut G' J' q ∧ List.Forall₂ Cone.Iso J J' := by
  induction h generalizing G' with
  | stop G => exact ⟨[G'],Cut.stop G',List.Forall₂.cons hi .nil⟩
  | fork hA hB ihA ihB =>
    cases hi with
    | fork ha hb =>
      obtain ⟨F',hF,hFI⟩ := ihA _ ha
      obtain ⟨J',hJ,hJI⟩ := ihB _ hb
      exact ⟨F'++J',Cut.fork hF hJ,List.rel_append hFI hJI⟩
    | crossed ha hb =>
      obtain ⟨F',hF,hFI⟩ := ihA _ ha
      obtain ⟨J',hJ,hJI⟩ := ihB _ hb
      exact ⟨F'++J',by simpa [Nat.add_comm] using Cut.crossed hJ hF,
        List.rel_append hFI hJI⟩
  | crossed hA hB ihA ihB =>
    cases hi with
    | fork ha hb =>
      obtain ⟨F',hF,hFI⟩ := ihA _ ha
      obtain ⟨J',hJ,hJI⟩ := ihB _ hb
      exact ⟨J'++F',Cut.crossed hF hJ,List.rel_append hJI hFI⟩
    | crossed ha hb =>
      obtain ⟨F',hF,hFI⟩ := ihA _ ha
      obtain ⟨J',hJ,hJI⟩ := ihB _ hb
      exact ⟨J'++F',by simpa [Nat.add_comm] using Cut.fork hJ hF,
        List.rel_append hJI hFI⟩

theorem cuts_transport {F J : List (Tree α)} {q : ℕ} (h : Cuts F J q)
    (F' : List (Tree α)) (hi : List.Forall₂ Cone.Iso F F') :
    ∃ J', Cuts F' J' q ∧ List.Forall₂ Cone.Iso J J' := by
  induction h generalizing F' with
  | nil => cases hi; exact ⟨[],Cuts.nil,.nil⟩
  | cons hcut hcuts ih =>
    cases hi with
    | cons hG hF =>
      obtain ⟨J',hj,hji⟩ := cut_transport hcut _ hG
      obtain ⟨K',hk,hki⟩ := ih _ hF
      exact ⟨J'++K',Cuts.cons hj hk,List.rel_append hji hki⟩

theorem routes_transport {A B : Tree α} {J : List (Tree α)}
    {Ps Qs : List (Option (Tree α))} (h : Routes A B J Ps Qs)
    (J' : List (Tree α)) (hi : List.Forall₂ Cone.Iso J J') : Routes A B J' Ps Qs := by
  induction h generalizing J' with
  | nil => cases hi; exact Routes.nil
  | cons hp hA hB ht ih =>
    cases hi with
    | cons hg hj =>
      exact Routes.cons (Cone.optionIso_trans hp hg) hA hB (ih _ hj)

theorem routes_lengths {A B : Tree α} {J : List (Tree α)}
    {Ps Qs : List (Option (Tree α))} (h : Routes A B J Ps Qs) :
    Ps.length = J.length ∧ Qs.length = J.length := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | cons hp hA hB ht ih => exact ⟨congrArg Nat.succ ih.1,congrArg Nat.succ ih.2⟩

theorem taskMatches_split {S : Tree α} (Rs : Forest S) (Ps Qs : List (Option (Tree α)))
    (h : TaskMatches Rs (Ps++Qs)) :
    ∃ Us Vs : Forest S, Rs = Us++Vs ∧ TaskMatches Us Ps ∧ TaskMatches Vs Qs :=
  ⟨Rs.take Ps.length,Rs.drop Ps.length,(List.take_append_drop _ _).symm,
    List.forall₂_take_append _ _ _ h,List.forall₂_drop_append _ _ _ h⟩

theorem no_live_dead {S : Tree α} (Rs : Forest S) (h : liveRoots Rs = []) : Dead Rs := by
  induction Rs with
  | nil => simp [Dead]
  | cons R Rs ih =>
    cases hp : R.project with
    | some G => simp [liveRoots,hp] at h
    | none =>
      have ht : liveRoots Rs = [] := by simpa [liveRoots,hp] using h
      intro Q hQ
      rcases List.mem_cons.mp hQ with rfl | hQ
      · exact hp
      · exact ih ht Q hQ

theorem taskMatches_none {S : Tree α} (Rs : Forest S) (r : ℕ)
    (h : TaskMatches Rs (List.replicate r none)) : Dead Rs ∧ Rs.length = r := by
  have hr := taskMatches_realizes h
  have hl : liveRoots Rs = [] := by simpa [Realizes] using hr.1
  exact ⟨no_live_dead Rs hl,by simpa using List.Forall₂.length_eq h⟩

/-- Pair aligned child histories into actual speciation exits for each live
frontier clade. This realizes both one-sided and native-speciation routes. -/
theorem routes_graft {A B : Tree α} {J : List (Tree α)} {Ps Qs : List (Option (Tree α))}
    (h : Routes A B J Ps Qs) (Ls : Forest A) (Rs : Forest B)
    (hL : TaskMatches Ls Ps) (hR : TaskMatches Rs Qs) :
    ∃ Ts : Forest (.fork A B), Matches Ts J ∧
      dups Ts = dups Ls+dups Rs ∧ losses Ts = losses Ls+losses Rs := by
  induction h generalizing Ls Rs with
  | nil =>
    cases hL; cases hR
    exact ⟨[],.nil,by simp [dups],by simp [losses]⟩
  | cons hp hA hB ht ih =>
    cases hL with
    | @cons X _ _ _ hX hXs =>
      cases hR with
      | @cons Y _ _ _ hY hYs =>
        obtain ⟨Ts,hTs,hD,hLs⟩ := ih _ _ hXs hYs
        refine ⟨History.split X Y::Ts,List.Forall₂.cons ?_ hTs,?_,?_⟩
        · exact Cone.optionIso_trans (Cone.merge_congr hX hY) hp
        · simp [dups,History.dups,hD,add_assoc,add_left_comm,add_comm]
        · simp [losses,History.losses,hLs,add_assoc,add_left_comm,add_comm]

theorem dead_split {A B : Tree α} (Ls : Forest A) (Rs : Forest B)
    (hL : Dead Ls) (hR : Dead Rs) (hlen : Ls.length = Rs.length) :
    ∃ Es : Forest (.fork A B), Dead Es ∧ Es.length = Ls.length ∧
      dups Es = dups Ls+dups Rs ∧ losses Es = losses Ls+losses Rs := by
  induction Ls generalizing Rs with
  | nil =>
    have he : Rs = [] := List.eq_nil_of_length_eq_zero hlen.symm
    subst Rs
    exact ⟨[],by simp [Dead],rfl,by simp [dups],by simp [losses]⟩
  | cons L Ls ih =>
    cases Rs with
    | nil => simp at hlen
    | cons R Rs =>
      have hl := hL L (by simp)
      have hr := hR R (by simp)
      have hLs : Dead Ls := fun X hX => hL X (by simp [hX])
      have hRs : Dead Rs := fun X hX => hR X (by simp [hX])
      obtain ⟨Es,hE,hln,hD,hLs'⟩ := ih Rs hLs hRs (by simpa using hlen)
      refine ⟨History.split L R::Es,?_,by simp [hln],?_,?_⟩
      · intro X hX
        rcases List.mem_cons.mp hX with rfl | hX
        · simp [History.project,hl,hr,merge]
        · exact hE X hX
      · simp [dups,History.dups,hD,add_assoc,add_left_comm,add_comm]
      · simp [losses,History.losses,hLs',add_assoc,add_left_comm,add_comm]

/-- Soundness of one internal-species transition: prescribed child forests
are aligned, paired into real speciations, and joined by actual duplications. -/
theorem transition_realization {A B : Tree α} {F J : List (Tree α)} {q : ℕ}
    (hcut : Cuts F J q) (Ps Qs : List (Option (Tree α))) (hroutes : Routes A B J Ps Qs)
    (Ls : Forest A) (Rs : Forest B) (k r : ℕ)
    (hL : Realizes Ls (taskLive Ps) (taskDead Ps+r))
    (hR : Realizes Rs (taskLive Qs) (taskDead Qs+r))
    (hseed : F = [] → k = 0 → r = 0) :
    ∃ Us : Forest (.fork A B), Realizes Us F k ∧
      dups Us = Multiset.replicate (q+(r-k)) (.fork A B)+dups Ls+dups Rs ∧
      losses Us = Multiset.replicate (k-r) (.fork A B)+losses Ls+losses Rs := by
  obtain ⟨As,hAs,hAp⟩ := align_tasks (Ps++List.replicate r none) Ls
    (by simpa [taskLive_append,taskDead_append] using hL)
  obtain ⟨Bs,hBs,hBp⟩ := align_tasks (Qs++List.replicate r none) Rs
    (by simpa [taskLive_append,taskDead_append] using hR)
  obtain ⟨AL,AD,hAe,hAL,hAD⟩ := taskMatches_split As Ps (List.replicate r none) hAs
  obtain ⟨BL,BD,hBe,hBL,hBD⟩ := taskMatches_split Bs Qs (List.replicate r none) hBs
  obtain ⟨Ts,hT,hTD,hTL⟩ := routes_graft hroutes AL BL hAL hBL
  have ha := taskMatches_none AD r hAD
  have hb := taskMatches_none BD r hBD
  obtain ⟨Es,hE,hEl,hED,hEL⟩ := dead_split AD BD ha.1 hb.1 (ha.2.trans hb.2.symm)
  have her : Es.length = r := hEl.trans ha.2
  have hseed' : F = [] → k = 0 → Es = [] := by
    intro hf hk
    apply List.eq_nil_of_length_eq_zero
    rw [her,hseed hf hk]
  obtain ⟨Us,hU,hUD,hUL⟩ := canonical_assembly hcut Ts Es hT hE k hseed'
  have hDA : dups AL+dups AD = dups Ls := by
    simpa only [hAe,dups_append] using dups_perm hAp
  have hDB : dups BL+dups BD = dups Rs := by
    simpa only [hBe,dups_append] using dups_perm hBp
  have hLA : losses AL+losses AD = losses Ls := by
    simpa only [hAe,losses_append] using losses_perm hAp
  have hLB : losses BL+losses BD = losses Rs := by
    simpa only [hBe,losses_append] using losses_perm hBp
  refine ⟨Us,hU,?_,?_⟩
  · rw [hUD,her,hTD,hED]
    calc
      _ = Multiset.replicate (q+(r-k)) (.fork A B)+(dups AL+dups AD)+(dups BL+dups BD) := by ac_rfl
      _ = _ := by rw [hDA,hDB]
  · rw [hUL,her,hTL,hEL]
    calc
      _ = Multiset.replicate (k-r) (.fork A B)+(losses AL+losses AD)+(losses BL+losses BD) := by ac_rfl
      _ = _ := by rw [hLA,hLB]

theorem realizes_append {S : Tree α} {Us Vs : Forest S} {F J : List (Tree α)}
    {k r : ℕ} (hU : Realizes Us F k) (hV : Realizes Vs J r) :
    Realizes (Us++Vs) (F++J) (k+r) := by
  exact ⟨by simpa only [liveRoots_append] using List.rel_append hU.1 hV.1,
    by simp only [deadRoots_append,hU.2,hV.2]⟩

theorem routes_append {A B : Tree α} {J K : List (Tree α)}
    {Ps Qs Us Vs : List (Option (Tree α))}
    (hJ : Routes A B J Ps Qs) (hK : Routes A B K Us Vs) :
    Routes A B (J++K) (Ps++Us) (Qs++Vs) := by
  induction hJ with
  | nil => exact hK
  | cons hp hA hB ht ih => exact Routes.cons hp hA hB ih

theorem singleton_tasks {S : Tree α} (R : History S) :
    Realizes [R] (taskLive [R.project]) (taskDead [R.project]) :=
  taskMatches_realizes (List.Forall₂.cons (Cone.optionIso_refl R.project) .nil)

/-- Literal boundary extraction. Traversal stops at species splits; local
losses disappear from the daughter lists, and fully extinct splits contribute
one anonymous lineage to each daughter. -/
theorem history_boundary {A B : Tree α} (R : History (.fork A B)) :
    ∃ Ps Qs : List (Option (Tree α)),
      Routes A B (liveRoots (exits R)) Ps Qs ∧
      Realizes (leftChildren R) (taskLive Ps) (taskDead Ps+passingDead R) ∧
      Realizes (rightChildren R) (taskLive Qs) (taskDead Qs+passingDead R) := by
  cases R with
  | loss S =>
    refine ⟨[],[],?_,?_,?_⟩
    · simpa [exits,liveRoots,History.project] using (Routes.nil (A:=A) (B:=B))
    · simp [Realizes,leftChildren,liveRoots,taskLive,deadRoots,taskDead,passingDead]
    · simp [Realizes,rightChildren,liveRoots,taskLive,deadRoots,taskDead,passingDead]
  | dup R Q =>
    obtain ⟨Ps,Qs,hR,hRL,hRR⟩ := history_boundary R
    obtain ⟨Us,Vs,hQ,hQL,hQR⟩ := history_boundary Q
    refine ⟨Ps++Us,Qs++Vs,?_,?_,?_⟩
    · simpa only [exits,liveRoots_append] using routes_append hR hQ
    · simpa only [leftChildren,taskLive_append,taskDead_append,passingDead,
        Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using realizes_append hRL hQL
    · simpa only [rightChildren,taskLive_append,taskDead_append,passingDead,
        Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using realizes_append hRR hQR
  | split R Q =>
    cases hm : merge R.project Q.project with
    | none =>
      have hp := (Cone.merge_none_iff R.project Q.project).mp hm
      refine ⟨[],[],?_,?_,?_⟩
      · simpa [exits,liveRoots,History.project,hm] using (Routes.nil (A:=A) (B:=B))
      · simpa [leftChildren,taskLive,taskDead,passingDead,hp.1,hp.2]
          using singleton_tasks R
      · simpa [rightChildren,taskLive,taskDead,passingDead,hp.1,hp.2]
          using singleton_tasks Q
    | some G =>
      have hz : passingDead (History.split R Q) = 0 := by
        cases hp : R.project <;> cases hq : Q.project <;>
          simp [hp,hq,merge,passingDead] at *
      refine ⟨[R.project],[Q.project],?_,?_,?_⟩
      · have hr : Routes A B [G] [R.project] [Q.project] :=
          Routes.cons (by simpa only [hm] using Cone.optionIso_refl (some G))
            (project_labels_subset R) (project_labels_subset Q) Routes.nil
        simpa [exits,liveRoots,History.project,hm] using hr
      · simpa only [leftChildren,hz,Nat.add_zero] using singleton_tasks R
      · simpa only [rightChildren,hz,Nat.add_zero] using singleton_tasks Q
termination_by General.historyNodes R
decreasing_by all_goals simp_wf <;> (try subst_vars) <;> simp only [General.historyNodes] <;> omega

theorem forest_boundary {A B : Tree α} (Fs : Forest (.fork A B)) :
    ∃ Ps Qs : List (Option (Tree α)),
      Routes A B (liveRoots (flatten Fs)) Ps Qs ∧
      Realizes (Fs.flatMap leftChildren) (taskLive Ps)
        (taskDead Ps+(Fs.map passingDead).sum) ∧
      Realizes (Fs.flatMap rightChildren) (taskLive Qs)
        (taskDead Qs+(Fs.map passingDead).sum) := by
  induction Fs with
  | nil => exact ⟨[],[],Routes.nil,⟨.nil,rfl⟩,⟨.nil,rfl⟩⟩
  | cons R Fs ih =>
    obtain ⟨Ps,Qs,hr,hL,hR⟩ := history_boundary R
    obtain ⟨Us,Vs,hf,hFL,hFR⟩ := ih
    refine ⟨Ps++Us,Qs++Vs,?_,?_,?_⟩
    · simpa [flatten,liveRoots_append] using routes_append hr hf
    · simpa only [List.flatMap_cons,taskLive_append,taskDead_append,List.map_cons,
        List.sum_cons,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using realizes_append hL hFL
    · simpa only [List.flatMap_cons,taskLive_append,taskDead_append,List.map_cons,
        List.sum_cons,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using realizes_append hR hFR

theorem history_event_partition {A B : Tree α} (R : History (.fork A B)) :
    R.dups = Multiset.replicate (cellD R) (.fork A B)+
      dups (leftChildren R)+dups (rightChildren R) ∧
    R.losses = Multiset.replicate (cellL R) (.fork A B)+
      losses (leftChildren R)+losses (rightChildren R) := by
  cases R with
  | loss S => simp [History.dups,History.losses,cellD,cellL,leftChildren,rightChildren,dups,losses]
  | split R Q =>
    simp [History.dups,History.losses,cellD,cellL,leftChildren,rightChildren,dups,losses]
  | dup R Q =>
    have hr := history_event_partition R
    have hq := history_event_partition Q
    constructor
    · simp [History.dups,cellD,leftChildren,rightChildren,dups_append,
        hr.1,hq.1,Multiset.replicate_add,Multiset.replicate_succ,
        ← Multiset.singleton_add,add_assoc,add_left_comm,add_comm]
    · simp [History.losses,cellL,leftChildren,rightChildren,losses_append,
        hr.2,hq.2,Multiset.replicate_add,add_assoc,add_left_comm,add_comm]
termination_by General.historyNodes R
decreasing_by all_goals simp_wf <;> (try subst_vars) <;> simp only [General.historyNodes] <;> omega

theorem forest_event_partition {A B : Tree α} (Fs : Forest (.fork A B)) :
    dups Fs = Multiset.replicate ((Fs.map cellD).sum) (.fork A B)+
      dups (Fs.flatMap leftChildren)+dups (Fs.flatMap rightChildren) ∧
    losses Fs = Multiset.replicate ((Fs.map cellL).sum) (.fork A B)+
      losses (Fs.flatMap leftChildren)+losses (Fs.flatMap rightChildren) := by
  induction Fs with
  | nil => simp [dups,losses]
  | cons R Fs ih =>
    have hr := history_event_partition R
    constructor
    · simp [dups,List.flatMap_cons,dups_append,hr.1,ih.1,
        Multiset.replicate_add,add_assoc,add_left_comm,add_comm]
    · simp [losses,List.flatMap_cons,losses_append,hr.2,ih.2,
        Multiset.replicate_add,add_assoc,add_left_comm,add_comm]

theorem forest_cell_partition {S : Tree α} (Fs : Forest S) :
    (Fs.map cellD).sum = (Fs.map cellN).sum+(Fs.map cellH).sum := by
  induction Fs with
  | nil => rfl
  | cons R Fs ih => simp [cell_partition R,ih,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem lostEntries_zero_of_not_below {S : Tree α} (R : History S) (U : Tree α)
    (h : ¬ Cone.Below U S) : General.lostEntries U R = 0 := by
  have he := General.lostEntries_le_entries R U
  rw [General.entries_zero_of_not_below R U h] at he
  exact Nat.eq_zero_of_le_zero he

theorem forest_lostEntries_zero {S : Tree α} (Rs : Forest S) (U : Tree α)
    (h : ¬ Cone.Below U S) : (Rs.map (General.lostEntries U)).sum = 0 := by
  induction Rs with
  | nil => rfl
  | cons R Rs ih => simp [lostEntries_zero_of_not_below R U h,ih]

/-- A daughter boundary contains only actual descendant entries of its
parent history. At the parent cell itself its contribution is zero. -/
theorem child_entries_le {A B : Tree α} (R : History (.fork A B)) (U : Tree α) :
    ((leftChildren R).map (General.lostEntries U)).sum ≤ General.lostEntries U R ∧
    ((rightChildren R).map (General.lostEntries U)).sum ≤ General.lostEntries U R := by
  by_cases he : Tree.fork A B = U
  · subst U
    rw [forest_lostEntries_zero _ _ (root_not_below_left A B),
      forest_lostEntries_zero _ _ (root_not_below_right A B)]
    exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  · cases R with
    | loss S => simp [leftChildren,rightChildren,General.lostEntries,he]
    | split R Q =>
      simp only [leftChildren,rightChildren,List.map_cons,List.map_nil,List.sum_cons,
        List.sum_nil,Nat.add_zero,General.lostEntries,if_neg he]
      exact ⟨Nat.le_add_right _ _,Nat.le_add_left _ _⟩
    | dup R Q =>
      have hr := child_entries_le R U
      have hq := child_entries_le Q U
      simp only [leftChildren,rightChildren,List.map_append,List.sum_append,
        General.lostEntries,if_neg he]
      exact ⟨Nat.add_le_add hr.1 hq.1,Nat.add_le_add hr.2 hq.2⟩
termination_by General.historyNodes R
decreasing_by all_goals simp_wf <;> (try subst_vars) <;> simp only [General.historyNodes] <;> omega

theorem child_forest_entries_le {A B : Tree α} (Fs : Forest (.fork A B)) (U : Tree α) :
    ((Fs.flatMap leftChildren).map (General.lostEntries U)).sum ≤
      (Fs.map (General.lostEntries U)).sum ∧
    ((Fs.flatMap rightChildren).map (General.lostEntries U)).sum ≤
      (Fs.map (General.lostEntries U)).sum := by
  induction Fs with
  | nil => exact ⟨le_refl _,le_refl _⟩
  | cons R Fs ih =>
    have hr := child_entries_le R U
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
    exact ⟨Nat.add_le_add hr.1 ih.1,Nat.add_le_add hr.2 ih.2⟩

theorem child_forest_capped {A B : Tree α} (Fs : Forest (.fork A B)) (cap : ℕ)
    (h : ForestCapped Fs cap) :
    ForestCapped (Fs.flatMap leftChildren) cap ∧
    ForestCapped (Fs.flatMap rightChildren) cap := by
  exact ⟨fun U => le_trans (child_forest_entries_le Fs U).1 (h U),
    fun U => le_trans (child_forest_entries_le Fs U).2 (h U)⟩

theorem realizes_empty {S : Tree α} (Fs : Forest S) (h : Realizes Fs [] 0) : Fs = [] := by
  have hl : liveRoots Fs = [] := List.forall₂_nil_right_iff.mp h.1
  have hk : deadRoots Fs = 0 := h.2
  apply List.eq_nil_of_length_eq_zero
  have hn := root_count Fs
  simp only [hl,List.length_nil,hk,Nat.zero_add] at hn
  exact hn.symm

/-- Completeness of an internal-species transition, derived from the actual
history forest. Native cuts, child routes, exact event multisets and the
anonymous-entry cap are all extracted rather than assumed. -/
theorem transition_decomposition {A B : Tree α} {F : List (Tree α)} {k cap : ℕ}
    (Fs : Forest (.fork A B)) (hF : Realizes Fs F k) (hc : ForestCapped Fs cap) :
    ∃ (J : List (Tree α)) (Ps Qs : List (Option (Tree α)))
      (q h t r : ℕ) (Ls : Forest A) (Rs : Forest B),
      Cuts F J q ∧ Routes A B J Ps Qs ∧
      Realizes Ls (taskLive Ps) (taskDead Ps+r) ∧
      Realizes Rs (taskLive Qs) (taskDead Qs+r) ∧
      k+h = t+r ∧ (F = [] → k = 0 → r = 0) ∧
      dups Fs = Multiset.replicate (q+h) (.fork A B)+dups Ls+dups Rs ∧
      losses Fs = Multiset.replicate t (.fork A B)+losses Ls+losses Rs ∧
      ForestCapped Ls cap ∧ ForestCapped Rs cap := by
  obtain ⟨Ps,Qs,hr,hL,hR⟩ := forest_boundary Fs
  obtain ⟨J,hcut,hJI⟩ := cuts_transport (forest_cuts Fs) F hF.1
  have hroute := routes_transport hr J hJI
  have hevents := forest_event_partition Fs
  have hcells := forest_cell_partition Fs
  have hbalance := forest_lineage_balance Fs
  have hcaps := child_forest_capped Fs cap hc
  refine ⟨J,Ps,Qs,(Fs.map cellN).sum,(Fs.map cellH).sum,
    (Fs.map cellL).sum,(Fs.map passingDead).sum,
    Fs.flatMap leftChildren,Fs.flatMap rightChildren,
    hcut,hroute,hL,hR,?_,?_,?_,hevents.2,hcaps.1,hcaps.2⟩
  · simpa only [hF.2] using hbalance
  · intro hf hk
    have hz : Fs = [] := realizes_empty Fs (by simpa only [hf,hk] using hF)
    simp only [hz,List.map_nil,List.sum_nil]
  · simpa only [hcells] using hevents.1

end Frontier
end WeightedConversion
