module
public import LevelTwoWern.Six
public import LevelTwoWern.Bridge
public import LevelTwoWern.Schedule
public import LevelTwoWern.Normal
public import LevelTwoWern.Matching
public import LevelTwoWern.Positive
public import LevelTwoWern.Forbidden
public import LevelTwoWern.Iso
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LevelTwoWern
open Finset Filter
open scoped Classical

open Recovery

lemma six_description (N : Network) (v : Valid N) (s : SimpleSuppression N)
    (g : GirthSix N) (hl : N.leaves.card = 6) (level : ExactLevelTwo N) :
    ∃ (F : Frame N) (o p : Options), (o,p) ∈ casesList ∧
      ∀ a b c d, ({a,b,c,d} : Finset (Fin 6)).card = 4 →
        (Displays N (F.tip a) (F.tip b) (F.tip c) (F.tip d) ↔ Shows o p a b c d) := by
  obtain ⟨⟨F⟩,c⟩ := six_frame N v s g hl level
  obtain ⟨o,p,sc⟩ := six_schedule N v s F c (up_core N v s F)
  obtain ⟨i,j,hit,eq⟩ := options_normal o p sc.1 sc.2.1 sc.2.2.1 (schedule_spans v s F sc)
  exact ⟨F,i,j,hit,fun a b c d card =>
    (schedule_displays v s F sc a b c d card).trans (eq a b c d)⟩

lemma label_permutation {N M : Network} (F : Frame N) (G : Frame M) (same : N.leaves = M.leaves) :
    ∃ π : Equiv.Perm (Fin 6), ∀ i, G.tip (π i) = F.tip i := by
  have find (i : Fin 6) : ∃ j, G.tip j = F.tip i :=
    (G.tips _).mp (same ▸ (F.tips _).mpr ⟨i,rfl⟩)
  choose f hf using find
  have inj : Function.Injective f := by
    intro i j e
    exact F.tip_inj ((hf i).symm.trans ((congrArg G.tip e).trans (hf j)))
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj),hf⟩

theorem six_leaf_containment (N M : Network)
    (validN : Valid N) (validM : Valid M)
    (simpleN : SimpleSuppression N) (simpleM : SimpleSuppression M)
    (levelN : ExactLevelTwo N) (levelM : ExactLevelTwo M)
    (girthN : GirthSix N) (girthM : GirthSix M) (same : N.leaves = M.leaves)
    (size : N.leaves.card = 6) (quartets : ∀ a b c d, Displays M a b c d → Displays N a b c d) :
    UnrootedIso N M := by
  obtain ⟨F,o,p,_,shown⟩ := six_description N validN simpleN girthN size levelN
  obtain ⟨G,q,r,hit,shown'⟩ := six_description M validM simpleM girthM (same ▸ size) levelM
  obtain ⟨π,tips⟩ := label_permutation F G same
  obtain ⟨s,pos⟩ := positive_shows hit
  have tr : Transfers π s := by
    intro a b c d h bad need
    by_contra ok
    have card := perm_card π h
    have yes := (shown' _ _ _ _ card).mpr (pos _ _ _ _ card ok need)
    simp only [tips] at yes
    exact forbidden_not_shown o p a b c d bad
      ((shown _ _ _ _ h).mp (quartets _ _ _ _ yes))
  exact frames_iso F G π tips (pairs π s tr) (parity π s tr)

theorem six_leaf_quartets_determine_unrooted_graph (N M : Network)
    (validN : Valid N) (validM : Valid M)
    (simpleN : SimpleSuppression N) (simpleM : SimpleSuppression M)
    (levelN : ExactLevelTwo N) (levelM : ExactLevelTwo M)
    (girthN : GirthSix N) (girthM : GirthSix M) (same : N.leaves = M.leaves)
    (size : N.leaves.card = 6) (quartets : ∀ a b c d, Displays N a b c d ↔ Displays M a b c d) :
    UnrootedIso N M := by
  exact six_leaf_containment N M validN validM simpleN simpleM levelN levelM girthN girthM
    same size (fun a b c d => (quartets a b c d).mpr)

end LevelTwoWern
