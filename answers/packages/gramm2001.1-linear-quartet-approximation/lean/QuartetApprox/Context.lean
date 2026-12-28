module
public import QuartetApprox.Geometry
@[expose] public section
namespace QuartetApprox

/-- A context is a binary tree whose optional leaf is a substitution hole. -/
def plug {α} (C : Tree (Option α)) (t : Tree α) : Tree α :=
  substitute (fun o => match o with | none => t | some x => .tip x) C

def liftTree {α} (t : Tree α) : Tree (Option α) :=
  substitute (fun x => .tip (some x)) t

@[simp] theorem plug_none {α} (t : Tree α) : plug (.tip none) t=t := rfl
@[simp] theorem plug_some {α} (x : α) (t : Tree α) : plug (.tip (some x)) t=.tip x := rfl
@[simp] theorem plug_fork {α} (a b : Tree (Option α)) (t : Tree α) :
    plug (.fork a b) t=.fork (plug a t) (plug b t) := rfl

@[simp] theorem plug_liftTree {α} (a t : Tree α) : plug (liftTree a) t=a := by
  induction a with
  | tip x => rfl
  | fork a b ha hb =>
    simp only [liftTree, substitute, plug] at ha hb ⊢
    rw [ha,hb]

/-- Composing contexts is ordinary substitution, so no local choice is lost. -/
def composeContext {α} (C D : Tree (Option α)) : Tree (Option α) :=
  substitute (fun o => match o with | none => D | some x => .tip (some x)) C

theorem plug_compose {α} (C D : Tree (Option α)) (t : Tree α) :
    plug (composeContext C D) t=plug C (plug D t) := by
  unfold plug composeContext
  rw [substitute_assoc]
  apply congrArg (fun g => substitute g C)
  funext o
  cases o <;> rfl

/-- Wrapping a marked local tree around a context gives a new context. -/
def wrapContext (W : Tree (Option Nat)) (C : Tree (Option Nat)) : Tree (Option Nat) :=
  substitute (fun o => match o with | none => C | some x => .tip (some x)) W

theorem plug_wrap (W : Tree (Option Nat)) (C : Tree (Option Nat)) (t : Tree Nat) :
    plug (wrapContext W C) t =
      substitute (fun o => match o with | none => plug C t | some x => .tip x) W := by
  unfold plug wrapContext
  rw [substitute_assoc]
  apply congrArg (fun g => substitute g W)
  funext o
  cases o <;> rfl

@[simp] theorem holes_liftTree (t : Tree Nat) : (labels (liftTree t)).count none=0 := by
  induction t with
  | tip x => simp [liftTree, substitute, labels]
  | fork a b ha hb =>
    simpa [liftTree, substitute, labels, List.count_append] using Nat.add_eq_zero_iff.mpr ⟨ha,hb⟩

theorem holes_wrap (W C : Tree (Option Nat)) :
    (labels (wrapContext W C)).count none=(labels W).count none*(labels C).count none := by
  induction W with
  | tip o => cases o <;> simp [wrapContext, substitute, labels]
  | fork a b ha hb =>
    simp only [wrapContext, substitute, labels, List.count_append] at ha hb ⊢
    rw [ha,hb]
    ring

/-- Cutting one backbone edge factors every replacement local tree through a
single-hole context and the fixed subtree below that edge. -/
theorem install_local_context (B : Tree Nat) (U : Finset Nat → Tree (Option Nat))
    (unique : (labels B).Nodup)
    (markers : ∀ q∈edgeNames B, (labels (U q)).count none=1)
    (e : Finset Nat) (he : e∈edgeNames B) :
    ∃ (C : Tree (Option Nat)) (below : Tree Nat), (labels C).count none=1 ∧
      ∀ W : Tree (Option Nat),
        install (Function.update U e W) B =
          plug C (substitute (fun o => match o with | none => below | some y => .tip y) W) := by
  induction B generalizing e with
  | tip x =>
    have heq : e={x} := by simpa [edgeNames] using he
    subst e
    refine ⟨.tip none, .tip x, by simp [labels], ?_⟩
    intro W
    simp only [install, Function.update_self, plug_none]
    apply congrArg (fun g => substitute g W)
    funext o
    cases o <;> rfl
  | fork a b ha hb =>
    have hda : (labels a).Nodup := unique.of_append_left
    have hdb : (labels b).Nodup := unique.of_append_right
    have hnames := List.nodup_cons.mp (edgeNames_nodup (.fork a b) unique)
    have hdis := List.disjoint_of_nodup_append hnames.2
    have hma : ∀ q∈edgeNames a, (labels (U q)).count none=1 :=
      fun q hq => markers q (List.mem_cons_of_mem _ (List.mem_append_left _ hq))
    have hmb : ∀ q∈edgeNames b, (labels (U q)).count none=1 :=
      fun q hq => markers q (List.mem_cons_of_mem _ (List.mem_append_right _ hq))
    by_cases hroot : e=clade (.fork a b)
    · subst e
      have hna : clade (.fork a b)∉edgeNames a :=
        fun hq => hnames.1 (List.mem_append_left _ hq)
      have hnb : clade (.fork a b)∉edgeNames b :=
        fun hq => hnames.1 (List.mem_append_right _ hq)
      refine ⟨.tip none, .fork (install U a) (install U b), by simp [labels], ?_⟩
      intro W
      simp only [install, Function.update_self, plug_none]
      rw [install_update_outside a U _ W hna, install_update_outside b U _ W hnb]
      apply congrArg (fun g => substitute g W)
      funext o
      cases o <;> rfl
    · have hab : e∈edgeNames a++edgeNames b := by
        rcases List.mem_cons.mp he with heq | hab
        · exact False.elim (hroot heq)
        · exact hab
      rcases List.mem_append.mp hab with hea | heb
      · have hnb : e∉edgeNames b := by
          intro heb
          exact (List.disjoint_iff_ne.mp hdis e hea e heb) rfl
        obtain ⟨C, below, hC, hlocal⟩ := ha hda hma e hea
        refine ⟨wrapContext (U (clade (.fork a b))) (.fork C (liftTree (install U b))), below, ?_, ?_⟩
        · rw [holes_wrap, markers _ (clade_mem_edgeNames _)]
          simp [labels, List.count_append, hC]
        · intro W
          have hqu : (Function.update U e W) (clade (.fork a b))=U (clade (.fork a b)) := by
            exact Function.update_of_ne (Ne.symm hroot) W U
          simp only [install, hqu]
          rw [hlocal W, install_update_outside b U e W hnb, plug_wrap, plug_fork, plug_liftTree]
          apply congrArg (fun g => substitute g (U (clade (.fork a b))))
          funext o
          cases o <;> rfl
      · have hna : e∉edgeNames a := by
          intro hea
          exact (List.disjoint_iff_ne.mp hdis e hea e heb) rfl
        obtain ⟨C, below, hC, hlocal⟩ := hb hdb hmb e heb
        refine ⟨wrapContext (U (clade (.fork a b))) (.fork (liftTree (install U a)) C), below, ?_, ?_⟩
        · rw [holes_wrap, markers _ (clade_mem_edgeNames _)]
          simp [labels, List.count_append, hC]
        · intro W
          have hqu : (Function.update U e W) (clade (.fork a b))=U (clade (.fork a b)) := by
            exact Function.update_of_ne (Ne.symm hroot) W U
          simp only [install, hqu]
          rw [install_update_outside a U e W hna, hlocal W, plug_wrap, plug_fork, plug_liftTree]
          apply congrArg (fun g => substitute g (U (clade (.fork a b))))
          funext o
          cases o <;> rfl

/-- Leaf multiplicities split across the unique substitution hole and the
fixed part of a context. -/
theorem count_plug (C : Tree (Option Nat)) (t : Tree Nat) (x : Nat) :
    (labels (plug C t)).count x =
      (labels C).count none*(labels t).count x+(labels C).count (some x) := by
  induction C with
  | tip o =>
    cases o with
    | none => simp [plug, substitute, labels]
    | some y =>
      simpa [plug, substitute, labels] using
        (List.count_map_of_injective [y] some (Option.some_injective Nat) x).symm
  | fork a b ha hb =>
    simp only [plug_fork, labels, List.count_append]
    rw [ha,hb]
    ring

end QuartetApprox
