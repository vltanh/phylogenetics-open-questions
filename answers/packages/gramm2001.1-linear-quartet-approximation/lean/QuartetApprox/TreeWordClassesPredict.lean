module
public import QuartetApprox.TreeWordClassesLayout
@[expose] public section
namespace QuartetApprox.TreeWordClasses
open WordProgram
open TreeWordRelabel (unary)
set_option synthInstance.maxSize 20000

def Protected {K b : Nat} (l : Layout K b) (i : Fin (K+1)) : Prop :=
  i≠l.flag ∧ i≠l.location ∧ ∀ j,i≠l.slot j
def Frame {K b : Nat} (l : Layout K b) (final reference : RegisterFile K) : Prop :=
  ∀ i,Protected l i → final i=reference i

theorem Frame.refl {K b : Nat} (l : Layout K b) (r : RegisterFile K) : Frame l r r := by
  intro _ _; rfl
theorem Frame.trans {K b : Nat} {l : Layout K b} {a b c : RegisterFile K}
    (h : Frame l a b) (g : Frame l b c) : Frame l a c := by
  intro i hi; exact (h i hi).trans (g i hi)
theorem WellFormed.protected_core {K b : Nat} {l : Layout K b} (h : WellFormed l)
    (i : Fin 7) (h2 : i≠2) (h3 : i≠3) : Protected l (l.core i) :=
  ⟨h.core_ne i 2 h2,h.core_ne i 3 h3,h.core_outside i⟩
theorem WellFormed.protected_anchor {K b : Nat} {l : Layout K b} (h : WellFormed l)
    (i : Fin b) : Protected l (l.anchor i) :=
  ⟨h.anchor_core_ne i 2,h.anchor_core_ne i 3,h.anchor_outside i⟩

theorem Frame.of_correction {K b : Nat} (l : Layout K b) (final reference : RegisterFile K)
    (h : StreamFrame (TreeWordCorrection.writes l.correction) final reference) : Frame l final reference := by
  intro i hi
  exact h i (clean_of_outside l i hi.2.1 hi.2.2)

def predictProgram {K b : Nat} (l : Layout K b) (t : Tree Nat) :=
  TreeWordPredict.program l.slot l.profile l.current l.flag l.location l.anchor t

theorem predict_runs {K b : Nat} (l : Layout K b) (h : WellFormed l)
    (t : Tree Nat) (n S x : Nat) (labels : Fin b → Nat) (ordered : StrictMono labels)
    (fresh : ∀ i,x≠labels i) (hx : x<n) (hn : ∀ i,labels i<n) (nS : n ≤ S)
    (oneS : 1 ≤ S) (edgeS : (edgeNames t).length ≤ S) (data : Profile) (r : RegisterFile K)
    (input : r l.profile=inputCode 3 n data) (currentWord : r l.current=unary x)
    (anchorWords : ∀ i,r (l.anchor i)=unary (labels i)) (small : WordBound S r) :
    (predictProgram l t).Runs (TreeWordPredict.clock b t S) r (fun final =>
      WordBound S final ∧ final l.location=unary (TreeWordTemplate.predictedIndex labels x t data).val ∧
      Frame l final r) := by
  have hr := TreeWordPredict.runs_predict l.slot h.slot_injective l.profile l.current l.flag l.location l.anchor
    (h.core_outside 0) (h.core_outside 1) h.anchor_outside (h.core_outside 2) (h.core_outside 3)
    (h.core_ne 3 2 (by decide)) (h.core_ne 0 2 (by decide)) (h.core_ne 1 2 (by decide))
    (fun i => h.anchor_core_ne i 2) (h.core_ne 0 3 (by decide)) (h.core_ne 1 3 (by decide))
    (fun i => h.anchor_core_ne i 3) t n S x labels ordered fresh hx hn nS oneS edgeS data r
    input currentWord anchorWords small
  exact hr.post (by
    intro final hf
    refine ⟨hf.1,hf.2.1,?_⟩
    intro i hi
    exact hf.2.2 i hi.1 hi.2.1 (by rintro ⟨j,hj⟩; exact hi.2.2 j hj.symm))

end QuartetApprox.TreeWordClasses
