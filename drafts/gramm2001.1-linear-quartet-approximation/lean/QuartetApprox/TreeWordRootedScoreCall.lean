module
public import QuartetApprox.TreeWordClearList
public import QuartetApprox.TreeWordTripleScore
public import QuartetApprox.TreeWordAnchorLayout
@[expose] public section
namespace QuartetApprox.TreeWordRootedScoreCall
open WordProgram
open TreeWordRelabel (unary)
set_option maxRecDepth 12000
set_option synthInstance.maxSize 30000

def clearIndices : List (Fin 32) := [0,4,5,6,7,8,9,10,11,12,13,14,16]
def treeSlots {K : Nat} (slot : Fin 32 → Fin (K+1)) : Fin 3 → Fin (K+1) := ![slot 0,slot 15,slot 12]
def inputSlots {K : Nat} (slot : Fin 32 → Fin (K+1)) (profile : Fin (K+1)) : Fin 3 → Fin (K+1) :=
  ![profile,slot 18,slot 13]
def prepare {K : Nat} (slot : Fin 32 → Fin (K+1)) (profile : Fin (K+1)) :=
  sequence (copyProgram (treeSlots slot)) (sequence (copyProgram (inputSlots slot profile))
    (TreeWordClearList.program (clearIndices.map slot)))
def program {K : Nat} (slot : Fin 32 → Fin (K+1)) (profile : Fin (K+1)) :=
  sequence (prepare slot profile) (TreeWordTripleScore.program.mapRegisters slot)
def clock (S : Nat) := 3000*(S+1)^6

theorem treeSlots_injective {K : Nat} (slot : Fin 32 → Fin (K+1)) (hi : Function.Injective slot) :
    Function.Injective (treeSlots slot) := by
  have heq : treeSlots slot=(fun i => slot (![0,15,12] i)) := by funext i; fin_cases i <;> rfl
  rw [heq]
  exact hi.comp (by decide : Function.Injective (fun i : Fin 3 => (![0,15,12] i : Fin 32)))
theorem inputSlots_injective {K : Nat} (slot : Fin 32 → Fin (K+1)) (hi : Function.Injective slot)
    (profile : Fin (K+1)) (outside : ∀ i,profile≠slot i) : Function.Injective (inputSlots slot profile) := by
  have ha := outside 18
  have hb := outside 13
  have ha' := Ne.symm ha
  have hb' := Ne.symm hb
  have hc := hi.ne (show (18 : Fin 32)≠13 by decide)
  intro i j he
  fin_cases i <;> fin_cases j <;> simp_all [inputSlots]

theorem prepare_runs {K : Nat} (slot : Fin 32 → Fin (K+1)) (hi : Function.Injective slot)
    (profile : Fin (K+1)) (outside : ∀ i,profile≠slot i) (S : Nat) (r : RegisterFile K)
    (small : WordBound S r) (t : Tree Nat) (tree : r (slot 0)=outputCode t) :
    (prepare slot profile).Runs (70*(S+1)) r (fun final =>
      TreeWordScoreLoops.Setup t (fun i => final (slot i)) ∧ final (slot 18)=r profile ∧ WordBound S final ∧
      ∀ j,(¬∃ i,slot i=j) → final j=r j) := by
  obtain ⟨a,ha,haeq,hasmall⟩ := TreeWordAnchor.copy_runs (treeSlots slot) (treeSlots_injective slot hi) S r small
  obtain ⟨b,hb,hbeq,hbsmall⟩ := TreeWordAnchor.copy_runs (inputSlots slot profile)
    (inputSlots_injective slot hi profile outside) S a.registers hasmall
  obtain ⟨c,hc,hceq,hcsmall⟩ := TreeWordClearList.runs_clear (clearIndices.map slot) S b.registers hbsmall
  have hmem (i : Fin 32) : slot i∈clearIndices.map slot ↔ i∈clearIndices := by simp [hi.eq_iff]
  have hread (i : Fin 32) : c.registers (slot i)=if i∈clearIndices then [] else b.registers (slot i) := by
    rw [hceq,TreeWordClearList.registers_at]
    simp only [hmem]
  have htree : c.registers (slot 15)=outputCode t := by
    rw [hread]
    simp only [show (15 : Fin 32)∉clearIndices by decide,ite_false,hbeq]
    rw [copyRegisters_frame (inputSlots slot profile) a.registers (slot 15)
      (hi.ne (show (15 : Fin 32)≠18 by decide)) (hi.ne (show (15 : Fin 32)≠13 by decide)),haeq]
    exact (copyRegisters_target (treeSlots slot) r).trans tree
  have hinput : c.registers (slot 18)=r profile := by
    rw [hread]
    simp only [show (18 : Fin 32)∉clearIndices by decide,ite_false,hbeq]
    change copyRegisters (inputSlots slot profile) a.registers ((inputSlots slot profile) 1)=r profile
    rw [copyRegisters_target,haeq]
    exact copyRegisters_frame (treeSlots slot) r profile (outside 15) (outside 12)
  have hsetup : TreeWordScoreLoops.Setup t (fun i => c.registers (slot i)) := by
    have hcases : ∀ i∈TreeWordScoreLoops.setupReads,i=15 ∨ i∈clearIndices := by decide
    intro i hiRead
    change c.registers (slot i)=TreeWordScoreLoops.setupWord t i
    by_cases ht : i=15
    · subst i; simpa only [TreeWordScoreLoops.setupWord,ite_true] using htree
    · have hc := (hcases i hiRead).resolve_left ht
      rw [hread,if_pos hc]
      simp only [TreeWordScoreLoops.setupWord,ht,ite_false]
  have htail := sequence_eval (copyProgram (inputSlots slot profile))
    (TreeWordClearList.program (clearIndices.map slot)) _ _ _ _ _ hb hc
  have hall := sequence_eval (copyProgram (treeSlots slot))
    (sequence (copyProgram (inputSlots slot profile)) (TreeWordClearList.program (clearIndices.map slot)))
    _ _ _ _ _ ha htail
  have hr : (prepare slot profile).Runs (10*(S+1)+(10*(S+1)+((clearIndices.map slot).length*(S+3)+1)+1)+1) r
      (fun final => TreeWordScoreLoops.Setup t (fun i => final (slot i)) ∧ final (slot 18)=r profile ∧ WordBound S final ∧
        ∀ j,(¬∃ i,slot i=j) → final j=r j) := by
    refine ⟨_,hall,hsetup,hinput,hcsmall,?_⟩
    intro j hj
    change c.registers j=r j
    rw [hceq,TreeWordClearList.registers_at,if_neg (by
      rintro h; obtain ⟨i,_,hi⟩ := List.mem_map.mp h; exact hj ⟨i,hi⟩),hbeq]
    rw [copyRegisters_frame (inputSlots slot profile) a.registers j
      (by intro he; exact hj ⟨18,he.symm⟩) (by intro he; exact hj ⟨13,he.symm⟩),haeq]
    exact copyRegisters_frame (treeSlots slot) r j (by intro he; exact hj ⟨15,he.symm⟩)
      (by intro he; exact hj ⟨12,he.symm⟩)
  exact hr.mono (by simp only [List.length_map,clearIndices,List.length_cons,List.length_nil]; omega)

theorem score_bound (n : Nat) (data : Profile) (t : Tree Nat) : score 3 n data t≤(inputCode 3 n data).length := by
  have hs : score 3 n data t≤(choose 3 (List.range n)).length := List.length_filter_le _ _
  rw [inputCode_length_tagStream]
  omega

theorem score_runs {K : Nat} (slot : Fin 32 → Fin (K+1)) (hi : Function.Injective slot)
    (profile : Fin (K+1)) (outside : ∀ i,profile≠slot i) (n S : Nat) (data : Profile)
    (t : Tree Nat) (valid : onLabels n t) (r : RegisterFile K) (small : WordBound S r)
    (tree : r (slot 0)=outputCode t) (input : r profile=inputCode 3 n data) (nS : n≤S) :
    (program slot profile).Runs (clock S) r (fun final =>
      final (slot 15)=outputCode t ∧ final (slot 20)=unary (score 3 n data t) ∧ WordBound S final ∧
      ∀ j,(¬∃ i,slot i=j) → final j=r j) := by
  have treeSize : (outputCode t).length≤S := by simpa only [tree] using small (slot 0)
  have inputSize : (inputCode 3 n data).length≤S := by simpa only [input] using small profile
  obtain ⟨ready,hready,hsetup,hinput,hsmall,hframe⟩ := prepare_runs slot hi profile outside S r small t tree
  obtain ⟨scored,hscore,hfinalSetup,hfinalPrivate,h18,h20,hscoreFrame⟩ := TreeWordTripleScore.score_runs_saved slot hi
    n S data t valid nS treeSize ready.registers (hinput.trans input) hsetup (fun i _ _ => hsmall (slot i)) (hsmall (slot 20))
  have hall := sequence_eval (prepare slot profile) (TreeWordTripleScore.program.mapRegisters slot) _ _ _ _ _ hready hscore
  have hr : (program slot profile).Runs (70*(S+1)+TreeWordTripleScore.clock S+1) r (fun final =>
      final (slot 15)=outputCode t ∧ final (slot 20)=unary (score 3 n data t) ∧ WordBound S final ∧
      ∀ j,(¬∃ i,slot i=j) → final j=r j) := by
    refine ⟨_,hall,TreeWordScoreLoops.Setup.tree t _ hfinalSetup,h20,?_,?_⟩
    · intro j
      change (scored.registers j).length≤S
      by_cases hj : ∃ i,slot i=j
      · obtain ⟨i,rfl⟩ := hj
        by_cases h1 : i=18
        · subst i; simp only [h18,List.length_nil]; omega
        · by_cases h2 : i=20
          · subst i; rw [h20]; simpa only [unary,List.length_replicate] using (score_bound n data t).trans inputSize
          · exact hfinalPrivate i h1 h2
      · rw [hscoreFrame j hj]
        exact hsmall j
    · intro j hj
      exact (hscoreFrame j hj).trans (hframe j hj)
  exact hr.mono (by
    unfold TreeWordTripleScore.clock clock
    have hpow : S+1≤(S+1)^6 := by nlinarith [Nat.zero_le (S^2),Nat.zero_le (S^3),Nat.zero_le (S^4),Nat.zero_le (S^5),Nat.zero_le (S^6)]
    nlinarith)

end QuartetApprox.TreeWordRootedScoreCall
