module

public import CassThreeTrees.GraphCheck
public import CassThreeTrees.Trace

@[expose] public section
namespace CassThreeTrees

section

open Finset

def fig0 : List Nat := [0,0,0,1,1,2,2,3,4,4,5,6,6,9,12,9,15,3,5,17,18]
def fig1 : List Nat := [0,0,0,1,1,2,2,3,4,4,5,6,6,9,12,12,15,16,5,17,18]
def fig2 : List Nat := [0,0,0,1,1,2,2,3,4,4,5,6,6,9,12,12,15,3,16,17,18]
def fig3 : List Nat := [0,0,0,1,1,2,2,3,4,4,5,6,6,9,12,12,15,16,16,17,18]
def fig4 : List Nat := [0,0,0,1,1,2,2,3,4,4,5,6,6,9,12,9,15,16,16,17,18]
def fig5 : List Nat := [0,0,0,1,1,2,2,3,4,4,5,6,6,9,12,9,15,3,16,17,18]
def fig6 : List Nat := [0,0,0,1,1,2,2,3,4,4,5,6,6,9,12,9,15,16,5,17,18]

def figWitness : List (Cluster × Nat × List Nat) :=
  [
    (3,5,fig0),
    (15,2,fig0),
    (12,6,fig0),
    (240,1,fig0),
    (144,3,fig0),
    (96,4,fig0),
    (31,2,fig1),
    (5,12,fig2),
    (13,6,fig2),
    (29,6,fig3),
    (224,1,fig1),
    (113,4,fig4),
    (241,1,fig5),
    (14,2,fig5),
    (48,9,fig6),
    (112,4,fig6)]

def out0 : List Nat := [0,0,0,1,1,2,2,3,4,3,4,6,8,8,9,10,11,11,13,17,13,18,20]
def out1 : List Nat := [0,0,0,1,1,2,2,3,4,3,4,6,8,8,9,10,11,11,6,17,17,18,20]
def out2 : List Nat := [0,0,0,1,1,2,2,3,4,3,4,6,8,8,9,10,11,11,6,17,13,18,20]
def out3 : List Nat := [0,0,0,1,1,2,2,3,4,5,5,6,8,8,9,10,11,11,6,17,13,18,20]
def out4 : List Nat := [0,0,0,1,1,2,2,3,4,5,5,6,8,8,9,10,11,11,6,17,17,18,20]
def out5 : List Nat := [0,0,0,1,1,2,2,3,4,5,4,6,8,8,9,10,11,11,6,17,17,18,20]
def out6 : List Nat := [0,0,0,1,1,2,2,3,4,5,4,6,8,8,9,10,11,11,13,17,17,18,20]
def out7 : List Nat := [0,0,0,1,1,2,2,3,4,3,5,6,8,8,9,10,11,11,6,17,13,18,20]
def out8 : List Nat := [0,0,0,1,1,2,2,3,4,3,5,6,8,8,9,10,11,11,6,17,17,18,20]

def outWitness : List (Cluster × Nat × List Nat) :=
  [
    (3,13,out0),
    (15,2,out1),
    (12,11,out2),
    (240,1,out1),
    (144,5,out3),
    (96,1,out4),
    (31,2,out5),
    (5,17,out1),
    (13,11,out1),
    (29,2,out6),
    (224,1,out5),
    (113,1,out7),
    (241,1,out2),
    (14,2,out2),
    (48,3,out2),
    (112,1,out8)]

set_option maxHeartbeats 5000000
set_option maxRecDepth 4000

theorem published_comparison :
    17 ∉ wanted ∧ published.flatten.eraseDups.Perm (17 :: wanted) ∧
    covers figureNetwork (17 :: wanted) = true := by
  decide +kernel

theorem figure_certificate : fullCertificate figureNetwork figureLeaves 3 := by
  refine ⟨representing_level_three_witness.1,?_,?_,?_,?_,?_,representing_level_three_witness⟩
  · unfold labelsAt
    decide +kernel
  · apply represents_of_check (rows := figWitness)
    decide +kernel
  · apply level_of_total
    decide +kernel
  · intro h
    have block := block_of_check (G := numbered figureNetwork) (S := core figureNetwork)
      (n := 13) (by decide +kernel) 0
    have contra := h _ (by decide +kernel) _ (by decide +kernel) block
    exact (by decide +kernel : ¬(∑ v ∈ core figureNetwork,
        (incoming (numbered figureNetwork) (core figureNetwork) v).card) ≤
      (core figureNetwork).card - 1 + (3-1)) contra
  · exact block_of_check (n := 13) (by decide +kernel) _

theorem output_certificate : fullCertificate outNetwork outLeaves 4 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · unfold labelsAt
    decide +kernel
  · apply represents_of_check (rows := outWitness)
    decide +kernel
  · apply level_of_total
    decide +kernel
  · intro h
    have block := block_of_check (G := numbered outNetwork) (S := core outNetwork)
      (n := 14) (by decide +kernel) 0
    have contra := h _ (by decide +kernel) _ (by decide +kernel) block
    exact (by decide +kernel : ¬(∑ v ∈ core outNetwork,
        (incoming (numbered outNetwork) (core outNetwork) v).card) ≤
      (core outNetwork).card - 1 + (4-1)) contra
  · exact block_of_check (n := 14) (by decide +kernel) _
  · unfold qualifying
    decide +kernel

theorem optimal_level_is_three :
    fullCertificate figureNetwork figureLeaves 3 ∧
    ∀ G S r L, Represents G S r L → ¬LevelAtMost G S 2 :=
  ⟨figure_certificate,fun G S r L hs h => by
    have := level_lower_bound G S r L 2 hs h
    omega⟩

theorem first_success_at_four (p : Policy) :
    (∀ k ≤ 3, ¬∃ q g, RawCass p k initial q g) ∧
    (∃ q, RawCass p 4 initial q finalDiagram) ∧
    cleanCheck finalDiagram 5 finalOrder = true ∧ fullCertificate outNetwork outLeaves 4 :=
  ⟨fun _ => cass_has_no_raw_candidate_through_three p, (cass_can_return_level_four p).1,
    (cass_can_return_level_four p).2.1, output_certificate⟩

end

end CassThreeTrees
