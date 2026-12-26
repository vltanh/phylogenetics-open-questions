module
public import QuartetApprox.MachineAnchorGroupLoop
@[expose] public section
namespace QuartetApprox.AnchorInputMachine

def fourthMutable : Finset (Fin 20) := {0,3,7,11,15,16,17,18}

theorem FourthPost.frame (n a x y z : Nat) (data : Profile) (suffix : List (Fin 3))
    (acc : List Bool) (reference r : Registers) (h : FourthPost n a x y z data suffix acc reference r) :
    MutableFrame fourthMutable r reference := by
  intro i hout
  have hh : i≠0 ∧ i≠3 ∧ i≠7 ∧ i≠11 ∧ i≠15 ∧ i≠16 ∧ i≠17 ∧ i≠18 := by
    simpa only [fourthMutable,Finset.mem_insert,Finset.mem_singleton,not_or] using hout
  exact h.1 i hh.1 hh.2.1 hh.2.2.1 hh.2.2.2.1 hh.2.2.2.2.1
    hh.2.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2

theorem FourthPost.small (n a x y z : Nat) (data : Profile) (suffix : List (Fin 3))
    (acc : List Bool) (reference r : Registers) (href : Small n reference)
    (h : FourthPost n a x y z data suffix acc reference r) : Small n r := by
  intro i h0 h3
  by_cases h7 : i=7
  · subst i
    simpa only [h.2.2.2.2.2.1,List.length_replicate] using Nat.le_refl n
  · by_cases h11 : i=11
    · subst i
      simpa only [h.2.2.2.2.2.2,List.length_nil] using Nat.zero_le n
    · by_cases h15 : i=15
      · subst i
        simpa only [h.2.2.2.2.1,List.length_nil] using Nat.zero_le n
      · by_cases h16 : i=16
        · subst i
          exact h.2.2.2.1.1
        · by_cases h17 : i=17
          · subst i
            exact h.2.2.2.1.2.1
          · by_cases h18 : i=18
            · subst i
              exact h.2.2.2.1.2.2
            · have he := h.1 i h0 h3 h7 h11 h15 h16 h17 h18
              simpa only [he] using href i h0 h3

end QuartetApprox.AnchorInputMachine
