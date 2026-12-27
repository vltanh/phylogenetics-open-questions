module
public import QuartetApprox.MachineAnchorCandidate
@[expose] public section
namespace QuartetApprox.AnchorCandidateMachine
open WordProgram

noncomputable def programFintype (M : Machine) : Fintype (Control (program M)) := by
  letI : Finite (Control (program M)) := program_finite M
  exact Fintype.ofFinite _

def polyClock (C d S : Nat) : Nat := (1300+200*C)*(S+1)^(d+5)

theorem clock_polynomial (n a C d S : Nat) (data : Profile) (ha : a<n)
    (inputSize : (inputCode 4 n data).length≤S) (r : RegisterFile 22)
    (work : (r 20).length≤S ∧ (r 21).length≤S ∧ (r 22).length≤S) :
    clock n data (inputCode 3 (n-1) (normalizedAnchorData a data))
      (C*((inputCode 3 (n-1) (normalizedAnchorData a data)).length+1)^d) r≤polyClock C d S := by
  let x := S+1
  let p := x^(d+5)
  have hx : 1≤x := by dsimp [x]; omega
  have hp : 1≤p := Nat.one_le_pow _ x (by omega)
  have hxP : x≤p := by
    simpa only [pow_one] using (pow_le_pow_right' hx (show 1≤d+5 by omega))
  have hroot := (normalized_input_length_le n a data ha).trans inputSize
  have hn : n≤S := by
    have hlen := inputCode_length_tagStream 4 n data
    omega
  have h5 : ((inputCode 4 n data).length+1)^5≤p :=
    (Nat.pow_le_pow_left (by omega) 5).trans (pow_le_pow_right' hx (by omega))
  have h2 : (n+1)^2≤p :=
    (Nat.pow_le_pow_left (by omega) 2).trans (pow_le_pow_right' hx (by omega))
  have hd : ((inputCode 3 (n-1) (normalizedAnchorData a data)).length+1)^d≤p :=
    (Nat.pow_le_pow_left (by omega) d).trans (pow_le_pow_right' hx (by omega))
  have hs : S≤p := (show S≤x by dsimp [x]; omega).trans hxP
  have hr : (inputCode 3 (n-1) (normalizedAnchorData a data)).length+1≤p :=
    (show (inputCode 3 (n-1) (normalizedAnchorData a data)).length+1≤x by dsimp [x]; omega).trans hxP
  have hmain := Nat.mul_le_mul_left 1000 h5
  have hrel := Nat.mul_le_mul_left 60 h2
  have hcall := Nat.mul_le_mul_left C hd
  dsimp only [clock,polyClock]
  change _≤(1300+200*C)*p
  nlinarith [work.1,work.2.1,work.2.2]

theorem candidate_runs_poly (M : Machine) (n a C d S : Nat) (data : Profile) (ha : a<n)
    (inputSize : (inputCode 4 n data).length≤S) (R : Tree Nat) (valid : onLabels (n-1) R)
    (exec : executes M (inputCode 3 (n-1) (normalizedAnchorData a data)) (outputCode R)
      (C*((inputCode 3 (n-1) (normalizedAnchorData a data)).length+1)^d))
    (r : RegisterFile 22) (input : r 0=inputCode 4 n data)
    (anchor : r 2=List.replicate a true) (small : Small n r) (acc : (r 3).length≤n)
    (work : (r 20).length≤S ∧ (r 21).length≤S ∧ (r 22).length≤S) :
    (program M).Runs (polyClock C d S) r
      (fun final => final 0=outputCode (anchorCandidate a R) ∧ final 2=r 2 ∧ Small n final ∧
        final 3=[] ∧ final 20=[] ∧ final 21=[] ∧ final 22=[]) := by
  exact (candidate_runs M n a data ha R valid _ exec r input anchor small acc).mono
    (clock_polynomial n a C d S data ha inputSize r work)

/-- Caller interface for a complete original-machine anchor computation.
The input and output are literal source codes. The clock is polynomial in
any supplied bound on input/private word lengths, and all outside words
are preserved. -/
theorem candidate_runs_saved {K : Nat} (M : Machine) (slot : Fin 23 → Fin (K+1))
    (hi : Function.Injective slot) (n a C d S : Nat) (data : Profile) (ha : a<n)
    (inputSize : (inputCode 4 n data).length≤S) (R : Tree Nat) (valid : onLabels (n-1) R)
    (exec : executes M (inputCode 3 (n-1) (normalizedAnchorData a data)) (outputCode R)
      (C*((inputCode 3 (n-1) (normalizedAnchorData a data)).length+1)^d))
    (r : RegisterFile K) (input : r (slot 0)=inputCode 4 n data)
    (anchor : r (slot 2)=List.replicate a true)
    (small : ∀ i : Fin 20,i≠0 → i≠3 → (r (slot (inputSlots i))).length≤n)
    (acc : (r (slot 3)).length≤n)
    (work : (r (slot 20)).length≤S ∧ (r (slot 21)).length≤S ∧ (r (slot 22)).length≤S) :
    ((program M).mapRegisters slot).Runs (polyClock C d S) r (fun final =>
      final (slot 0)=outputCode (anchorCandidate a R) ∧ final (slot 2)=r (slot 2) ∧
      (∀ i : Fin 20,i≠0 → i≠3 → (final (slot (inputSlots i))).length≤n) ∧
      final (slot 3)=[] ∧ final (slot 20)=[] ∧ final (slot 21)=[] ∧ final (slot 22)=[] ∧
      ∀ j : Fin (K+1),(¬∃ i,slot i=j) → final j=r j) := by
  let localFile : RegisterFile 22 := fun i => r (slot i)
  obtain ⟨final,he,hpost⟩ := candidate_runs_poly M n a C d S data ha inputSize R valid exec
    localFile input anchor small acc work
  have hp := eval_mapRegisters (program M) slot hi r (polyClock C d S) ⟨(program M).start,localFile⟩
  rw [he,Option.map_some] at hp
  have embedded : Function.extend slot localFile r=r := extend_registerFile_self slot hi r
  refine ⟨final.mapRegisters slot r,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [WordProgram.mapRegisters,WordConfig.mapRegisters,embedded] using hp
  · simpa only [WordConfig.mapRegisters,hi.extend_apply] using hpost.1
  · simpa only [WordConfig.mapRegisters,hi.extend_apply,localFile] using hpost.2.1
  · intro i hi0 hi3
    simpa only [WordConfig.mapRegisters,hi.extend_apply] using hpost.2.2.1 i hi0 hi3
  · simpa only [WordConfig.mapRegisters,hi.extend_apply] using hpost.2.2.2.1
  · simpa only [WordConfig.mapRegisters,hi.extend_apply] using hpost.2.2.2.2.1
  · simpa only [WordConfig.mapRegisters,hi.extend_apply] using hpost.2.2.2.2.2.1
  · simpa only [WordConfig.mapRegisters,hi.extend_apply] using hpost.2.2.2.2.2.2
  · intro j hj
    exact Function.extend_apply' final.registers r j hj

end QuartetApprox.AnchorCandidateMachine
