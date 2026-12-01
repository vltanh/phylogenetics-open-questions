module
public import QuartetApprox.MachinePatch
@[expose] public noncomputable section
namespace QuartetApprox

/-- A fixed labeled chain witnesses that the feasible set is nonempty. -/
def machineChain : Nat → Tree Nat
  | 0 => .tip 0
  | n+1 => .fork (machineChain n) (.tip (n+1))

theorem machineChain_labels (n : Nat) : labels (machineChain n)=List.range (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [machineChain,labels,ih,List.range_succ]

theorem machineChain_valid (n : Nat) (hn : 0 < n) : onLabels n (machineChain (n-1)) := by
  unfold onLabels
  rw [machineChain_labels,show n-1+1=n by omega]

/-- Every finite disagreement objective attains an exact feasible minimum.
No algorithm is asserted by this existence lemma; bounded lookup implements
its finitely many selected outputs below. -/
theorem machine_exact_exists (arity n : Nat) (hn : 0 < n) (data : Profile) :
    ∃ t : Tree Nat, onLabels n t ∧ ∀ u : Tree Nat, onLabels n u →
      score arity n data t  ≤  score arity n data u := by
  classical
  let P : Nat → Prop := fun k => ∃ t : Tree Nat, onLabels n t ∧ score arity n data t=k
  have hp : ∃ k, P k := ⟨_,machineChain (n-1),machineChain_valid n hn,rfl⟩
  obtain ⟨t,ht,he⟩ := Nat.find_spec hp
  refine ⟨t,ht,?_⟩
  intro u hu
  rw [he]
  exact Nat.find_min' hp ⟨u,hu,rfl⟩

theorem unary_prefix_inj (n m : Nat) (u v : List Bool)
    (h : List.replicate n true++false::u=List.replicate m true++false::v) : n=m := by
  induction n generalizing m with
  | zero => cases m <;> simp_all [List.replicate_succ]
  | succ n ih =>
    cases m with
    | zero => simp [List.replicate_succ] at h
    | succ m =>
      have hh : List.replicate n true++false::u=List.replicate m true++false::v := by
        simpa [List.replicate_succ] using h
      exact congrArg Nat.succ (ih m hh)

theorem inputCode_n_inj (arity n m : Nat) (p q : Profile)
    (h : inputCode arity n p=inputCode arity m q) : n=m := by
  unfold inputCode at h
  apply unary_prefix_inj n m
  simpa only [List.append_assoc,List.singleton_append] using h

private theorem fin3_code_inj (a b : Fin 3)
    (h₁ : decide (a=1)=decide (b=1)) (h₂ : decide (a=2)=decide (b=2)) : a=b := by
  fin_cases a <;> fin_cases b <;> simp_all

theorem profile_code_inj (qs : List (List Nat)) (p q : Profile)
    (h : qs.flatMap (fun r => [decide (p r=1),decide (p r=2)])=
      qs.flatMap (fun r => [decide (q r=1),decide (q r=2)])) :
    ∀ r∈qs, p r=q r := by
  induction qs with
  | nil => simp
  | cons a as ih =>
    have hh : decide (p a=1)=decide (q a=1) ∧ decide (p a=2)=decide (q a=2) ∧
        as.flatMap (fun r => [decide (p r=1),decide (p r=2)])=
          as.flatMap (fun r => [decide (q r=1),decide (q r=2)]) := by
      simpa only [List.flatMap_cons,List.cons_append,List.nil_append,List.cons.injEq] using h
    obtain ⟨h₁,h₂,ht⟩ := hh
    intro r hr
    rcases List.mem_cons.mp hr with hr|hr
    · subst r; exact fin3_code_inj _ _ h₁ h₂
    · exact ih ht r hr

theorem inputCode_score_eq (arity n : Nat) (p q : Profile)
    (h : inputCode arity n p=inputCode arity n q) (t : Tree Nat) :
    score arity n p t=score arity n q t := by
  unfold inputCode at h
  have hh := List.append_inj_right h rfl
  have hpq := profile_code_inj (choose arity (List.range n)) p q hh
  unfold score
  congr 1
  apply List.filter_congr
  intro r hr
  rw [hpq r hr]

/-- A word has one exact answer valid for every profile that encodes it. -/
def ExactWordAnswer (arity : Nat) (word : List Bool) (t : Tree Nat) : Prop :=
  ∀ n : Nat, 0 < n → ∀ data : Profile, inputCode arity n data=word →
    onLabels n t ∧ ∀ u : Tree Nat, onLabels n u → score arity n data t ≤ score arity n data u

theorem exactWordAnswer_exists (arity : Nat) (word : List Bool) :
    ∃ t : Tree Nat, ExactWordAnswer arity word t := by
  classical
  by_cases h : ∃ n : Nat, 0 < n ∧ ∃ data : Profile, inputCode arity n data=word
  · obtain ⟨n,hn,p,hp⟩ := h
    obtain ⟨t,ht,he⟩ := machine_exact_exists arity n hn p
    refine ⟨t,?_⟩
    intro m hm q hq
    have hnm := inputCode_n_inj arity n m p q (hp.trans hq.symm)
    subst m
    refine ⟨ht,?_⟩
    intro u hu
    rw [← inputCode_score_eq arity n p q (hp.trans hq.symm) t,
      ← inputCode_score_eq arity n p q (hp.trans hq.symm) u]
    exact he u hu
  · refine ⟨.tip 0,?_⟩
    intro n hn data he
    exact False.elim (h ⟨n,hn,data,he⟩)

def exactWordTree (arity : Nat) (word : List Bool) : Tree Nat :=
  Classical.choose (exactWordAnswer_exists arity word)

theorem exactWordTree_spec (arity : Nat) (word : List Bool) :
    ExactWordAnswer arity word (exactWordTree arity word) :=
  Classical.choose_spec (exactWordAnswer_exists arity word)

/-- The two-bit tag encoding has data-independent length. -/
theorem inputCode_length_eq (arity n : Nat) (p q : Profile) :
    (inputCode arity n p).length=(inputCode arity n q).length := by
  simp [inputCode,List.length_flatMap]

def smallInputBound (arity K : Nat) : Nat :=
  ∑ n∈Finset.range K, (inputCode arity n (fun _ => 0)).length

theorem inputCode_length_le_small (arity K n : Nat) (hn : n<K) (data : Profile) :
    (inputCode arity n data).length ≤ smallInputBound arity K := by
  rw [inputCode_length_eq arity n data (fun _ => 0)]
  unfold smallInputBound
  exact Finset.single_le_sum (f := fun i => (inputCode arity i (fun _ => 0)).length) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hn)

def exactOutputBound (arity N : Nat) : Nat :=
  ∑ w : BoundedWord N, (outputCode (exactWordTree arity w.val)).length

def exactWordTable (arity N : Nat) (word : BoundedWord N) :
    BoundedWord (exactOutputBound arity N) :=
  ⟨outputCode (exactWordTree arity word.val),
    by
      unfold exactOutputBound
      exact Finset.single_le_sum (f := fun w : BoundedWord N => (outputCode (exactWordTree arity w.val)).length) (fun _ _ => Nat.zero_le _) (Finset.mem_univ word)⟩

/-- Finite exceptions can be repaired by an actual finite-control tape
machine. Long inputs run the original machine with constant overhead; short
inputs use a fixed finite table of exact feasible minimizers. -/
theorem polyApprox_of_eventually (arity : Nat) (factor : Nat → ℚ)
    (hfactor : ∀ n,1 ≤ factor n) (K : Nat) (M : Machine) (C d : Nat)
    (hM : ∀ n : Nat, K ≤ n → 0 < n → ∀ data : Profile,
      ∃ t : Tree Nat, onLabels n t ∧
        executes M (inputCode arity n data) (outputCode t)
          (C*((inputCode arity n data).length+1)^d) ∧
        ∀ u : Tree Nat,onLabels n u →
          (score arity n data t : ℚ) ≤ factor n*score arity n data u) :
    polyApprox arity factor := by
  classical
  let N := smallInputBound arity K
  let L := exactOutputBound arity N
  let f : BoundedWord N → BoundedWord L := exactWordTable arity N
  let P := patchControl M N L f
  let D := N+2*L+2+2*N+C
  refine ⟨P.compile,D,d,?_⟩
  intro n hn data
  let input := inputCode arity n data
  have hpow : 1 ≤ (input.length+1)^d := Nat.one_le_pow d _ (by omega)
  by_cases hsmall : input.length ≤ N
  · let word : BoundedWord N := ⟨input,hsmall⟩
    let t := exactWordTree arity input
    obtain ⟨ht,hbest⟩ := exactWordTree_spec arity input n hn data rfl
    have he := patchControl.small_executes M N L f word
    have hbudget : input.length+2*(f word).val.length+2 ≤ D*(input.length+1)^d := by
      have ho := (f word).property
      have hD : N+2*L+2 ≤ D := by dsimp [D]; omega
      have hD' : D ≤ D*(input.length+1)^d := by nlinarith
      omega
    refine ⟨t,ht,executes_mono _ _ _ _ _ hbudget he,?_⟩
    intro u hu
    have hs : (score arity n data t : ℚ) ≤ score arity n data u := by
      exact_mod_cast hbest u hu
    exact hs.trans (le_mul_of_one_le_left (by positivity) (hfactor n))
  · have hlarge : N < input.length := by omega
    have hK : K ≤ n := by
      by_contra! hh
      exact hsmall (inputCode_length_le_small arity K n hh data)
    obtain ⟨t,ht,he,hb⟩ := hM n hK hn data
    have hp := patchControl.large_executes M N L f input (outputCode t) hlarge
      (C*(input.length+1)^d) he
    have hbudget : 2*N+C*(input.length+1)^d ≤ D*(input.length+1)^d := by
      have hconst : 2*N ≤ 2*N*(input.length+1)^d := by nlinarith
      have hD : 2*N+C ≤ D := by dsimp [D]; omega
      nlinarith
    exact ⟨t,ht,executes_mono _ _ _ _ _ hbudget hp,hb⟩

/-- Relaxing a factor eventually suffices: the remaining finite inputs are
handled by the proved bounded-table machine, not by an assumed algorithm. -/
theorem polyApprox_eventually_mono (arity : Nat) (f g : Nat → ℚ)
    (hg : ∀ n,1 ≤ g n) (K : Nat) (hfg : ∀ n,K ≤ n → f n ≤ g n)
    (h : polyApprox arity f) : polyApprox arity g := by
  obtain ⟨M,C,d,hM⟩ := h
  apply polyApprox_of_eventually arity g hg K M C d
  intro n hK hn data
  obtain ⟨t,ht,he,hb⟩ := hM n hn data
  refine ⟨t,ht,he,?_⟩
  intro u hu
  exact (hb u hu).trans (mul_le_mul_of_nonneg_right (hfg n hK) (by positivity))

end QuartetApprox
