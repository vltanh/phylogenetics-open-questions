module
public import QuartetApprox.TreeWordPredictOrder
@[expose] public section
namespace QuartetApprox.TreeWordPredictQuery
open WordProgram TreeWordScoreGuard
open TreeWordRelabel (unary)
set_option maxRecDepth 6000
set_option synthInstance.maxSize 20000

def rows : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![1,0,2],![1,2,0]]
def inverseRows : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![1,0,2],![2,0,1]]
def perm (whereX : Fin 3) (i : Fin 32) : Fin 32 :=
  if i=12 then TreeWordProfileMatch.targetSlots (rows whereX 0)
  else if i=13 then TreeWordProfileMatch.targetSlots (rows whereX 1)
  else if i=14 then TreeWordProfileMatch.targetSlots (rows whereX 2) else i
def inverse (whereX : Fin 3) (i : Fin 32) : Fin 32 :=
  if i=12 then TreeWordProfileMatch.targetSlots (inverseRows whereX 0)
  else if i=13 then TreeWordProfileMatch.targetSlots (inverseRows whereX 1)
  else if i=14 then TreeWordProfileMatch.targetSlots (inverseRows whereX 2) else i
theorem perm_injective (whereX : Fin 3) : Function.Injective (perm whereX) := by fin_cases whereX <;> decide
theorem perm_inverse (whereX : Fin 3) (i : Fin 32) : perm whereX (inverse whereX i)=i := by
  fin_cases whereX <;> fin_cases i <;> decide
theorem perm_writes (whereX : Fin 3) (i : Fin 32) :
    perm whereX i∈TreeWordProfileLookup.writes ↔ i∈TreeWordProfileLookup.writes := by
  fin_cases whereX <;> fin_cases i <;> decide
theorem perm_target (whereX : Fin 3) (i : Fin 3) :
    perm whereX (TreeWordProfileMatch.targetSlots i)=TreeWordProfileMatch.targetSlots (rows whereX i) := by
  fin_cases i <;> simp [perm,TreeWordProfileMatch.targetSlots]
theorem row_values (whereX : Fin 3) (x a b : Nat) (i : Fin 3) :
    ![x,a,b] (rows whereX i)=TreeWordPredictOrder.values whereX x a b i := by
  fin_cases whereX <;> fin_cases i <;> rfl

def lookup (whereX : Fin 3) := TreeWordProfileLookup.program.mapRegisters (perm whereX)
def program := branch TreeWordPredictOrder.program (fun q => lookup (TreeWordRouteProgram.decoded q))
def clock (S : Nat) := 800*(S+1)^4

theorem ordered_lookup_runs (n S x a b : Nat) (hx : x<n) (ha : a<n) (hb : b<n)
    (hab : a<b) (hxa : x≠a) (hxb : x≠b) (nS : n ≤ S) (data : Profile) (r : Registers)
    (input : r 18=inputCode 3 n data)
    (saved : ∀ i,r (TreeWordProfileMatch.targetSlots i)=unary (![x,a,b] i))
    (small : StreamSmall S (18 : Fin 32) 20 r) (oldAcc : (r 20).length ≤ S) :
    (lookup (TreeWordPredictOrder.position x a b)).Runs (TreeWordProfileLookup.clock S) r
      (fun final => StreamFrame TreeWordProfileLookup.writes final r ∧
        StreamSmall S (18 : Fin 32) 20 final ∧ final 20=[] ∧
        final 18=tagBits (data ([x,a,b].mergeSort (·≤·)))) := by
  let p := TreeWordPredictOrder.position x a b
  let values := TreeWordPredictOrder.values p x a b
  have hsaved (i : Fin 3) : r (perm p (TreeWordProfileMatch.targetSlots i))=unary (values i) := by
    rw [perm_target]
    change r (TreeWordProfileMatch.targetSlots (rows p i))=unary (TreeWordPredictOrder.values p x a b i)
    rw [← row_values]
    exact saved (rows p i)
  have hsmall : StreamSmall S (18 : Fin 32) 20 (fun i => r (perm p i)) := by
    intro i hi18 hi20
    have h18 : perm p i≠18 := fun he => hi18 (perm_injective p he)
    have h20 : perm p i≠20 := fun he => hi20 (perm_injective p he)
    exact small _ h18 h20
  have bound := TreeWordPredictOrder.values_bound p x a b n hx ha hb
  have hstrict := TreeWordPredictOrder.values_strict x a b hab hxa hxb
  have hvalues : (![values 0,values 1,values 2] : Fin 3 → Nat)=values := by
    funext i
    fin_cases i <;> rfl
  have hr := TreeWordProfileLookup.lookup_runs_saved (perm p) (perm_injective p) n S
    (values 0) (values 1) (values 2) (bound 0) (bound 1) (bound 2) hstrict nS data r input
      (by simpa only [hvalues] using hsaved) hsmall oldAcc
  exact hr.post (by
    intro final hp
    refine ⟨?_,?_,hp.2.2.1,?_⟩
    · intro j hj
      have hnot : inverse p j∉TreeWordProfileLookup.writes := by
        intro hm
        have h := (perm_writes p (inverse p j)).mpr hm
        rw [perm_inverse] at h
        exact hj h
      have hf := hp.1 (inverse p j) hnot
      simpa only [perm_inverse] using hf
    · intro j h18 h20
      have h18' : inverse p j≠18 := by
        intro he
        have h := perm_inverse p j
        rw [he] at h
        exact h18 h.symm
      have h20' : inverse p j≠20 := by
        intro he
        have h := perm_inverse p j
        rw [he] at h
        exact h20 h.symm
      have hs := hp.2.1 (inverse p j) h18' h20'
      simpa only [perm_inverse] using hs
    · have he := hp.2.2.2.1
      have hquery : [values 0,values 1,values 2]=[x,a,b].mergeSort (·≤·) :=
        TreeWordPredictOrder.query_eq_sort x a b hab hxa hxb
      simpa only [hquery,show perm p 18=(18 : Fin 32) from rfl] using he)

/-- The source prediction query is evaluated by actual comparisons,
finite target-register permutation and the proved literal profile scan. -/
theorem query_runs (n S x a b : Nat) (hx : x<n) (ha : a<n) (hb : b<n)
    (hab : a<b) (hxa : x≠a) (hxb : x≠b) (nS : n ≤ S) (data : Profile) (r : Registers)
    (input : r 18=inputCode 3 n data)
    (saved : ∀ i,r (TreeWordProfileMatch.targetSlots i)=unary (![x,a,b] i))
    (small : StreamSmall S (18 : Fin 32) 20 r) (oldAcc : (r 20).length ≤ S) :
    program.Runs (clock S) r (fun final => StreamFrame TreeWordProfileLookup.writes final r ∧
      StreamSmall S (18 : Fin 32) 20 final ∧ final 20=[] ∧
      final 18=tagBits (data ([x,a,b].mergeSort (·≤·)))) := by
  have env : TreeWordPredictOrder.Environment S x a b r :=
    ⟨saved 0,saved 1,saved 2,(Nat.le_of_lt hx).trans nS,(Nat.le_of_lt ha).trans nS,(Nat.le_of_lt hb).trans nS⟩
  have hg : Good S r r := ⟨by intro j _ _ _; rfl,
    small 29 (by decide) (by decide),small 30 (by decide) (by decide),small 31 (by decide) (by decide)⟩
  obtain ⟨middle,he,hpost⟩ := TreeWordPredictOrder.eval_order S x a b r r env hg oldAcc
  have hmSmall := TreeWordScoreLoops.result_small S r middle (r 18) [] small hpost
  have hmInput : middle 18=inputCode 3 n data := by
    have h := hpost.1 18 (by decide) (by decide) (by decide)
    simpa [withIO,input] using h
  have hmSaved (i : Fin 3) : middle (TreeWordProfileMatch.targetSlots i)=unary (![x,a,b] i) := by
    have hslot : (TreeWordProfileMatch.targetSlots i).val<18 := by fin_cases i <;> decide
    have h := hpost.1 (TreeWordProfileMatch.targetSlots i)
      (by intro heq; rw [heq] at hslot; norm_num at hslot)
      (by intro heq; rw [heq] at hslot; norm_num at hslot)
      (by intro heq; rw [heq] at hslot; norm_num at hslot)
    fin_cases i <;> simpa [TreeWordProfileMatch.targetSlots,withIO] using h.trans (saved _)
  have hmOld : (middle 20).length ≤ S := by
    have h := hpost.1 20 (by decide) (by decide) (by decide)
    simp [withIO] at h
    simp [h]
  have hmFrame : StreamFrame TreeWordProfileLookup.writes middle r := by
    intro j hj
    have h18 : j≠18 := by intro h; subst j; exact hj (by decide)
    have h20 : j≠20 := by intro h; subst j; exact hj (by decide)
    have h29 : j≠29 := by intro h; subst j; exact hj (by decide)
    have h30 : j≠30 := by intro h; subst j; exact hj (by decide)
    have h31 : j≠31 := by intro h; subst j; exact hj (by decide)
    simpa only [withIO,Function.update_of_ne h18,Function.update_of_ne h20] using hpost.1 j h29 h30 h31
  have hl := ordered_lookup_runs n S x a b hx ha hb hab hxa hxb nS data middle hmInput hmSaved hmSmall hmOld
  have hr := runs_branch TreeWordPredictOrder.program (fun q => lookup (TreeWordRouteProgram.decoded q))
    (70*(S+1)) (TreeWordProfileLookup.clock S) r
      ⟨.second (.done (TreeWordPredictOrder.position x a b)),middle⟩ _ he hl
  exact (hr.mono (by dsimp only [clock,TreeWordProfileLookup.clock]; nlinarith [Nat.zero_le (S^2),Nat.zero_le (S^3),Nat.zero_le (S^4)])).post (by
    intro final hp
    refine ⟨?_,hp.2.1,hp.2.2.1,hp.2.2.2⟩
    intro j hj
    exact (hp.1 j hj).trans (hmFrame j hj))

theorem program_finite : Finite (Control program) := by infer_instance

end QuartetApprox.TreeWordPredictQuery
