import PathCubics.FullWords

/-! The actual word-monomial bridge.  The zero-reverse assumption below is a
coordinate of the genuine full-word transition map; no support restriction is
assumed.  Normalization derives that restriction from nonnegativity. -/
namespace PathCubics

-- BEGIN WORD-FIBRE DEFINITIONS
/-- Expand the two constant multiplicities and all one-transition
multiplicities into exponents on the original binary words. -/
noncomputable def expandMono {L : ℕ} (u : Mono L) : Word L →₀ ℕ :=
  Finsupp.single (atomIntoWord L (.inl 0)) u.flat0 +
  Finsupp.single (atomIntoWord L (.inl 1)) u.flat1 +
  u.steps.mapDomain (fun i => atomIntoWord L (.inr (0,i)))

/-- An actual cubic word monomial of the full transition multidegree
`(L+s,0,2,2L-2-s)`, with all four original transition counts retained. -/
def WordInFibre (L s : ℕ) (u : Word L →₀ ℕ) : Prop :=
  u.degree = 3 ∧ wordColumnMap L u = ![L+s,0,2,2*L-2-s]
-- END WORD-FIBRE DEFINITIONS

@[simp] theorem wordColumnMap_single_n {L : ℕ} (w : Word L) (a : ℕ) :
    wordColumnMap L (Finsupp.single w a) = a • wordColumn w := by
  simp only [wordColumnMap, Finsupp.liftAddHom_apply_single] <;> rfl

private theorem wordColumnMap_single_apply {L : ℕ} (w : Word L) (a : ℕ) (r : Fin 4) :
    wordColumnMap L (Finsupp.single w a) r = a * wordColumn w r := by
  rw [wordColumnMap_single_n]
  change a • wordColumn w r = _
  exact nsmul_eq_mul _ _

/-- Each position between consecutive symbols contributes to exactly one
of the four transition counters. -/
theorem transition_count_sum (w : List Bool) :
    countTransition false false w + countTransition false true w +
      countTransition true false w + countTransition true true w = w.length-1 := by
  induction w with
  | nil => simp [countTransition]
  | cons a w ih =>
    cases w with
    | nil => simp [countTransition]
    | cons b w =>
      cases a <;> cases b <;> simp [countTransition] at ih ⊢ <;> omega

theorem wordColumn_sum {L : ℕ} (w : Word L) :
    wordColumn w 0 + wordColumn w 1 + wordColumn w 2 + wordColumn w 3 = L := by
  have h := transition_count_sum w.1
  simpa [wordColumn,w.2] using h

/-- The degree of a full-word monomial is determined by its transition sum. -/
theorem wordColumnMap_sum {L : ℕ} (u : Word L →₀ ℕ) :
    wordColumnMap L u 0 + wordColumnMap L u 1 +
      wordColumnMap L u 2 + wordColumnMap L u 3 = L*u.degree := by
  classical
  induction u using Finsupp.induction with
  | zero => simp
  | single_add w a u hw ha ih =>
    have hc := congrArg (fun x : ℕ => a*x) (wordColumn_sum w)
    simp only [map_add, Pi.add_apply, wordColumnMap_single_apply, Finsupp.degree_single]
    nlinarith

/-- No extra cubic-degree hypothesis is needed on the stated parameter range. -/
theorem wordInFibre_iff_columns {L s : ℕ} (hL : 2 ≤ L) (hs : s ≤ L-2)
    (u : Word L →₀ ℕ) :
    WordInFibre L s u ↔ wordColumnMap L u = ![L+s,0,2,2*L-2-s] := by
  constructor
  · exact fun h => h.2
  · intro hc
    refine ⟨?_,hc⟩
    have hsum := wordColumnMap_sum u
    rw [hc] at hsum
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.cons_val_three] at hsum
    have harith : L+s+0+2+(2*L-2-s) = L*3 := by omega
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < L)
    exact hsum.symm.trans harith

theorem expandMono_add {L : ℕ} (u v : Mono L) :
    expandMono (u+v) = expandMono u + expandMono v := by
  change Finsupp.single _ (u.flat0+v.flat0) +
      Finsupp.single _ (u.flat1+v.flat1) +
      (u.steps+v.steps).mapDomain _ = _
  simp only [Finsupp.single_add,Finsupp.mapDomain_add,expandMono]
  abel

theorem monoDegree_add {L : ℕ} (u v : Mono L) :
    monoDegree (u+v) = monoDegree u + monoDegree v := by
  change (u.flat0+v.flat0) + (u.flat1+v.flat1) +
    (u.steps+v.steps).degree = _
  simp only [map_add,monoDegree]
  omega

theorem zeroLoops_add {L : ℕ} (u v : Mono L) :
    zeroLoops (u+v) = zeroLoops u + zeroLoops v := by
  change L*(u.flat0+v.flat0) + weight L (u.steps+v.steps) = _
  simp only [map_add,zeroLoops]
  ring

/-- Normalize a single actual word, including its arbitrary multiplicity. -/
theorem single_word_expands {L : ℕ} (w : Word L) (a : ℕ)
    (hup : countTransition false true w.1 = 0) :
    ∃ v : Mono L, expandMono v = Finsupp.single w a ∧
      monoDegree v = a ∧ v.steps.degree = a * wordColumn w 2 ∧
      zeroLoops v = a * wordColumn w 0 := by
  classical
  rcases no_up_word_classification L w.1 w.2 hup with h | h | ⟨i,h⟩
  · have hw : w = atomIntoWord L (.inl 0) := by
      apply Subtype.ext
      simpa [atomIntoWord,atomWord] using h
    subst w
    refine ⟨(a,0,0),?_,?_,?_,?_⟩ <;>
      simp [expandMono,monoDegree,zeroLoops,wordColumn,atomIntoWord,
        atomWord,flatWord,count_replicate,Nat.mul_comm]
  · have hw : w = atomIntoWord L (.inl 1) := by
      apply Subtype.ext
      simpa [atomIntoWord,atomWord] using h
    subst w
    refine ⟨(0,a,0),?_,?_,?_,?_⟩ <;>
      simp [expandMono,monoDegree,zeroLoops,wordColumn,atomIntoWord,
        atomWord,flatWord,count_replicate,Nat.mul_comm]
  · have hw : w = atomIntoWord L (.inr (0,i)) := by
      apply Subtype.ext
      simpa [atomIntoWord,atomWord] using h
    subst w
    have hc := stepWord_counts L i
    refine ⟨(0,0,Finsupp.single i a),?_,?_,?_,?_⟩ <;>
      simp [expandMono,monoDegree,zeroLoops,wordColumn,atomIntoWord,atomWord,
        hc.1,hc.2.1,hc.2.2.1,hc.2.2.2]

/-- Every nonnegative full-word exponent vector with zero reverse-transition
count is actually an expansion. Its degree and relevant transition counts are
preserved; this is the aggregation step from words to the finite fibre model. -/
theorem zero_up_monomial_expands {L : ℕ} (u : Word L →₀ ℕ)
    (hup : wordColumnMap L u 1 = 0) :
    ∃ v : Mono L, expandMono v = u ∧ monoDegree v = u.degree ∧
      v.steps.degree = wordColumnMap L u 2 ∧
      zeroLoops v = wordColumnMap L u 0 := by
  classical
  revert hup
  induction u using Finsupp.induction with
  | zero =>
    intro _
    refine ⟨(0,0,0),?_,?_,?_,?_⟩ <;>
      simp [expandMono,monoDegree,zeroLoops]
  | single_add w a u hw ha ih =>
    intro hup
    have hsplit : a * wordColumn w 1 + wordColumnMap L u 1 = 0 := by
      simpa only [map_add, Pi.add_apply, wordColumnMap_single_apply] using hup
    have hu : wordColumnMap L u 1 = 0 := (Nat.add_eq_zero_iff.mp hsplit).2
    by_cases haz : a = 0
    · simpa [haz] using ih hu
    have hz : wordColumn w 1 = 0 :=
      (Nat.mul_eq_zero.mp (Nat.add_eq_zero_iff.mp hsplit).1).resolve_left haz
    have hwup : countTransition false true w.1 = 0 := by
      simpa [wordColumn] using hz
    obtain ⟨v,hv,hd,ht,hzv⟩ := ih hu
    obtain ⟨c,hc,hcd,hct,hcz⟩ := single_word_expands w a hwup
    refine ⟨c+v,?_,?_,?_,?_⟩
    · rw [expandMono_add,hc,hv]
    · rw [monoDegree_add,hcd,hd,map_add,Finsupp.degree_single]
    · change (c.steps+v.steps).degree = _
      rw [map_add,hct,ht]
      simp only [map_add, Pi.add_apply, wordColumnMap_single_apply]
    · rw [zeroLoops_add,hcz,hzv]
      simp only [map_add, Pi.add_apply, wordColumnMap_single_apply]

/-- Actual full-word cubic monomials, with no advance restriction on their
variables, have exactly the previously described two kinds of normal form. -/
theorem word_fibre_normal_form {L s : ℕ} (u : Word L →₀ ℕ)
    (hu : WordInFibre L s u) :
    (∃ p : Pair L s, u = expandMono (leftMono p)) ∨
    (∃ p : Pair L (L+s), u = expandMono (rightMono p)) := by
  obtain ⟨hd,hcol⟩ := hu
  have hr : wordColumnMap L u 1 = 0 := by
    simpa using congrArg (fun c : Fin 4 → ℕ => c 1) hcol
  have ht : wordColumnMap L u 2 = 2 := by
    simpa using congrArg (fun c : Fin 4 → ℕ => c 2) hcol
  have hz : wordColumnMap L u 0 = L+s := by
    simpa using congrArg (fun c : Fin 4 → ℕ => c 0) hcol
  obtain ⟨v,hv,hvd,hvt,hvz⟩ := zero_up_monomial_expands u hr
  have hf : InFibre L s v := ⟨hvd.trans hd,hvt.trans ht,hvz.trans hz⟩
  rcases fibre_normal_form v hf with ⟨p,hp⟩ | ⟨p,hp⟩
  · exact Or.inl ⟨p,by rw [← hv,hp]⟩
  · exact Or.inr ⟨p,by rw [← hv,hp]⟩

theorem downWord_injective (L : ℕ) :
    Function.Injective (fun i : Fin L => atomIntoWord L (.inr (0,i))) := by
  intro i j h
  apply stepWord_injective L
  simpa [atomIntoWord,atomWord] using congrArg Subtype.val h

theorem downWord_not_flat (L : ℕ) (i : Fin L) (b : Fin 2) :
    atomIntoWord L (.inr (0,i)) ≠ atomIntoWord L (.inl b) := by
  intro h
  apply stepWord_not_flat L i (decide (b.val = 1))
  simpa [atomIntoWord,atomWord] using congrArg Subtype.val h

theorem flatWords_ne (L : ℕ) :
    atomIntoWord L (.inl 0) ≠ atomIntoWord L (.inl 1) := by
  intro h
  have hh := congrArg (fun w : Word L => w.1.head?) h
  simp [atomIntoWord,atomWord,flatWord,List.replicate_succ] at hh

@[simp] theorem expandMono_flat0 {L : ℕ} (u : Mono L) :
    expandMono u (atomIntoWord L (.inl 0)) = u.flat0 := by
  classical
  have hr : atomIntoWord L (.inl 0) ∉
      Set.range (fun i : Fin L => atomIntoWord L (.inr (0,i))) := by
    rintro ⟨i,hi⟩
    exact downWord_not_flat L i 0 hi
  simp only [expandMono,Finsupp.add_apply]
  rw [Finsupp.mapDomain_of_notMem_range u.steps _ hr]
  simp [Finsupp.single_apply,flatWords_ne L,(flatWords_ne L).symm]

@[simp] theorem expandMono_flat1 {L : ℕ} (u : Mono L) :
    expandMono u (atomIntoWord L (.inl 1)) = u.flat1 := by
  classical
  have hr : atomIntoWord L (.inl 1) ∉
      Set.range (fun i : Fin L => atomIntoWord L (.inr (0,i))) := by
    rintro ⟨i,hi⟩
    exact downWord_not_flat L i 1 hi
  simp only [expandMono,Finsupp.add_apply]
  rw [Finsupp.mapDomain_of_notMem_range u.steps _ hr]
  simp [Finsupp.single_apply,flatWords_ne L,(flatWords_ne L).symm]

@[simp] theorem expandMono_step {L : ℕ} (u : Mono L) (i : Fin L) :
    expandMono u (atomIntoWord L (.inr (0,i))) = u.steps i := by
  classical
  simp only [expandMono,Finsupp.add_apply]
  rw [Finsupp.mapDomain_apply_of_injective (downWord_injective L)]
  simp [Finsupp.single_apply,downWord_not_flat L i 0,downWord_not_flat L i 1,
    (downWord_not_flat L i 0).symm,(downWord_not_flat L i 1).symm]

/-- The actual-word expansion introduces no extra identifications. -/
theorem expandMono_injective (L : ℕ) : Function.Injective (@expandMono L) := by
  intro u v h
  apply Prod.ext
  · simpa using congrArg (fun f => f (atomIntoWord L (.inl 0))) h
  · apply Prod.ext
    · simpa using congrArg (fun f => f (atomIntoWord L (.inl 1))) h
    · ext i
      simpa using congrArg (fun f => f (atomIntoWord L (.inr (0,i)))) h

/-- Sharing an actual word variable is exactly the finite model's relation. -/
theorem expandMono_shares_iff {L : ℕ} (u v : Mono L) :
    (∃ w : Word L, 0 < expandMono u w ∧ 0 < expandMono v w) ↔
      SharesVariable u v := by
  classical
  constructor
  · rintro ⟨w,hu,hv⟩
    by_cases h₀ : w = atomIntoWord L (.inl 0)
    · subst w
      exact Or.inl ⟨by simpa using hu,by simpa using hv⟩
    by_cases h₁ : w = atomIntoWord L (.inl 1)
    · subst w
      exact Or.inr (Or.inl ⟨by simpa using hu,by simpa using hv⟩)
    have hm : 0 < u.steps.mapDomain
        (fun i => atomIntoWord L (.inr (0,i))) w := by
      simpa [expandMono,Finsupp.single_apply,h₀,Ne.symm h₀,h₁,Ne.symm h₁] using hu
    obtain ⟨i,hi⟩ := Finsupp.mem_range_of_mapDomain_ne_zero (Nat.ne_of_gt hm)
    subst w
    exact Or.inr (Or.inr ⟨i,by simpa using hu,by simpa using hv⟩)
  · rintro (h | h | ⟨i,hi,hj⟩)
    · exact ⟨atomIntoWord L (.inl 0),by simpa using h.1,by simpa using h.2⟩
    · exact ⟨atomIntoWord L (.inl 1),by simpa using h.1,by simpa using h.2⟩
    · exact ⟨atomIntoWord L (.inr (0,i)),by simpa using hi,by simpa using hj⟩

/-- Each finite-model vertex is genuinely in the original-word cubic fibre. -/
theorem expanded_vertex_in_fibre {L s : ℕ} (v : Vertex L s) :
    WordInFibre L s (expandMono (asMono v)) := by
  classical
  cases v with
  | inl p =>
    have hi := stepWord_counts L p.1.1
    have hj := stepWord_counts L p.1.2
    have hp := p.2.2
    have hiLt := p.1.1.isLt
    have hjLt := p.1.2.isLt
    constructor
    · simp [expandMono,asMono,leftMono,map_add]
    · ext r
      fin_cases r <;>
        simp [expandMono,asMono,leftMono,Finsupp.mapDomain_add,map_add,wordColumnMap_single_n,
          wordColumn,atomIntoWord,atomWord,flatWord,count_replicate,
          hi.1,hi.2.1,hi.2.2.1,hi.2.2.2,hj.1,hj.2.1,hj.2.2.1,hj.2.2.2] <;>
        omega
  | inr p =>
    have hi := stepWord_counts L p.1.1
    have hj := stepWord_counts L p.1.2
    have hp := p.2.2
    have hiLt := p.1.1.isLt
    have hjLt := p.1.2.isLt
    constructor
    · simp [expandMono,asMono,rightMono,map_add]
    · ext r
      fin_cases r <;>
        simp [expandMono,asMono,rightMono,Finsupp.mapDomain_add,map_add,wordColumnMap_single_n,
          wordColumn,atomIntoWord,atomWord,flatWord,count_replicate,
          hi.1,hi.2.1,hi.2.2.1,hi.2.2.2,hj.1,hj.2.1,hj.2.2.1,hj.2.2.2] <;>
        omega

/-- The finite fibre is equivalent to the actual full-word cubic fibre. -/
noncomputable def wordFibreEquiv (L s : ℕ) :
    Vertex L s ≃ {u : Word L →₀ ℕ // WordInFibre L s u} :=
  Equiv.ofBijective
    (fun v => ⟨expandMono (asMono v),expanded_vertex_in_fibre v⟩) <| by
      constructor
      · intro u v h
        exact asMono_injective (expandMono_injective L (congrArg Subtype.val h))
      · intro u
        rcases word_fibre_normal_form u.1 u.2 with ⟨p,hp⟩ | ⟨p,hp⟩
        · exact ⟨.inl p,Subtype.ext hp.symm⟩
        · exact ⟨.inr p,Subtype.ext hp.symm⟩

end PathCubics
