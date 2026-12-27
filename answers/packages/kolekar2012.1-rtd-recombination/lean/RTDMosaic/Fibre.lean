import RTDMosaic.Histograms

namespace RTDMosaic

/-- The three bags record the full run multiset and the runs remaining after
    deleting each boundary run. For nonempty lists they determine both endpoints. -/

theorem same_data_formulas (L k : ℕ) (as bs : List ℕ) (hd : SameRunData as bs) :
    formulaA L k as = formulaA L k bs ∧ formulaC L k as = formulaC L k bs ∧
    formulaCA L k as = formulaCA L k bs ∧ formulaAC L k as = formulaAC L k bs := by
  obtain ⟨hb,ht,hl⟩ := hd
  have hp : as.Perm bs := Quotient.exact hb
  have hs : (as.map fun a => a/k-1).sum = (bs.map fun a => a/k-1).sum :=
    (hp.map _).sum_eq
  have hm (f : ℕ→ℕ) : (as.map f : Multiset ℕ)=(bs.map f : Multiset ℕ) :=
    congrArg (Multiset.map f) hb
  have hmt (f : ℕ→ℕ) : (as.tail.map f : Multiset ℕ)=(bs.tail.map f : Multiset ℕ) :=
    congrArg (Multiset.map f) ht
  have hml (f : ℕ→ℕ) : (as.dropLast.map f : Multiset ℕ)=(bs.dropLast.map f : Multiset ℕ) :=
    congrArg (Multiset.map f) hl
  simp only [formulaA, formulaC, formulaCA, formulaAC, hs, hp.length_eq, hm, hmt, hml, and_self]

theorem same_data_short_equal (K L : ℕ) (as bs : List ℕ)
    (hL : K ≤ L) (ha : ∀ a∈as,K ≤ a) (hb : ∀ b∈bs,K ≤ b)
    (hd : SameRunData as bs) : ShortEqual K (train L as) (train L bs) := by
  intro w hwK
  by_cases hw : w=[]
  · subst w; simp [returnHistogram, literalReturns]
  have hk : 0<w.length := List.length_pos_iff.mpr hw
  have hL' : w.length ≤ L := le_trans hwK hL
  have ha' : ∀ a∈as,w.length ≤ a := fun a ha₁ => le_trans hwK (ha a ha₁)
  have hb' : ∀ b∈bs,w.length ≤ b := fun b hb₁ => le_trans hwK (hb b hb₁)
  by_cases hs : simpleWord w
  · obtain ⟨u,v,hshape⟩ := hs
    rcases hshape with hshape|hshape
    · subst w
      cases u with
      | zero =>
          simp only [List.replicate_zero, List.nil_append, List.length_replicate] at *
          rw [histogram_c L v as hk hL' ha', histogram_c L v bs hk hL' hb']
          exact (same_data_formulas L v as bs hd).2.1
      | succ u =>
          cases v with
          | zero =>
              simp only [List.replicate_zero, List.append_nil, List.length_replicate] at *
              rw [histogram_a L (u+1) as (by omega) hL' ha',
                histogram_a L (u+1) bs (by omega) hL' hb']
              exact (same_data_formulas L (u+1) as bs hd).1
          | succ v =>
              simp only [List.length_append, List.length_replicate] at *
              rw [histogram_ac L (u+1) (v+1) as (by omega) (by omega) hL' ha',
                histogram_ac L (u+1) (v+1) bs (by omega) (by omega) hL' hb']
              exact (same_data_formulas L ((u+1)+(v+1)) as bs hd).2.2.2
    · subst w
      cases u with
      | zero =>
          simp only [List.replicate_zero, List.nil_append, List.length_replicate] at *
          rw [histogram_a L v as hk hL' ha', histogram_a L v bs hk hL' hb']
          exact (same_data_formulas L v as bs hd).1
      | succ u =>
          cases v with
          | zero =>
              simp only [List.replicate_zero, List.append_nil, List.length_replicate] at *
              rw [histogram_c L (u+1) as (by omega) hL' ha',
                histogram_c L (u+1) bs (by omega) hL' hb']
              exact (same_data_formulas L (u+1) as bs hd).2.1
          | succ v =>
              simp only [List.length_append, List.length_replicate] at *
              rw [histogram_ca L (u+1) (v+1) as (by omega) (by omega) hL' ha',
                histogram_ca L (u+1) (v+1) bs (by omega) (by omega) hL' hb']
              exact (same_data_formulas L ((u+1)+(v+1)) as bs hd).2.2.1
  · rw [histogram_other L as w hw hL' ha' hs,
      histogram_other L bs w hw hL' hb' hs]

theorem positive_filter_formulaC_one (L : ℕ) (as : List ℕ)
    (ha : ∀ a∈as,0<a) : (formulaC L 1 as).filter (fun a => 0<a) = (as : Multiset ℕ) := by
  simp only [formulaC, Nat.div_one, Nat.mod_one, Nat.add_zero, List.map_id,
    Multiset.filter_add]
  have hf (n : ℕ) : (Multiset.replicate n 0).filter (fun a : ℕ => 0 < a) = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [Multiset.replicate_succ, ih]
  rw [hf, zero_add, show (as.map (fun a => a)) = as from List.map_id _]
  apply Multiset.filter_eq_self.mpr
  simpa using ha

/-- Exact fibre characterization for a fixed separator length. The implication
    from observations to data uses only the words C, CA and AC. -/
theorem short_profile_fibre (K L : ℕ) (as bs : List ℕ)
    (hK : 2 ≤ K) (hL : K ≤ L) (ha : ∀ a∈as,K ≤ a) (hb : ∀ b∈bs,K ≤ b) :
    ShortEqual K (train L as) (train L bs) ↔ SameRunData as bs := by
  constructor
  · intro h
    have hC := h [Base.C] (by simp; omega)
    have hCA := h [Base.C,Base.A] (by simp; omega)
    have hAC := h [Base.A,Base.C] (by simp; omega)
    have h1L : 1 ≤ L := by omega
    have h1a : ∀ a∈as,1 ≤ a := by intro a h; have := ha a h; omega
    have h1b : ∀ b∈bs,1 ≤ b := by intro b h; have := hb b h; omega
    have h2L : 1+1 ≤ L := by omega
    have h2a : ∀ a∈as,1+1 ≤ a := by intro a h; have := ha a h; omega
    have h2b : ∀ b∈bs,1+1 ≤ b := by intro b h; have := hb b h; omega
    change returnHistogram (train L as) (List.replicate 1 Base.C) =
      returnHistogram (train L bs) (List.replicate 1 Base.C) at hC
    rw [histogram_c L 1 as (by omega) h1L h1a,
      histogram_c L 1 bs (by omega) h1L h1b] at hC
    have hbag := congrArg (Multiset.filter (fun a : ℕ => 0<a)) hC
    rw [positive_filter_formulaC_one L as h1a, positive_filter_formulaC_one L bs h1b] at hbag
    change returnHistogram (train L as) (List.replicate 1 Base.C ++ List.replicate 1 Base.A) =
      returnHistogram (train L bs) (List.replicate 1 Base.C ++ List.replicate 1 Base.A) at hCA
    change returnHistogram (train L as) (List.replicate 1 Base.A ++ List.replicate 1 Base.C) =
      returnHistogram (train L bs) (List.replicate 1 Base.A ++ List.replicate 1 Base.C) at hAC
    rw [histogram_ca L 1 1 as (by omega) (by omega) h2L h2a,
      histogram_ca L 1 1 bs (by omega) (by omega) h2L h2b] at hCA
    rw [histogram_ac L 1 1 as (by omega) (by omega) h2L h2a,
      histogram_ac L 1 1 bs (by omega) (by omega) h2L h2b] at hAC
    have hinj : Function.Injective (fun a : ℕ => a+L-(1+1)) := by
      intro a b hab; dsimp only at hab; omega
    exact ⟨hbag, Multiset.map_injective hinj hAC, Multiset.map_injective hinj hCA⟩
  · exact same_data_short_equal K L as bs hL ha hb

theorem short_equal_observe (K : ℕ) (s t : DNA) (h : ShortEqual K s t) :
    observe K s = observe K t := by
  funext k w
  apply h
  simp only [List.length_ofFn]
  omega

theorem dropLast_snoc (xs : List ℕ) (z : ℕ) : (xs ++ [z]).dropLast=xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      cases xs with
      | nil => rfl
      | cons y ys => simpa only [List.cons_append, List.dropLast_cons_cons]
          using congrArg (List.cons x) ih

theorem interior_permutation_data (first last : ℕ) (xs ys : List ℕ)
    (hp : xs.Perm ys) : SameRunData (first::(xs++[last])) (first::(ys++[last])) := by
  have ht := hp.append_right [last]
  have ha := ht.cons first
  refine ⟨Quotient.sound ha, Quotient.sound ht, ?_⟩
  change (((first::xs) ++ [last]).dropLast : Multiset ℕ) =
    (((first::ys) ++ [last]).dropLast : Multiset ℕ)
  rw [dropLast_snoc,dropLast_snoc]
  exact Quotient.sound (hp.cons first)

theorem witness_run_data (s t : ℕ) :
    SameRunData (pRuns s t) (rRuns s t) ∧ SameRunData (qRuns s t) (rRuns s t) := by
  have hcons (x : ℕ) (l : List ℕ) : (↑(x::l) : Multiset ℕ) = {x} + (l : Multiset ℕ) := by simp
  simp only [SameRunData, pRuns, qRuns, rRuns, List.tail_cons, List.dropLast_cons_cons,
    List.dropLast_singleton, hcons, Multiset.coe_nil]
  constructor <;> constructor
  all_goals first | ac_rfl | (constructor <;> ac_rfl)

/-- Arbitrary word bound and arbitrary genome lengths: these are literal DNA
    observations, not the closed histogram formulas used as definitions. -/
theorem arbitrary_bound_mosaic_profiles (K L s t : ℕ)
    (hL : K ≤ L) (hs : K ≤ s) (ht : K ≤ t) :
    ShortEqual K (train L (pRuns s t)) (train L (rRuns s t)) ∧
    ShortEqual K (train L (qRuns s t)) (train L (rRuns s t)) := by
  have hp : ∀ a∈pRuns s t,K ≤ a := by simp [pRuns]; omega
  have hq : ∀ a∈qRuns s t,K ≤ a := by simp [qRuns]; omega
  have hr : ∀ a∈rRuns s t,K ≤ a := by simp [rRuns]; omega
  exact ⟨same_data_short_equal K L _ _ hL hp hr (witness_run_data s t).1,
    same_data_short_equal K L _ _ hL hq hr (witness_run_data s t).2⟩

end RTDMosaic
