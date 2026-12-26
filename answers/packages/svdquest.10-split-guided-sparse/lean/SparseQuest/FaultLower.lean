module
public import SparseQuest.Design

@[expose] public noncomputable section
namespace SparseQuest
open Finset

section
variable {H Q B : Type*} {label : H → Q → B}
    {f g : H} {e r z : ℕ} {child : Option B → Plan H Q (Option B)} {q : Q}

private lemma truth (p : (Plan.ask q child).resilient label f e z) :
    (child (some (label f q))).resilient label f e z := by
  rw [Plan.resilient] at p
  exact p.1

private lemma spend (p : (Plan.ask q child).resilient label f e z)
    (he : 0 < e) (b : B) : (child (some b)).resilient label f (e-1) z := by
  rw [Plan.resilient] at p
  exact p.2.1 he b

private lemma erase_step (p : (Plan.ask q child).resilient label f e z)
    (hz : 0 < z) : (child none).resilient label f e (z-1) := by
  rw [Plan.resilient] at p
  exact p.2.2 hz

private lemma pair_cost (diff : g ≠ f) (d : ℕ) (p : Plan H Q (Option B)) (bd : p.budget d)
    (h : p.resilient label f e z) (h' : p.resilient label g r z) :
    r + 1 + e + z ≤ d := by
  induction d generalizing p e r z with
  | zero =>
    cases p with
    | guess u => exact (diff ((show u = g from h').symm.trans h)).elim
    | ask q child => simp [Plan.budget] at bd
  | succ d ih =>
    cases p with
    | guess u => exact (diff ((show u = g from h').symm.trans h)).elim
    | ask q child =>
      rw [Plan.budget] at bd
      by_cases hz : 0 < z
      · have := ih _ (bd _) (erase_step h hz) (erase_step h' hz)
        omega
      by_cases he : 0 < e
      · have := ih _ (bd _) (spend h he _) (truth h')
        omega
      by_cases hr : 0 < r
      · have := ih _ (bd _) (truth h) (spend h' hr _)
        omega
      omega

private lemma budget_cap {ι : Type*} [DecidableEq ι]
    (alt : ι → H) (diff : ∀ i, alt i ≠ f)
    (one : ∀ i j q, label (alt i) q ≠ label f q → label (alt j) q ≠ label f q → i = j)
    (I : Finset ι) (ne : I.Nonempty) (allow : ι → ℕ)
    (d : ℕ) (p : Plan H Q (Option B)) (bd : p.budget d) (h : p.resilient label f e z)
    (other : ∀ i ∈ I, p.resilient label (alt i) (allow i) z) :
    (∑ i ∈ I, (allow i + 1)) + e + z ≤ d := by
  induction d generalizing I allow p z with
  | zero =>
    cases p with
    | guess u =>
      obtain ⟨i,hi⟩ := ne
      exact (diff i ((show u = alt i from other i hi).symm.trans h)).elim
    | ask q child => simp [Plan.budget] at bd
  | succ d ih =>
    cases p with
    | guess u =>
      obtain ⟨i,hi⟩ := ne
      exact (diff i ((show u = alt i from other i hi).symm.trans h)).elim
    | ask q child =>
      have bp := bd
      rw [Plan.budget] at bd
      by_cases hz : 0 < z
      · have := ih I ne allow _ (bd _) (erase_step h hz)
          (fun i hi => erase_step (other i hi) hz)
        omega
      by_cases hit : ∃ i ∈ I, label (alt i) q ≠ label f q
      · obtain ⟨i,hi,hne⟩ := hit
        have rest (j : ι) (hj : j ∈ I.erase i) :
            (child (some (label f q))).resilient label (alt j) (allow j) z := by
          obtain ⟨hne',hj⟩ := mem_erase.mp hj
          have eq : label (alt j) q = label f q :=
            by_contra (fun bad => hne' (one j i q bad hne))
          rw [← eq]
          exact truth (other j hj)
        rw [← add_sum_erase I _ hi]
        by_cases ha : 0 < allow i
        · let a := Function.update allow i (allow i-1)
          have next (j : ι) (hj : j ∈ I) :
              (child (some (label f q))).resilient label (alt j) (a j) z := by
            by_cases t : j = i
            · subst j
              simpa [a] using spend (other i hi) ha (label f q)
            · simpa [a,t] using rest j (mem_erase.mpr ⟨t,hj⟩)
          have step := ih I ne a _ (bd _) (truth h) next
          rw [← add_sum_erase I _ hi] at step
          have eq : (∑ j ∈ I.erase i, (a j+1)) = ∑ j ∈ I.erase i, (allow j+1) :=
            sum_congr rfl (fun j hj => by simp [a,(mem_erase.mp hj).1])
          rw [eq,show a i = allow i-1 by simp [a]] at step
          omega
        by_cases more : (I.erase i).Nonempty
        · have := ih (I.erase i) more allow _ (bd _) (truth h) rest
          omega
        rw [not_nonempty_iff_eq_empty.mp more,sum_empty]
        have := pair_cost (diff i) (d+1) _ bp h (other i hi)
        omega
      · push Not at hit
        have step := ih I ne allow _ (bd _) (truth h) (fun j hj => by
          rw [← hit j hj]
          exact truth (other j hj))
        omega
end

theorem adaptiveFaultLower {H Q B : Type*} (label : H → Q → B)
    (k e z d : ℕ) (hk : 0 < k) (base : H) (alt : Fin k → H)
    (diff : ∀ i, alt i ≠ base)
    (one : ∀ i j q, label (alt i) q ≠ label base q → label (alt j) q ≠ label base q → i = j)
    (p : Plan H Q (Option B)) (bd : p.budget d) (h : p.resilient label base e z)
    (other : ∀ i, p.resilient label (alt i) e z) :
    k*(e+1)+e+z ≤ d := by
  have ne : (univ : Finset (Fin k)).Nonempty := ⟨⟨0,hk⟩,mem_univ _⟩
  simpa using budget_cap alt diff one univ ne (fun _ => e) d p bd h (fun i _ => other i)

section
variable {H Q B : Type*} [DecidableEq B] {label : H → Q → B}
    {f g : H} {e r z : ℕ}

private lemma fixed_distance (diff : g ≠ f)
    (qs : List Q) (p : Plan H Q (Option B)) (fixed : p.fixed qs)
    (h : p.resilient label f e z) (h' : p.resilient label g r z) :
    r + 1 + e + z ≤ (qs.filter fun q => decide (label g q ≠ label f q)).length := by
  induction qs generalizing p e r z with
  | nil =>
    cases p with
    | guess u => exact (diff ((show u = g from h').symm.trans h)).elim
    | ask q child => simp [Plan.fixed] at fixed
  | cons a qs ih =>
    cases p with
    | guess u => simp [Plan.fixed] at fixed
    | ask q child =>
      rw [Plan.fixed] at fixed
      obtain ⟨rfl,fixed⟩ := fixed
      by_cases eq : label g a = label f a
      · simp only [List.filter_cons,eq,ne_eq,not_true_eq_false,decide_false]
        have hg := truth h'
        rw [eq] at hg
        exact ih _ (fixed _) (truth h) hg
      simp only [List.filter_cons,decide_eq_true eq,ite_true,List.length_cons]
      by_cases hz : 0 < z
      · have := ih _ (fixed _) (erase_step h hz) (erase_step h' hz)
        omega
      by_cases he : 0 < e
      · have := ih _ (fixed _) (spend h he _) (truth h')
        omega
      by_cases hr : 0 < r
      · have := ih _ (fixed _) (truth h) (spend h' hr _)
        omega
      omega

private lemma sum_disputed (label : H → Q → B) (k : ℕ) (f : H) (alt : Fin k → H)
    (one : ∀ i j q, label (alt i) q ≠ label f q → label (alt j) q ≠ label f q → i = j)
    (qs : List Q) :
    (∑ i, (qs.filter fun q => decide (label (alt i) q ≠ label f q)).length) ≤ qs.length := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    have step (i : Fin k) :
        ((q::qs).filter fun u => decide (label (alt i) u ≠ label f u)).length =
          (qs.filter fun u => decide (label (alt i) u ≠ label f u)).length +
            if label (alt i) q ≠ label f q then 1 else 0 := by
      rw [List.filter_cons]
      split <;> simp_all
    simp only [step,sum_add_distrib,List.length_cons]
    apply Nat.add_le_add ih
    rw [sum_boole]
    apply card_le_one.mpr
    intro i hi j hj
    exact one i j q (mem_filter.mp hi).2 (mem_filter.mp hj).2
end

theorem fixedFaultLower {H Q B : Type*} [DecidableEq B] (label : H → Q → B)
    (k e z : ℕ) (base : H) (alt : Fin k → H) (diff : ∀ i, alt i ≠ base)
    (one : ∀ i j q, label (alt i) q ≠ label base q → label (alt j) q ≠ label base q → i = j)
    (qs : List Q) (p : Plan H Q (Option B)) (fixed : p.fixed qs)
    (h : p.resilient label base e z) (other : ∀ i, p.resilient label (alt i) e z) :
    k*(2*e+z+1) ≤ qs.length := by
  have all := sum_le_sum (s := univ) (fun i _ => fixed_distance (diff i) qs p fixed h (other i))
  have bound := all.trans (sum_disputed label k base alt one qs)
  rw [show 2*e+z+1 = e+1+e+z by omega]
  simpa using bound

/-- An erased set and one common answer table are admissible for either target. -/
theorem sharedTable {Q B : Type*} [DecidableEq Q] [DecidableEq B]
    (S : Finset Q) (base alt : Q → B) (e z : ℕ)
    (close : (S.filter (fun q => alt q ≠ base q)).card ≤ 2*e+z) :
    ∃ Z ⊆ S, Z.card ≤ z ∧ ∃ reply : Q → B,
      ((S \ Z).filter (fun q => reply q ≠ base q)).card ≤ e ∧
      ((S \ Z).filter (fun q => reply q ≠ alt q)).card ≤ e := by
  let D := S.filter (fun q => alt q ≠ base q)
  obtain ⟨Z,hZ,hz⟩ := exists_subset_card_eq (min_le_right z D.card)
  obtain ⟨L,hL,hl⟩ := exists_subset_card_eq (min_le_right e (D \ Z).card)
  let reply (q : Q) := if q ∈ L then alt q else base q
  refine ⟨Z,Subset.trans hZ (filter_subset _ _),hz.trans_le (min_le_left _ _),reply,?_,?_⟩
  · apply le_trans _ (hl.trans_le (min_le_left _ _))
    apply card_le_card
    intro q hq
    by_contra h
    exact (mem_filter.mp hq).2 (ite_eq_right h)
  · have le : ((D \ Z) \ L).card ≤ e := by
      change D.card ≤ _ at close
      rw [card_sdiff_of_subset hL,hl,card_sdiff_of_subset hZ]
      omega
    apply le_trans _ le
    apply card_le_card
    intro q hq
    obtain ⟨hs,hne⟩ := mem_filter.mp hq
    have hn : q ∉ L := fun h => hne (ite_eq_left h)
    have diff : alt q ≠ base q := fun eq => hne ((ite_eq_right hn).trans eq.symm)
    obtain ⟨hs,hz⟩ := mem_sdiff.mp hs
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨hs,diff⟩,hz⟩,hn⟩

section
variable {H Q B : Type*} [DecidableEq Q] [DecidableEq B]

private def lookup (Z : Finset Q) (reply : Q → B) : Plan H Q (Option B) → H
  | .guess g => g
  | .ask q child => lookup Z reply (child (if q ∈ Z then none else some (reply q)))

private lemma lookup_target (label : H → Q → B) (f : H) (Z : Finset Q) (reply : Q → B)
    (e z : ℕ) (p : Plan H Q (Option B)) (S : Finset Q) (fresh : p.fresh S)
    (h : p.resilient label f e z)
    (missing : (S ∩ Z).card ≤ z)
    (wrong : ((S \ Z).filter (fun q => reply q ≠ label f q)).card ≤ e) :
    lookup Z reply p = f := by
  induction p generalizing S e z with
  | guess g => exact h
  | ask q child ih =>
    rw [Plan.fresh] at fresh
    have erased : ((S.erase q) ∩ Z).card ≤ z := by
      rw [erase_inter]
      exact card_erase_le.trans missing
    have eq : S.erase q \ Z = (S \ Z).erase q := by
      ext a
      simp [and_assoc]
    have faults : ((S.erase q \ Z).filter (fun a => reply a ≠ label f a)).card ≤ e := by
      rw [eq,filter_erase]
      exact card_erase_le.trans wrong
    rw [lookup]
    split
    · rename_i gone
      have lt := (card_erase_lt_of_mem (mem_inter.mpr ⟨fresh.1,gone⟩)).trans_le missing
      apply ih _ _ _ _ (fresh.2 _) (erase_step h (by omega)) _ faults
      rw [erase_inter]
      omega
    · rename_i kept
      by_cases same : reply q = label f q
      · rw [same]
        exact ih _ _ _ _ (fresh.2 _) (truth h) erased faults
      have lt := (card_erase_lt_of_mem
        (mem_filter.mpr ⟨mem_sdiff.mpr ⟨fresh.1,kept⟩,same⟩)).trans_le wrong
      apply ih _ _ _ _ (fresh.2 _) (spend h (by omega) _) erased
      rw [eq,filter_erase]
      omega
end

theorem adaptiveDistance {H Q B : Type*} [DecidableEq Q] [DecidableEq B]
    (label : H → Q → B) (f g : H) (diff : g ≠ f)
    (e z : ℕ) (p : Plan H Q (Option B)) (S : Finset Q) (fresh : p.fresh S)
    (h : p.resilient label f e z) (other : p.resilient label g e z) :
    2*e+z+1 ≤ (S.filter (fun q => label g q ≠ label f q)).card := by
  by_contra! bad
  obtain ⟨Z,sub,hz,reply,x,y⟩ := sharedTable S (label f) (label g) e z (by omega)
  have missing : (S ∩ Z).card ≤ z := by rwa [inter_eq_right.mpr sub]
  exact diff ((lookup_target label g Z reply e z p S fresh other missing y).symm.trans
    (lookup_target label f Z reply e z p S fresh h missing x))

end SparseQuest
