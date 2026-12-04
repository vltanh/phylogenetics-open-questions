module

public import Mathlib

@[expose] public noncomputable section
namespace TemporalRefinement

open scoped BigOperators

def searchNodes (R : ℕ) : ℕ → ℕ
  | 0 => 1
  | d+1 => 1+R*searchNodes R d

theorem search_nodes_eq_sum (R d : ℕ) :
    searchNodes R d = ∑ i ∈ Finset.range (d+1), R^i := by
  induction d with
  | zero => simp [searchNodes]
  | succ d ih =>
    rw [searchNodes, ih, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [pow_zero, pow_succ']
    omega

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

def Covered (choices : α → Finset β) (W : Finset β) (r : α) : Prop :=
  ∃ x ∈ choices r, x ∈ W

/-- A bounded branching search can certify infeasibility by retaining its selected rows.
The predicate on witness sets may encode any common display condition. -/
theorem bounded_choice_certificate (rows : Finset α) (choices : α → Finset β)
    (Valid : Finset β → Prop) (bound R : ℕ) (hR : ∀ r ∈ rows, (choices r).card ≤ R)
    (h0 : Valid ∅)
    (hno : ¬ ∃ W, Valid W ∧ W.card ≤ bound ∧ ∀ r ∈ rows, Covered choices W r) :
    ∃ S ⊆ rows, S.Nonempty ∧ S.card ≤ searchNodes R bound ∧
      ¬ ∃ W, Valid W ∧ W.card ≤ bound ∧ ∀ r ∈ S, Covered choices W r := by
  classical
  have inner (d : ℕ) :
      ∀ T : Finset β, T.card+d=bound →
        ∃ S ⊆ rows, S.card ≤ searchNodes R d ∧
          ∀ W : Finset β, Valid W → W.card ≤ bound → T ⊆ W →
            (∀ r ∈ S, Covered choices W r) → False := by
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro T hd
      by_cases he : ∃ W : Finset β, Valid W ∧ W.card ≤ bound ∧ T ⊆ W
      · obtain ⟨W, hv, hb, hTW⟩ := he
        have hrow : ∃ r ∈ rows, ¬ Covered choices T r := by
          by_contra! hr
          apply hno
          refine ⟨W,hv,hb,?_⟩
          intro r hr'
          obtain ⟨x,hxr,hxt⟩ := hr r hr'
          exact ⟨x,hxr,hTW hxt⟩
        obtain ⟨r,hr,hmiss⟩ := hrow
        cases d with
        | zero =>
          refine ⟨{r}, Finset.singleton_subset_iff.mpr hr, by simp [searchNodes], ?_⟩
          intro A _ hA hTA hcover
          have hEq : T = A := Finset.eq_of_subset_of_card_le hTA (by omega)
          exact hmiss (hEq.symm ▸ hcover r (Finset.mem_singleton_self r))
        | succ d =>
          have hbranch (x : {x // x ∈ choices r}) :
              ∃ S ⊆ rows, S.card ≤ searchNodes R d ∧
                ∀ A : Finset β, Valid A → A.card ≤ bound → insert x.val T ⊆ A →
                  (∀ s ∈ S, Covered choices A s) → False := by
            have hx : x.val ∉ T := fun hx => hmiss ⟨x.val,x.property,hx⟩
            apply ih d (Nat.lt_succ_self d) (insert x.val T)
            rw [Finset.card_insert_of_notMem hx]
            omega
          choose fs fsub fsize fexclude using hbranch
          let C := (choices r).attach.biUnion fs
          have hC : C ⊆ rows := by
            intro s hs
            obtain ⟨x,_,hx⟩ := Finset.mem_biUnion.mp hs
            exact fsub x hx
          have hCb : C.card ≤ (choices r).card * searchNodes R d := by
            simpa [C] using (Finset.card_biUnion_le_card_mul (choices r).attach fs
              (searchNodes R d) (fun x _ => fsize x))
          refine ⟨insert r C, Finset.insert_subset hr hC, ?_, ?_⟩
          · calc
              (insert r C).card ≤ C.card+1 := Finset.card_insert_le _ _
              _ ≤ R*searchNodes R d+1 := Nat.add_le_add_right
                (hCb.trans (Nat.mul_le_mul_right _ (hR r hr))) 1
              _ = searchNodes R (d+1) := by rw [searchNodes, Nat.add_comm]
          · intro A hVA hAc hTA hcover
            obtain ⟨x,hxr,hxA⟩ := hcover r (Finset.mem_insert_self r C)
            let y : {x // x ∈ choices r} := ⟨x,hxr⟩
            apply fexclude y A hVA hAc (Finset.insert_subset hxA hTA)
            intro s hs
            exact hcover s (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
              ⟨y,Finset.mem_attach _ _,hs⟩))
      · refine ⟨∅,Finset.empty_subset _,by simp,?_⟩
        intro W hv hb hTW _
        exact he ⟨W,hv,hb,hTW⟩
  obtain ⟨S, hS, hsize, hstop⟩ := inner bound ∅ (by simp)
  have hne : S.Nonempty := by
    by_contra h
    have hempty := Finset.not_nonempty_iff_eq_empty.mp h
    subst S
    exact hstop ∅ h0 (by simp) (Finset.empty_subset _) (by simp)
  refine ⟨S,hS,hne,hsize,?_⟩
  rintro ⟨W,hW,hbound,hcover⟩
  exact hstop W hW hbound (Finset.empty_subset _) hcover

theorem parent_choice_bound {ι : Type*} (R : Finset ι) (d : ι → ℕ)
    (hd : ∀ i ∈ R, 1 ≤ d i) :
    (∏ i ∈ R, d i) ≤ 2^(∑ i ∈ R, (d i-1)) := by
  rw [← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod'
  intro i hi
  have step (z : ℕ) : z+1 ≤ 2^z := by
    induction z with
    | zero => decide
    | succ z hz =>
      rw [pow_succ]
      omega
  have h := step (d i-1)
  rwa [Nat.sub_add_cancel (hd i hi)] at h

end TemporalRefinement
