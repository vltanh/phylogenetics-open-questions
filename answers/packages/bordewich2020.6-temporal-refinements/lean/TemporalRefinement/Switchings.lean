module

public import TemporalRefinement.Defs
public import TemporalRefinement.Certificates
import all TemporalRefinement.Defs

@[expose] public noncomputable section
namespace TemporalRefinement

open scoped BigOperators

def allSwitchings (N : Graph) : Finset (Finset Arc) := by
  classical
  exact N.arcs.powerset.filter (switching N)

private theorem mem_pre_arc {A : Finset Arc} {u v : V} :
    u ∈ pre A v ↔ (u,v) ∈ A := by
  classical
  constructor
  · intro h
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp h
    have h' := Finset.mem_filter.mp he
    exact h'.2 ▸ (Prod.eta e ▸ h'.1)
  · intro h
    exact Finset.mem_image.mpr ⟨(u,v),Finset.mem_filter.mpr ⟨h,rfl⟩,rfl⟩

/-- A switching is uniquely specified by its choice of an incoming parent at
every nonroot vertex. -/
theorem switching_count_le_product (N : Graph)
    (hends : ∀ e ∈ N.arcs, e.2 ∈ N.vertices.erase N.root) :
    (allSwitchings N).card ≤ ∏ v ∈ N.vertices.erase N.root, (pre N.arcs v).card := by
  classical
  let R := N.vertices.erase N.root
  let S := allSwitchings N
  have hswitch (A : S) : switching N A.val := (Finset.mem_filter.mp A.property).2
  have huniq (A : S) (v : R) : (pre A.val v.val).card = 1 :=
    (hswitch A).2 v.val (Finset.mem_erase.mp v.property).2 (Finset.mem_erase.mp v.property).1
  choose parent hp using fun (A : S) (v : R) =>
    Finset.card_pos.mp (by rw [huniq A v]; decide : 0 < (pre A.val v.val).card)
  let f (A : S) (v : R) : {u // u ∈ pre N.arcs v.val} :=
    ⟨parent A v, mem_pre_arc.mpr ((hswitch A).1 (mem_pre_arc.mp (hp A v)))⟩
  have hi : Function.Injective f := by
    intro A B hAB
    apply Subtype.ext
    have one_way (A B : S) (hpAB : f A = f B) : A.val ⊆ B.val := by
      intro e he
      let v : R := ⟨e.2, hends e ((hswitch A).1 he)⟩
      have hA : e.1 ∈ pre A.val v.val := mem_pre_arc.mpr he
      have hparent : e.1 = parent A v :=
        Finset.card_le_one_iff.mp (le_of_eq (huniq A v)) hA (hp A v)
      have hsame : parent A v = parent B v := congrArg Subtype.val (congrFun hpAB v)
      have heB : (parent B v,v.val) ∈ B.val := mem_pre_arc.mp (hp B v)
      exact (show e = (parent B v,v.val) from Prod.ext (hparent.trans hsame) rfl) ▸ heB
    exact Finset.Subset.antisymm (one_way A B hAB) (one_way B A hAB.symm)
  have hc := Fintype.card_le_of_injective f hi
  rw [Fintype.card_coe, Fintype.card_pi] at hc
  simp only [Fintype.card_coe] at hc
  change S.card ≤ ∏ i ∈ R.attach, (pre N.arcs i.val).card at hc
  rw [Finset.prod_attach R (fun v => (pre N.arcs v).card)] at hc
  exact hc

theorem incoming_card_sum (N : Graph)
    (hends : ∀ e ∈ N.arcs, e.2 ∈ N.vertices.erase N.root) :
    (∑ v ∈ N.vertices.erase N.root, (pre N.arcs v).card) = N.arcs.card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise hends]
  apply Finset.sum_congr rfl
  intro v _
  unfold pre
  exact Finset.card_image_of_injOn (fun e he e' he' hh => Prod.ext hh
    ((Finset.mem_filter.mp he).2.trans (Finset.mem_filter.mp he').2.symm))

theorem switching_count_le_rank (N : Graph) (hroot : N.root ∈ N.vertices)
    (hends : ∀ e ∈ N.arcs, e.2 ∈ N.vertices.erase N.root)
    (hin : ∀ v ∈ N.vertices.erase N.root, 1 ≤ (pre N.arcs v).card) :
    (allSwitchings N).card ≤ 2^(rank N) := by
  apply (switching_count_le_product N hends).trans
  have h := parent_choice_bound (N.vertices.erase N.root) (fun v => (pre N.arcs v).card) hin
  rw [Finset.sum_tsub_distrib _ hin, incoming_card_sum N hends, Finset.sum_const, smul_eq_mul,
    mul_one, Finset.card_erase_of_mem hroot] at h
  unfold rank
  rw [show N.arcs.card+1-N.vertices.card=N.arcs.card-(N.vertices.card-1) by
    have hc := Finset.card_pos.mpr ⟨N.root,hroot⟩
    omega]
  exact h

theorem switching_count_valid {binary : Bool} {N : Graph} {X : Finset ℕ}
    (hv : valid binary N X) : (allSwitchings N).card ≤ 2^(rank N) := by
  classical
  obtain ⟨hedges, _, _, hroot, _, htypes⟩ := hv.1
  have hrootzero : (pre N.arcs N.root).card = 0 := by
    have hr := htypes N.root hroot
    dsimp only at hr
    by_cases hx : X.card = 1
    · rw [ite_eq_left hx] at hr
      exact congrArg Prod.fst hr.2.2
    · rw [ite_eq_right hx, ite_eq_left rfl] at hr
      exact congrArg Prod.fst hr.2
  apply switching_count_le_rank N hroot
  · intro e he
    refine Finset.mem_erase.mpr ⟨?_, (hedges e he).2⟩
    intro h
    have hp : e.1 ∈ pre N.arcs N.root := h ▸ mem_pre_arc.mpr he
    rw [Finset.card_eq_zero.mp hrootzero] at hp
    exact (Finset.notMem_empty _ hp).elim
  · intro v hv
    have hv' := Finset.mem_erase.mp hv
    have ht := htypes v hv'.2
    dsimp only at ht
    by_cases hx : X.card = 1
    · rw [ite_eq_left hx] at ht
      exact (hv'.1 ht.1).elim
    rw [ite_eq_right hx, ite_eq_right hv'.1] at ht
    by_cases htip : v ∈ tips X
    · rw [ite_eq_left htip] at ht
      exact le_of_eq (congrArg Prod.fst ht).symm
    · rw [ite_eq_right htip] at ht
      rcases ht with htree | hretic
      · exact le_of_eq (congrArg Prod.fst htree).symm
      · exact (by decide : 1 ≤ 2).trans hretic.2.1

def switchingRows (N : Graph) (X : Finset ℕ) : Row → Prop :=
  fun row => row ∈ (allSwitchings N).image (fun A => clades N A X)

theorem switching_cover_bound {binary : Bool} {P : Profile} {k : ℕ} {N : Graph}
    (hv : valid binary N P.taxa) (hk : rank N ≤ k)
    (hdisplay : ∀ t ∈ P.rows, Displays N P.taxa t) :
    ∃ R : Finset Row, R.card ≤ 2^k ∧ ∀ t ∈ P.rows, ∃ C ∈ R, t ⊆ C := by
  classical
  refine ⟨(allSwitchings N).image (fun A => clades N A P.taxa), ?_, ?_⟩
  · exact Finset.card_image_le.trans
      ((switching_count_valid hv).trans (Nat.pow_le_pow_right (by decide) hk))
  · intro t ht
    obtain ⟨A,hA,hsub⟩ := hdisplay t ht
    have hm : A ∈ allSwitchings N :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hA.1,hA⟩
    exact ⟨clades N A P.taxa,Finset.mem_image_of_mem _ hm,hsub⟩

/-- The branching certificate for candidate lists of switching refinements.
A list must contain an output of each witness that displays its row. -/
theorem profile_certificate_from_lists {binary : Bool} (P : Profile) (k R : ℕ)
    (choices : Row → Finset Row) (hbound : ∀ t ∈ P.rows, (choices t).card ≤ R)
    (hrefines : ∀ t ∈ P.rows, ∀ u ∈ choices t, t ⊆ u)
    (hrecovers : ∀ N, valid binary N P.taxa → rank N ≤ k → ∀ t ∈ P.rows,
      Displays N P.taxa t → ∃ u ∈ choices t, switchingRows N P.taxa u)
    (h0 : ∃ N, valid binary N P.taxa ∧ rank N ≤ k)
    (hbad : ¬ Feasible binary P k) :
    ∃ S ⊆ P.rows, S.Nonempty ∧ S.card ≤ searchNodes R (2^k) ∧
      ¬ Feasible binary { P with rows := S } k := by
  classical
  let Valid : Finset Row → Prop := fun W => ∃ N, valid binary N P.taxa ∧ rank N ≤ k ∧
    ∀ t ∈ W, Displays N P.taxa t
  have hV0 : Valid ∅ := by
    obtain ⟨N,hv,hk⟩ := h0
    exact ⟨N,hv,hk,by simp⟩
  have hno : ¬ ∃ W, Valid W ∧ W.card ≤ 2^k ∧ ∀ t ∈ P.rows, Covered choices W t := by
    rintro ⟨W,⟨N,hv,hk,hdisplay⟩,_,hcover⟩
    refine hbad ⟨N,hv,hk,?_⟩
    intro t ht
    obtain ⟨u,hu,huW⟩ := hcover t ht
    obtain ⟨A,hA,hAu⟩ := hdisplay u huW
    exact ⟨A,hA,(hrefines t ht u hu).trans hAu⟩
  obtain ⟨S,hS,hne,hsize,hcert⟩ := bounded_choice_certificate P.rows choices Valid
    (2^k) R hbound hV0 hno
  refine ⟨S,hS,hne,hsize,?_⟩
  rintro ⟨N,hv,hk,hdisplay⟩
  let W := (allSwitchings N).image (fun A => clades N A P.taxa)
  have hVW : Valid W := by
    refine ⟨N,hv,hk,?_⟩
    intro u hu
    obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp hu
    exact ⟨A,(Finset.mem_filter.mp hA).2,Finset.Subset.rfl⟩
  refine hcert ⟨W,hVW,Finset.card_image_le.trans ((switching_count_valid hv).trans
    (Nat.pow_le_pow_right (by decide) hk)),?_⟩
  intro t ht
  exact hrecovers N hv hk t (hS ht) (hdisplay t ht)

end TemporalRefinement
