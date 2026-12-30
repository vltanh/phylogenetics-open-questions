module

public import RTDMosaic.Fibre

@[expose] public section

noncomputable section
open Finset

namespace RTDMosaic

/-- `thm:full` Indexed profiles and equality for all short words agree. -/
theorem observe_iff (K : ℕ) (s t : DNA) :
    observe K s = observe K t ↔ ShortEqual K s t := by
  refine ⟨?_,short_equal_observe K s t⟩
  intro h w hw
  have he := congrFun (congrFun h ⟨w.length,by omega⟩) w.get
  change returnHistogram s (List.ofFn w.get) = returnHistogram t (List.ofFn w.get) at he
  rw [List.ofFn_get] at he
  exact he

/-- `thm:full` The single letter C recovers both separator length and the full run multiset. -/
theorem separator_data (L M : ℕ) (as bs : List ℕ) (hL : 1 ≤ L) (hM : 1 ≤ M)
    (ha : ∀ a∈as,1 ≤ a) (hb : ∀ b∈bs,1 ≤ b)
    (hc : returnHistogram (train L as) [Base.C] = returnHistogram (train M bs) [Base.C]) :
    L = M ∧ (as : Multiset ℕ) = (bs : Multiset ℕ) := by
  change returnHistogram (train L as) (List.replicate 1 Base.C) =
    returnHistogram (train M bs) (List.replicate 1 Base.C) at hc
  rw [histogram_c L 1 as (by decide) hL ha,histogram_c M 1 bs (by decide) hM hb] at hc
  have he := congrArg (Multiset.filter (fun a : ℕ => 0<a)) hc
  rw [positive_filter_formulaC_one L as ha,positive_filter_formulaC_one M bs hb] at he
  refine ⟨?_,he⟩
  have hp : as.Perm bs := Quotient.exact he
  have hz := congrArg Multiset.card hc
  simp only [formulaC,Nat.div_one,Multiset.card_add,Multiset.card_replicate,
    Multiset.coe_card,List.length_map,hp.length_eq] at hz
  have := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos bs.length) (Nat.add_right_cancel hz)
  omega

theorem one_letter_fibre (L : ℕ) (as bs : List ℕ) (hL : 1 ≤ L)
    (ha : ∀ a∈as,1 ≤ a) (hb : ∀ b∈bs,1 ≤ b)
    (he : (as : Multiset ℕ) = (bs : Multiset ℕ)) : ShortEqual 1 (train L as) (train L bs) := by
  have hp : as.Perm bs := Quotient.exact he
  intro w hw
  cases w with
  | nil => simp [returnHistogram,literalReturns]
  | cons x xs =>
    have hnil : xs=[] := by simpa using hw
    subst xs
    by_cases h : x = Base.C
    · subst x
      change returnHistogram (train L as) (List.replicate 1 Base.C) =
        returnHistogram (train L bs) (List.replicate 1 Base.C)
      rw [histogram_c L 1 as (by decide) hL ha,histogram_c L 1 bs (by decide) hL hb]
      simp [formulaC,hp.length_eq]
      exact hp.map _
    by_cases h' : x = Base.A
    · subst x
      change returnHistogram (train L as) (List.replicate 1 Base.A) =
        returnHistogram (train L bs) (List.replicate 1 Base.A)
      rw [histogram_a L 1 as (by decide) hL ha,histogram_a L 1 bs (by decide) hL hb]
      have hs := (hp.map fun a => a-1).sum_eq
      have hm (ys : List ℕ) : (ys.map fun _ => L) = List.replicate ys.length L :=
        List.map_const
      simp only [formulaA,Nat.div_one,Nat.mod_one,Nat.add_zero,hm,List.length_dropLast,hp.length_eq,hs]
    have hn : ¬simpleWord [x] := by
      rintro ⟨a,b,hx⟩
      have hm : x ∈ [x] := by simp
      rcases hx with hx|hx <;> rw [hx] at hm <;> simp [-Base.A,-Base.C,h,h'] at hm
    rw [histogram_other L as [x] (by simp) hL ha hn,
      histogram_other L bs [x] (by simp) hL hb hn]

/-- `thm:full` A characterization for arbitrary separator lengths and positive K. -/
theorem full_fibre (K L M : ℕ) (as bs : List ℕ) (hK : 1 ≤ K)
    (hL : K ≤ L) (hM : K ≤ M) (ha : ∀ a∈as,K ≤ a) (hb : ∀ b∈bs,K ≤ b) :
    observe K (train L as) = observe K (train M bs) ↔
      L = M ∧ (as : Multiset ℕ) = (bs : Multiset ℕ) ∧ (2 ≤ K → SameRunData as bs) := by
  rw [observe_iff]
  constructor
  · intro h
    obtain ⟨rfl,he⟩ := separator_data L M as bs (by omega) (by omega)
      (fun a ha' => hK.trans (ha a ha')) (fun b hb' => hK.trans (hb b hb')) (h [Base.C] hK)
    exact ⟨rfl,he,fun h₂ => (short_profile_fibre K L as bs h₂ hL ha hb).mp h⟩
  · rintro ⟨rfl,he,hd⟩
    by_cases h₂ : 2 ≤ K
    · exact (short_profile_fibre K L as bs h₂ hL ha hb).mpr (hd h₂)
    · have h₁ : K = 1 := by omega
      subst K
      exact one_letter_fibre L as bs hL ha hb he

end RTDMosaic
