module
public import BranchDLT.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace BranchDLT
open Finset
open scoped Classical

variable {I P : Type*}

theorem endpoint (d : P → ℤ) (hd : arc d) (p : P) (hp : d p ≠ 0) :
    ∃ x z, sign z ∧ ∀ q, z*d q = unitAt p q - unitAt x q := by
  obtain ⟨a,b,h⟩ := hd
  rw [h] at hp
  by_cases e : a = p
  · exact ⟨b,1,Or.inl rfl,fun q => by rw [one_mul,h,e]⟩
  · have f : b = p := by by_contra ne; simp [unitAt, e, ne] at hp
    exact ⟨a,-1,Or.inr rfl,fun q => by rw [h,f]; ring⟩

theorem orient (s : Finset I) (d : I → P → ℤ) (hd : ∀ i ∈ s, arc (d i)) :
    ∃ c : I → ℤ, (∀ i, sign (c i)) ∧
      ∀ p, -1 ≤ ∑ i ∈ s, c i*d i p ∧ ∑ i ∈ s, c i*d i p ≤ 1 := by
  induction s using Finset.strongInductionOn generalizing d with
  | _ s ih =>
    by_cases h : ∃ p, ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ d i p ≠ 0 ∧ d j p ≠ 0
    · obtain ⟨p,i,hi,j,hj,ne,pi,pj⟩ := h
      obtain ⟨x,z,hz,hx⟩ := endpoint _ (hd i hi) p pi
      obtain ⟨y,w,hw,hy⟩ := endpoint _ (hd j hj) p pj
      let D (a : I) (q : P) := if a = i then unitAt y q - unitAt x q else d a q
      have hb (a) (ha : a ∈ s.erase j) : arc (D a) := by
        by_cases e : a = i
        · exact ⟨y,x,by simp [D,e]⟩
        · simpa [D,e] using hd a (mem_of_mem_erase ha)
      obtain ⟨c,hs,hc⟩ := ih (s.erase j) (erase_ssubset hj) D hb
      let C (a : I) := if a = i then c i*z else if a = j then -(c i*w) else c a
      refine ⟨C, ?_, ?_⟩
      · intro a
        unfold C
        have ci := hs i
        split_ifs
        · rcases ci with u|u <;> rcases hz with v|v <;> simp [sign,u,v]
        · rcases ci with u|u <;> rcases hw with v|v <;> simp [sign,u,v]
        · exact hs a
      intro q
      have he : ∑ a ∈ s, C a*d a q = ∑ a ∈ s.erase j, c a*D a q := by
        have hi' : i ∈ s.erase j := mem_erase.mpr ⟨ne,hi⟩
        have heq : ∑ a ∈ (s.erase j).erase i, C a*d a q =
            ∑ a ∈ (s.erase j).erase i, c a*D a q := by
          refine sum_congr rfl fun a ha => ?_
          simp [D,C,(mem_erase.mp ha).1,(mem_erase.mp (mem_erase.mp ha).2).1]
        rw [← sum_erase_add _ _ hj, ← sum_erase_add _ _ hi', heq,
            ← sum_erase_add (s.erase j) (fun a => c a*D a q) hi']
        simp only [C,D, ne.symm, ↓reduceIte]
        linear_combination c i * hx q - c i * hy q
      rw [he]
      exact hc q
    · refine ⟨fun _ => 1, fun _ => Or.inl rfl, fun p => ?_⟩
      by_cases b : ∃ i ∈ s, d i p ≠ 0
      · obtain ⟨i,hi,pi⟩ := b
        have e (j) (hj : j ∈ s) (ne : j ≠ i) : 1*d j p = 0 := by
          rw [one_mul]
          exact by_contra fun r => h ⟨p,i,hi,j,hj,ne.symm,pi,r⟩
        obtain ⟨x,y,he⟩ := hd i hi
        rw [sum_eq_single_of_mem i hi e, one_mul, he]
        simp only [unitAt]
        split_ifs <;> omega
      · push Not at b
        rw [sum_eq_zero (fun i hi => by rw [b i hi,mul_zero])]
        decide

end BranchDLT
