module

public import BlockParsimony.Regions

set_option autoImplicit false

@[expose] public section

namespace BlockParsimony

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

variable {V A B : Type} {g : Net V} {vs : List V} {P : Partition V B}
variable {k : ℕ} {b : B} {v : V} {s t : Switch V} {x y : V → A}
variable {fixed : V → Prop}

theorem sum_bit {α : Type} (S : Finset α) (f : α → Prop) :
    (∑ a ∈ S, bit (f a)) = (S.filter f).card := by
  simp [bit]

theorem Split.compare (H : Split P g vs k) (s t : Switch V) (x : V → A) (b : B) :
    energy g mismatch (body P vs b) t x ≤ (k+1) * energy g mismatch (body P vs b) s x := by
  by_cases h : localCharge g vs P b s x = 0
  · have eq : energy g mismatch (body P vs b) t x = energy g mismatch (body P vs b) s x := by
      refine sum_congr rfl fun v hv => ?_
      by_cases hr : v = P.entry b
      · subst v
        simp [arc,parent_eq (H.single b)]
      have par (i : Bool) : x v = x (g.parent v i) := by
        have hp := H.inside v (mem_body.mp hv).1 (by rwa [(mem_body.mp hv).2]) i
        rw [(mem_body.mp hv).2] at hp
        exact (H.flat h _ hv).trans (H.flat h _ hp).symm
      have zero (i : Bool) : mismatch (x v) (x (g.parent v i)) = 0 := by
        unfold mismatch
        rw [par i]
        simp [bit]
      simp [arc,zero]
    rw [eq]
    exact Nat.le_mul_of_pos_left _ (by omega)
  · have rough : energy g mismatch (body P vs b) t x ≤
        energy g mismatch (body P vs b) s x + ∑ v ∈ body P vs b, bit (g.retic v) := by
      unfold energy
      rw [←sum_add_distrib]
      refine sum_le_sum fun v _ => ?_
      by_cases hv : g.retic v
      · have := arc_le_one g v t x
        simp [bit,hv]
        omega
      · simp [arc,parent_eq hv,bit,hv]
    rw [sum_bit] at rough
    have paid : 1 ≤ energy g mismatch (body P vs b) s x := by rw [H.entry_cost];omega
    have hw := H.width b
    nlinarith [Nat.mul_le_mul_left k paid]

variable [Fintype B]

theorem Split.ratio (H : Split P g vs k) (s t : Switch V) (x : V → A) :
    energy g mismatch vs.toFinset t x ≤ (k+1)*energy g mismatch vs.toFinset s x := by
  rw [←regroup _ P.tag _ _ s,←regroup _ P.tag _ _ t,mul_sum]
  exact sum_le_sum fun b _ => H.compare s t x b

theorem Split.word_ratio {I : Type} [Fintype I] (H : Split P g vs k)
    (s t : Switch V) (w : I → ℕ) (x : V → I → A) :
    energy g (distance w) vs.toFinset t x ≤ (k+1)*energy g (distance w) vs.toFinset s x := by
  rw [split_energy,split_energy,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ (H.ratio _ _ _)

theorem edge_change (v : V) (i : Bool) (h : ¬g.retic v)
    (hp : g.parent v i ≠ g.sink) (s t : Switch V) (x y : V → A) :
    change x y (g.parent v i) ≤ change x y v + load g s t x y v := by
  by_cases h₁ : change x y v + load g s t x y v = 0
  · unfold change load at *
    have h₂ := arc_zero (g:=g) (v:=v) (a:=x) (i:=s)
      (by rwa [parent_eq h (s v),←parent_eq h i]) (by omega)
    have h₃ := arc_zero (g:=g) (v:=v) (a:=y) (i:=t)
      (by rwa [parent_eq h (t v),←parent_eq h i]) (by omega)
    rw [parent_eq h _,←parent_eq h i] at h₂ h₃
    rw [← h₂,← h₃]
    omega
  · exact (bit_le _).trans (by omega)

omit [Fintype B] in
theorem activated (hv : v ∈ body P vs b) (x y : V → A) :
    change x y v ≤ active P vs x y b := by
  by_cases he : x v = y v
  · simp [change,bit,he]
  · have h : ∃ u ∈ body P vs b, x u ≠ y u := ⟨_,hv,he⟩
    simp [change,active,bit,h,he]

theorem Normal.children_pay (H : Normal P g vs k fixed) (ha : agrees fixed x y)
    (s t : Switch V) (b : B) :
    2 * active P vs x y b ≤ 2 * noise g vs P s t x y b +
    ∑ c ∈ branches P g vs b, (active P vs x y c + load g s t x y (P.entry c)) := by
  have easy : active P vs x y b ≤ 1 := bit_le _
  by_cases ht : active P vs x y b = 1
  · by_cases hn : noise g vs P s t x y b = 0
    · have all := H.uniform ht hn
      have hh : ¬fixed (P.entry b) := fun he => all _ (H.root b) (ha _ he)
      have bound := H.fork _ (H.port b).1 hh
      rw [(H.port b).2] at bound
      rw [ht,mul_one]
      refine bound.trans (le_add_left ?_)
      have hc (c) (he : c ∈ branches P g vs b) :
          1 ≤ active P vs x y c + load g s t x y (P.entry c) := by
        have hp := (mem_filter.mp he).2
        have hn' : P.before g c ≠ g.sink := fun e => H.ordered.free (e ▸ hp.1)
        have hdiff := all _ (mem_body.mpr hp)
        have hp' := edge_change _ false (H.single c) hn' s t x y
        have h1 : change x y (P.before g c) = 1 := by simp [change,bit,hdiff]
        exact h1.symm.le.trans (hp'.trans (Nat.add_le_add_right (activated (H.root c) _ _) _))
      simpa using sum_le_sum hc
    · omega
  · omega

theorem sum_branches (g : Net V) (vs : List V) (P : Partition V B) (f : B → ℕ) :
    (∑ b, ∑ c ∈ branches P g vs b, f c) ≤ ∑ c, f c := by
  rw [← sum_fiberwise univ (fun c => P.tag (P.before g c)) f]
  refine sum_le_sum fun b _ => sum_le_sum_of_subset ?_
  intro c hc
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hc).2.2⟩

theorem Normal.touched (H : Normal P g vs k fixed) (ha : agrees fixed x y)
    (s t : Switch V) :
    ∑ b, active P vs x y b ≤ 2 * (energy g mismatch vs.toFinset s x +
      energy g mismatch vs.toFinset t y) := by
  have h := sum_le_sum (s:=univ) (fun b _ => H.children_pay ha s t b)
  rw [←mul_sum,sum_add_distrib,←mul_sum] at h
  have hs := sum_branches g vs P (fun c => active P vs x y c + load g s t x y (P.entry c))
  rw [sum_add_distrib (s:=univ) (f:=active P vs x y)] at hs
  rw [←H.total,sum_add_distrib]
  omega

end
end BlockParsimony
