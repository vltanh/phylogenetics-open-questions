module

public import MissingSeparators.Full

@[expose] public section

namespace MissingSeparators

open Finset
open scoped Classical
variable {A C B : Type} {M : A → C → Option B} {S : Set (C × B)} {x y z : C × B}

theorem cosym (M : A → C → Option B) (x y : C × B) (h : Cooccurs M x y) :
    Cooccurs M y x := by
  obtain ⟨a,r,u,v⟩ := h
  exact ⟨a.symm,r,v,u⟩

theorem row_reach {r : A} (h : Has M r y) (out : y ∉ S) :
    touches M S x r ↔ Avoid (Cooccurs M) S x y := by
  refine ⟨?_,fun p => ⟨y,h,p⟩⟩
  rintro ⟨v,hv,p⟩
  by_cases e : v.1 = y.1
  · have same : v = y := by
      unfold Has at hv h
      rw [e,h] at hv
      exact Prod.ext e (Option.some.inj hv).symm
    exact same ▸ p
  · exact p.trans (.step (p.reverse (cosym M)).start_not_mem ⟨e,r,hv,h⟩ (.here out))

/-- `lem:split` Rows meeting one full component split exactly the separator. -/
theorem split_iff (h : MinimalSeparator (Cooccurs M) S x y) (z : C × B) :
    Split M (touches M S x) z ↔ z ∈ S := by
  constructor
  · rintro ⟨⟨r,a,p⟩,⟨s,b,q⟩⟩
    by_contra out
    exact q ((row_reach b out).mpr ((row_reach a out).mp p))
  · intro hz
    obtain ⟨_,_,d,f,g⟩ := (full_criterion (cosym M) S x y).mp h
    obtain ⟨u,p,_,r,a,b⟩ := f z hz
    obtain ⟨v,q,_,s,c,e⟩ := g z hz
    refine ⟨⟨r,b,u,a,p⟩,s,e,fun t => ?_⟩
    have w := q.reverse (cosym M)
    exact d (((row_reach c w.start_not_mem).mp t).trans w)

/-- `lem:split` Any untouched column encodes this row set by its states and individual missing taxa. -/
theorem encode_rows {c : C} (out : ∀ b, (c,b) ∉ S) (x : C × B) :
    ∃ f : Block M c → Bool, ∀ r, f (blockAt M c r) = true ↔ touches M S x r := by
  refine ⟨Sum.elim (fun b => decide (Avoid (Cooccurs M) S x (c,b.val)))
    (fun r => decide (touches M S x r.val)),fun r => ?_⟩
  unfold blockAt
  split
  · rename_i b e
    simpa using (row_reach (M := M) (r := r) (y := (c,b)) (x := x) e (out b)).symm
  · simp

variable [Fintype A] [Fintype C] [Fintype B] {U : Finset (C × B)}

/-- `lem:coverage` The chosen columns generate every minimal separator smaller than the column set. -/
theorem local_coverage (D : Finset C) (size : U.card < D.card)
    (h : MinimalSeparator (Cooccurs M) (U : Set (C × B)) x y) :
    U ∈ D.biUnion (candidates M) := by
  have small : (U.image Prod.fst).card < D.card := card_image_le.trans_lt size
  obtain ⟨c,hc,no⟩ := exists_mem_notMem_of_card_lt_card small
  have out (b : B) : (c,b) ∉ U := fun e => no (mem_image.mpr ⟨(c,b),e,rfl⟩)
  obtain ⟨f,hf⟩ := encode_rows (M := M) (S := (U : Set (C × B))) out x
  refine mem_biUnion.mpr ⟨c,hc,mem_image.mpr ⟨f,mem_univ _,?_⟩⟩
  ext v
  have eq : (fun r => f (blockAt M c r) = true) = touches M (U : Set (C × B)) x :=
    funext fun r => propext (hf r)
  simp only [candidate,mem_filter,mem_univ,true_and,eq,split_iff h,mem_coe]

/-- `thm:enumerate` Filtering gives exactly the requested small separators. -/
theorem local_iff (M : A → C → Option B) (D : Finset C) (U : Finset (C × B)) :
    U ∈ limited M D ↔ U.card < D.card ∧ requested M U := by
  rw [limited,mem_filter]
  constructor
  · rintro ⟨_,a,l,x,y,i,j,d⟩
    exact ⟨a,l,x,y,i,j,(full_criterion (cosym M) _ x y).mpr d⟩
  · rintro ⟨a,l,x,y,i,j,h⟩
    exact ⟨local_coverage D a h,a,l,x,y,i,j,(full_criterion (cosym M) _ x y).mp h⟩

/-- `thm:enumerate` Enumeration over all columns gives every requested separator. -/
theorem enumeration_iff (M : A → C → Option B) (U : Finset (C × B)) :
    U ∈ listed M ↔ requested M U := by
  have h := local_iff M univ U
  rw [limited,mem_filter,card_univ] at h
  rw [listed,mem_filter,allCandidates]
  constructor
  · rintro ⟨a,b,c⟩
    exact (h.mp ⟨a,b.1,b,c⟩).2
  · intro k
    obtain ⟨a,_,b,c⟩ := h.mpr ⟨k.1.1,k⟩
    exact ⟨a,b,c⟩

/-- `thm:bound` One column supplies at most one candidate per binary block assignment. -/
theorem candidate_count (M : A → C → Option B) (c : C) :
    (candidates M c).card ≤ 2 ^ (arity M c + holes M c) := by
  have h : (candidates M c).card ≤ (univ : Finset (Block M c → Bool)).card :=
    card_image_le
  simpa [Block,arity,holes] using h

/-- `thm:bound` For a size restriction the sum runs over the chosen columns. -/
theorem local_count (M : A → C → Option B) (D : Finset C) :
    (limited M D).card ≤ ∑ c ∈ D, 2 ^ (arity M c + holes M c) := by
  exact (card_filter_le ..).trans (card_biUnion_le.trans
    (sum_le_sum fun c _ => candidate_count M c))

/-- `thm:bound` Summing the local counts bounds the full candidate list and its accepted subset. -/
theorem all_count (M : A → C → Option B) :
    (listed M).card ≤ (allCandidates M).card ∧
    (allCandidates M).card ≤ ∑ c, 2 ^ (arity M c + holes M c) := by
  exact ⟨card_filter_le ..,card_biUnion_le.trans
    (sum_le_sum fun c _ => candidate_count M c)⟩

/-- `thm:bound` A bound on missing entries in each column controls the total output. -/
theorem uniform_bound (M : A → C → Option B) (k h : ℕ)
    (left : ∀ c, arity M c ≤ k) (right : ∀ c, holes M c ≤ h) :
    (listed M).card ≤ Fintype.card C * 2 ^ (k+h) := by
  apply (all_count M).1.trans
  apply (all_count M).2.trans
  calc
    _ ≤ ∑ _ : C, 2 ^ (k+h) := sum_le_sum fun c _ =>
      Nat.pow_le_pow_right (by decide) (Nat.add_le_add (left c) (right c))
    _ = _ := by simp

end MissingSeparators
