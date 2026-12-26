module
public import RepeatSP.Repeat
@[expose] public noncomputable section
namespace RepeatSP
open Finset
open scoped Classical

variable {I : Type} [Fintype I] {d : Cost} {u : I → Word} {a b c : I → ℕ} {v t : ℕ}

def Plan (d : Cost) (u : I → Word) (a b : I → ℕ) (v : ℕ) : Prop :=
  ∃ (n : ℕ) (x p : ℕ → I → ℕ), p 0 = a ∧ p n = b ∧
    (∀ h, h < n → ∀ i, p (h+1) i = p h i + (if x h i = 0 then 0 else 1)) ∧
    (∀ h, h < n → ∀ i, x h i ≠ 0 → x h i = (u i).letter (p h i)) ∧
    ∑ h ∈ range n, column d (x h) = v

lemma glue (first : Plan d u a b v) (second : Plan d u b c t) :
    Plan d u a c (v+t) := by
  obtain ⟨m,x,p,l,r,h,j,hv⟩ := first
  obtain ⟨n,y,q,s,e,k,i,ht⟩ := second
  let X := fun h => if h < m then x h else y (h-m)
  let P := fun h => if h ≤ m then p h else q (h-m)
  have back (h : ℕ) (hh : m ≤ h) : P h = q (h-m) := by
    rcases hh.eq_or_lt with eq|lt
    · simp [P,← eq,r,s]
    simp [P,not_le.mpr lt]
  refine ⟨m+n,X,P,by simp [P,l],by rw [back _ (by omega),Nat.add_sub_cancel_left,e],?_,?_,?_⟩
  · intro z hz a
    by_cases small : z < m
    · simpa [P,X,small,small.le,show z+1 ≤ m by omega] using h z small a
    rw [back z (by omega),back (z+1) (by omega),show z+1-m=z-m+1 by omega]
    simpa [X,small] using k (z-m) (by omega) a
  · intro z hz a
    by_cases small : z < m
    · simpa [P,X,small,small.le] using j z small a
    rw [back z (by omega)]
    simpa [X,small] using i (z-m) (by omega) a
  rw [sum_range_add,← hv,← ht]
  congr 1
  · apply sum_congr rfl
    intro z hz
    simp [X,mem_range.mp hz]
  apply sum_congr rfl
  intro z _
  simp [X]

lemma realize (h : Plan d u (fun _ => 0) (fun i => (u i).len) v) :
    ∃ (n : ℕ) (A : ∀ i, Row (u i) n), total d A = v := by
  obtain ⟨n,x,p,l,r,h,e,eq⟩ := h
  exact ⟨n,fun i => ⟨fun j => x j i,fun j => p j i,congrFun l i,congrFun r i,
    fun z hz => h z hz i,fun z hz => e z hz i⟩,eq⟩

lemma together (zero : ∀ x, d x x = 0) (m : ℕ) (letters : ℕ → ℕ)
    (right : ∀ i, a i + m = b i)
    (read : ∀ h, h < m → ∀ i, letters h = (u i).letter (a i + h))
    (nz : ∀ h, h < m → letters h ≠ 0) : Plan d u a b 0 := by
  refine ⟨m,fun h _ => letters h, fun h i => a i+h,by simp,funext right,?_,?_,?_⟩
  · intro h hh i
    simp [nz h hh,add_assoc]
  · exact fun h hh i _ => read h hh i
  simp [column,zero]

variable {w : I → Word} {T : Tags}

omit [Fintype I] in
lemma sameTag (P : ∀ i, Packed T (w i) (u i)) (x : I) (j : ℕ) (hj : j ≤ T.copies)
    (h : ℕ) (hh : h < span T) (i : I) :
    (u x).letter ((P x).start j + h) = (u i).letter ((P i).start j + h) := by
  by_cases l : h < slab T
  · rw [(P x).left j hj _ (by omega) (by omega),(P i).left j hj _ (by omega) (by omega)]
  by_cases r : stop T ≤ h
  · rw [(P x).right j hj _ (by omega) (by omega),(P i).right j hj _ (by omega) (by omega)]
  let k := (h-slab T)/slab T
  have pos : 0 < slab T := by have := T.pos;unfold slab;omega
  have small : k < T.len := by
    unfold k
    rw [Nat.div_lt_iff_lt_mul pos]
    unfold stop at r
    omega
  have lo : k * slab T ≤ h - slab T := Nat.div_mul_le_self _ _
  have hi : h - slab T < k * slab T + slab T := by
    have a := (Nat.div_lt_iff_lt_mul pos).mp (show (h-slab T)/slab T < k + 1 from Nat.lt_succ_self _)
    rwa [Nat.succ_mul] at a
  rw [(P x).code j hj k small _ (by omega) (by omega),
    (P i).code j hj k small _ (by omega) (by omega)]

lemma markerPlan (zero : ∀ x, d x x = 0) (P : ∀ i, Packed T (w i) (u i))
    (x : I) (j : ℕ) (hj : j ≤ T.copies) :
    Plan d u (fun i => (P i).start j) (fun i => (P i).start j + span T) 0 := by
  refine together zero (span T) (fun h => (u x).letter ((P x).start j + h))
    (fun _ => rfl) (sameTag P x j hj) ?_
  intro h hh
  exact (u x).nonzero _ (by have := ends (P x) j hj;omega)

lemma payload (P : ∀ i, Packed T (w i) (u i)) {n : ℕ} (A : ∀ i, Row (w i) n)
    (j : ℕ) (hj : j < T.copies) :
    Plan d u (fun i => (P i).start j + span T) (fun i => (P i).start (j+1)) (total d A) := by
  refine ⟨n,fun c i => (A i).x c, fun c i => (P i).start j + span T + (A i).p c,
    ?_,?_,?_,?_,rfl⟩
  · funext i
    simp [(A i).init]
  · funext i
    simp only [(P i).next j hj,(A i).last]
  · intro c hc i
    simp only [(A i).step c hc, add_assoc]
  intro c hc i ne
  have pos := cursorLT (A i) hc ne
  have e := (P i).body j hj _ pos
  simp only [(A i).read c hc ne]
  unfold erase at e
  split at e
  · exact ((w i).nonzero _ pos e.symm).elim
  exact e.symm

theorem repeatUpper {I : Type} [Fintype I] {w u : I → Word} {T : Tags}
    (d : Cost) (zero : ∀ x, d x x = 0) (P : ∀ i, Packed T (w i) (u i))
    (x : I) {n : ℕ} (A : ∀ i, Row (w i) n) :
    ∃ (m : ℕ) (B : ∀ i, Row (u i) m), total d B = T.copies * total d A := by
  have step : ∀ j, j ≤ T.copies →
      Plan d u (fun _ => 0) (fun i => (P i).start j + span T) (j * total d A) := by
    intro j
    induction j with
    | zero =>
      intro hj
      have h := markerPlan zero P x 0 hj
      simpa only [zero_mul,Packed.first] using h
    | succ j ih =>
      intro hj
      have g := glue (glue (ih (by omega)) (payload (d := d) P A j hj)) (markerPlan zero P x (j+1) hj)
      simpa only [Nat.succ_mul,add_zero] using g
  apply realize
  simpa only [Packed.last] using step T.copies le_rfl

end RepeatSP
