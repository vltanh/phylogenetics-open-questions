module

public import SparseBirooted.Augment
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

namespace SparseBirooted

variable {α : Type}

/-- `thm:dense` The dense expansion adds one label per round. -/
theorem dense_length (L : List α) (p : Nat) :
    (denseTaxa L p).length = L.length + p := by
  induction p with
  | zero => simp [denseTaxa]
  | succ p ih => simp [denseTaxa,ih,Nat.add_assoc]

theorem dense_fresh (L : List α) (p : Nat) : .inr p ∉ denseTaxa L p := by
  suffices ∀ n i, Sum.inr i ∈ denseTaxa L n → i < n from Nat.lt_irrefl p ∘ this p p
  intro n
  induction n with
  | zero => simp [denseTaxa]
  | succ n ih =>
    intro i hi
    simp only [denseTaxa,List.mem_cons,Sum.inr.injEq] at hi
    exact hi.elim (fun he => by omega) (fun h => Nat.lt_succ_of_lt (ih _ h))

variable [DecidableEq α]

/-- `thm:dense` Dense expansion preserves active coverage. -/
theorem dense_active (L : List α) (Q : List (Quartet α)) (x y : α)
    (g : Active L Q x y) (hn : 4 ≤ L.length) (p : Nat) :
    Active (denseTaxa L p) (denseInput L Q x y p) (.inl x) (.inl y) := by
  induction p with
  | zero => exact tag_active L Q x y g
  | succ p ih => exact augment_active ih (dense_fresh L p) (by rw [dense_length]; omega)

/-- `thm:dense` Consistency is equivalent before and after dense expansion. -/
theorem dense_iff (L : List α) (Q : List (Quartet α)) (x y : α)
    (g : Active L Q x y) (hn : 4 ≤ L.length) (p : Nat) :
    Consistent (denseTaxa L p) (denseInput L Q x y p) ↔ Consistent L Q := by
  induction p with
  | zero => exact tag_equivalence L Q x g.first
  | succ p ih =>
    rw [denseTaxa,denseInput,augment_iff (dense_active L Q x y g hn p) (dense_fresh L p),ih]

/-- `thm:dense` Dense expansion preserves distinct records. -/
theorem dense_nodup (L : List α) (Q : List (Quartet α)) (x y : α)
    (g : Active L Q x y) (hn : 4 ≤ L.length) (hq : Q.Nodup) (p : Nat) :
    (denseInput L Q x y p).Nodup := by
  induction p with
  | zero => exact List.Nodup.map (fun _ _ h => tag_injective h) hq
  | succ p ih => exact augment_nodup (dense_active L Q x y g hn p) (dense_fresh L p) ih

/-- `thm:dense` Dense expansion preserves the one-reference condition. -/
theorem dense_single (L : List α) (Q : List (Quartet α)) (x y : α)
    (g : Active L Q x y) (hn : 4 ≤ L.length) (h : singleCover Q x y) (p : Nat) :
    singleCover (denseInput L Q x y p) (.inl x) (.inl y) := by
  induction p with
  | zero =>
    intro q hq
    obtain ⟨q',hm,rfl⟩ := List.mem_map.mp hq
    simpa only [tagged_use] using h q' hm
  | succ p ih => exact augment_single (dense_active L Q x y g hn p) (dense_fresh L p) ih

/-- `thm:dense` The rare reference keeps its input frequency. -/
theorem dense_rare (L : List α) (Q : List (Quartet α)) (x y : α)
    (g : Active L Q x y) (hn : 4 ≤ L.length) (p : Nat) :
    occurrences (.inl y) (denseInput L Q x y p) = occurrences y Q := by
  induction p with
  | zero => simp [occurrences,denseInput,List.countP_map,Function.comp_def,tagged_use]
  | succ p ih => exact (augment_rare (dense_active L Q x y g hn p) (dense_fresh L p)).trans ih

/-- `thm:dense` Any positive number of rounds makes the ordinary incidence graph complete. -/
theorem dense_complete (L : List α) (Q : List (Quartet α)) (x y : α)
    (g : Active L Q x y) (hn : 4 ≤ L.length) (p : Nat) (hp : 0 < p) :
    completeIncidence (denseTaxa L p) (denseInput L Q x y p) (.inl x) (.inl y) := by
  cases p with
  | zero => contradiction
  | succ p =>
    exact augment_complete (dense_active L Q x y g hn p) (dense_fresh L p)
      (by rw [dense_length]; omega)

/-- `thm:dense` Every ordinary label occurs at least as often as there are pairs of rounds. -/
theorem dense_many (L : List α) (Q : List (Quartet α)) (x y : α)
    (g : Active L Q x y) (hn : 4 ≤ L.length) (p : Nat) :
    ∀ v ∈ ordinary (denseTaxa L p) (.inl x) (.inl y),
      p.choose 2 ≤ occurrences v (denseInput L Q x y p) := by
  induction p with
  | zero => intro v hv; exact Nat.zero_le _
  | succ p ih =>
    exact augment_many (dense_active L Q x y g hn p) (dense_fresh L p) p
      (by rw [dense_length]; omega) ih

/-- `thm:dense` The number of block records is a difference of binomial coefficients. -/
theorem dense_records (L : List α) (Q : List (Quartet α)) (x y : α)
    (g : Active L Q x y) (hn : 4 ≤ L.length) (p : Nat) :
    (denseInput L Q x y p).length + (L.length - 2).choose 3 =
      Q.length + (L.length + p - 2).choose 3 := by
  induction p with
  | zero => simp [denseInput]
  | succ p ih =>
    have gt := dense_active L Q x y g hn p
    have ho := ordinary_size _ _ _ gt.nodup gt.first gt.second gt.distinct
    rw [dense_length] at ho
    rw [denseInput,List.length_append,block_length,
      show L.length + p.succ - 2 = (L.length + p - 2).succ by omega,
      Nat.choose_succ_succ _ 2,show Nat.succ 2 = 3 by rfl,
      show (ordinary (denseTaxa L p) (.inl x) (.inl y)).length = L.length + p - 2 by omega]
    omega

/-- `thm:dense` At least as many rounds as input labels give a quadratic frequency floor. -/
theorem dense_quadratic (L : List α) (Q : List (Quartet α)) (x y : α)
    (g : Active L Q x y) (hn : 4 ≤ L.length) (p : Nat) (hp : L.length ≤ p) :
    ∀ v ∈ ordinary (denseTaxa L p) (.inl x) (.inl y),
      (denseTaxa L p).length ^ 2 ≤ 16 * occurrences v (denseInput L Q x y p) := by
  intro v hv
  have hh := dense_many L Q x y g hn p v hv
  rw [Nat.choose_two_right] at hh
  rw [dense_length,pow_two]
  have ha : L.length+p ≤ p+p := by omega
  apply le_trans (Nat.mul_le_mul ha ha)
  have hc := Nat.mul_le_mul_left p (by omega : p+1 ≤ (p-1)+(p-1))
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one] at hc ⊢
  omega

/-- `thm:dense` A fixed power bound on rare frequency coexists with quadratic ordinary frequency and complete incidence. -/
theorem dense_power (L : List α) (Q : List (Quartet α)) (x y : α)
    (g : Active L Q x y) (hn : 4 ≤ L.length) (d : Nat) :
    let p := L.length + occurrences y Q ^ d
    let L' := denseTaxa L p
    let Q' := denseInput L Q x y p
    (Consistent L' Q' ↔ Consistent L Q) ∧ Active L' Q' (.inl x) (.inl y) ∧
    completeIncidence L' Q' (.inl x) (.inl y) ∧
    (∀ v ∈ ordinary L' (.inl x) (.inl y), L'.length^2 ≤ 16 * occurrences v Q') ∧
    occurrences (.inl y) Q' ^ d ≤ L'.length ∧
    L'.length ≤ 2*L.length + Q.length^d ∧ Q'.length ≤ Q.length + L'.length^3 := by
  intro p L' Q'
  have hp : L.length ≤ p := Nat.le_add_right ..
  refine ⟨dense_iff L Q x y g hn p, dense_active L Q x y g hn p,
    dense_complete L Q x y g hn p (by omega),dense_quadratic L Q x y g hn p hp,?_⟩
  dsimp only [L',Q']
  rw [dense_rare L Q x y g hn p,dense_length]
  have h := dense_records L Q x y g hn p
  have hc := (Nat.choose_le_choose 3 (Nat.sub_le (L.length + p) 2)).trans
    (Nat.choose_le_pow _ _)
  have hb := power_mono _ _ d (occurrence_le_length Q y)
  unfold p at *
  exact ⟨by omega,by omega,by omega⟩

end SparseBirooted
