module
public import RepeatSP.Encode
public import Mathlib.Data.Fintype.EquivFin
@[expose] public noncomputable section
namespace RepeatSP
open Finset
open scoped Classical

def pad (w : Word) (n : ℕ) (h : w.len ≤ n) : Row w n where
  x := fun c => if c < w.len then w.letter c else 0
  p := fun c => min c w.len
  init := Nat.zero_min _
  last := min_eq_right h
  step := by
    intro c _
    by_cases e : c < w.len
    · simp only [ite_eq_left e,ite_eq_right (w.nonzero _ e)]
      omega
    simp only [ite_eq_right e,↓reduceIte]
    omega
  read := by
    intro c _ ne
    by_cases e : c < w.len
    · simp [e,e.le]
    simp [e] at ne

theorem upper {I : Type} [Fintype I] (d : Cost) (D : ℕ) (bounded : ∀ a b, d a b ≤ D)
    (w : I → Word) (L : ℕ) (h : ∀ i, (w i).len ≤ L)
    (v : ℕ) (opt : floorCost d w v) : v ≤ L * (Fintype.card I * (Fintype.card I * D)) := by
  apply (opt L (fun i => pad _ L (h i))).trans
  calc
    _ ≤ ∑ _c ∈ range L, ∑ _i : I, ∑ _j : I, D :=
      sum_le_sum fun _ _ => sum_le_sum fun _ _ => sum_le_sum fun _ _ => bounded _ _
    _ = _ := by simp

theorem exactAt (a v U : ℕ) (feasible : v ≤ a) (bound : v ≤ U)
    (approx : (U+1)*a ≤ (U+2)*v) : a = v := by
  by_contra ne
  have l : v+1 ≤ a := by omega
  nlinarith [Nat.mul_le_mul_left (U+1) l]

theorem recover (a v r : ℕ)
    (feasible : r*v ≤ a) (err : a < r*v + r) : a / r = v := by
  apply Nat.div_eq_of_lt_le (by rw [mul_comm];exact feasible)
  rwa [Nat.succ_mul,mul_comm v r]

theorem gap (a v r : ℕ) (pos : 0 < r)
    (feasible : r*v ≤ a) (err : a < r*v + r) (b : ℕ) :
    a < r*(b+1) ↔ v ≤ b := by
  rw [mul_comm r (b+1),← Nat.div_lt_iff_lt_mul pos]
  rw [recover a v r feasible err]
  omega

theorem size (T : Tags) (w : Word) (small : w.len ≤ T.q) :
    (coded T w).len ≤ (T.copies+1) * ((T.len+2)*12+1) * T.q := by
  change T.copies * stride T w + span T ≤ _
  unfold stride span stop slab
  have l := Nat.mul_le_mul_left T.copies small
  nlinarith

theorem indices (t l q : ℕ) (len : 0 < l) (pos : 0 < q) (enough : t+1 ≤ 2^l) :
    ∃ T : Tags, T.copies = t ∧ T.len = l ∧ T.q = q ∧ ∀ j b, T.bit j b ∈ ({2,3} : Finset ℕ) := by
  have le : Fintype.card (Fin (t+1)) ≤ Fintype.card (Fin l → Fin 2) := by
    simpa using enough
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le le
  let f := fun j b => if h : j < t+1 then
    if k : b < l then 2 + (e ⟨j,h⟩ ⟨b,k⟩).val else 2 else 2
  have valid (j b : ℕ) : f j b ∈ ({2,3} : Finset ℕ) := by
    simp only [mem_insert,mem_singleton,f]
    split_ifs <;> omega
  have inj (i j : ℕ) (hi : i ≤ t) (hj : j ≤ t) (eq : ∀ b, b < l → f i b = f j b) : i = j := by
    have a : i < t+1 := by omega
    have b : j < t+1 := by omega
    have c : e ⟨i,a⟩ = e ⟨j,b⟩ := by
      funext z
      apply Fin.ext
      have h := eq z.val z.isLt
      simpa only [f,dite_eq_left a,dite_eq_left b,dite_eq_left z.isLt,Fin.eta,Nat.add_left_cancel_iff] using h
    exact congrArg Fin.val (e.injective c)
  refine ⟨⟨t,l,q,f,len,pos,?_,inj⟩,rfl,rfl,rfl,valid⟩
  intro i j
  unfold f
  split_ifs <;> omega

theorem unitGuard : GuardMetric (fun x y => if x = y then 0 else 1) := by
  refine ⟨by simp,fun x y h => by simp [h],?_⟩
  intro x y
  by_cases e : x = y
  · subst y; simp
  rw [ite_eq_right e]
  split <;> decide

end RepeatSP
