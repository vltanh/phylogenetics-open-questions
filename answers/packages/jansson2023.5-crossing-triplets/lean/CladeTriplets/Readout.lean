module
public import CladeTriplets.Overlay
@[expose] public noncomputable section
namespace CladeTriplets
open scoped Classical
open Finset
variable {n : ℕ} {T S : Tree n} {U V A B H : Clade n} {a b c : Fin n}

theorem scan_rep (i : intervals T) {f : Bool} {C : Fin n → Clade n} (s : scan T f C)
    (z : Fin n) : represents T f z (C z) := by
  induction z using WellFounded.induction (wellFounded_lt (α := Fin n)) with
  | h z ih =>
    by_cases e : z.val = 0
    · intro a b _ p
      omega
    let c : Fin n := ⟨z.val-1, by omega⟩
    have k : z.val = c.val+1 := by unfold c;dsimp;omega
    obtain ⟨l,m,r⟩ := s.2 c z k
    rw [r]
    exact sweep_step T i f c z l k m (C c) (ih c (show c < z by omega))

theorem accept_link (T : Tree n) (f : Bool) (x y z : Fin n) :
    accepts f (shape T x y z) ↔ linked T f x y z := by
  cases f <;> simp [accepts,linked,shape_first,shape_third]

theorem scan_count {n : ℕ} (T S : Tree n) (w : Fin n → ℚ)
    (i : intervals T) (j : intervals S) (f g : Bool) (C D : Fin n → Clade n)
    (p : scan T f C) (q : scan S g D) :
    readout w C D = tripleWeight T S w (fun a b => accepts f a ∧ accepts g b) := by
  unfold tripleWeight
  conv_rhs => enter [2,a];rw [sum_comm]
  conv_rhs => rw [sum_comm]
  simp only [readout,pairSum,sum_mul]
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  by_cases u : x < y
  · by_cases v : y < z
    · simp only [u,v,true_and,overlay_iff,scan_rep i p z x y u v,scan_rep j q z x y u v,
        accept_link,ite_mul,zero_mul]
    simp [v]
  simp [u]

theorem sweep_conflict {n : ℕ} (T S : Tree n) (w : Fin n → ℚ)
    (i : intervals T) (j : intervals S) (C D : Fin n → Clade n)
    (p : scan T true C) (q : scan S false D) :
    readout w C C - readout w C D = tripleWeight T S w (fun a b => a = 1 ∧ b = 3) := by
  rw [scan_count T T w i i _ _ _ _ p p,scan_count T S w i j _ _ _ _ p q]
  simp only [tripleWeight,accepts,ite_true,Bool.false_eq_true,ite_false,← sum_sub_distrib,and_self]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro c _
  by_cases e : shape S a b c = 3 <;> simp [e]

end CladeTriplets
