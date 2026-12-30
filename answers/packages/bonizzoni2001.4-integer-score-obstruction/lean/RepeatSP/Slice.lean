module
public import RepeatSP.Trace
@[expose] public noncomputable section
namespace RepeatSP
open Finset
open scoped Classical

variable {w u : Word} {n : ℕ} {T : Tags}

def clamp (w : Word) (a z : ℕ) := min (z-a) w.len

lemma projectStep (P : Packed T w u) (r : Row u n) (j : ℕ) (hj : j < T.copies)
    (c : ℕ) (hc : c < n)
    (lo : P.start j + stop T ≤ r.p c) (hi : r.p c < P.start (j+1) + slab T) :
    let p := clamp w (P.start j + span T)
    p (r.p (c+1)) = p (r.p c) + (if erase (r.x c) = 0 then 0 else 1) ∧
    (erase (r.x c) ≠ 0 → erase (r.x c) = w.letter (p (r.p c))) := by
  dsimp only
  rw [r.step c hc]
  have eq := P.next j hj
  by_cases z : r.x c = 0
  · simp [z,erase]
  rw [ite_eq_right z,r.read c hc z]
  by_cases pre : r.p c < P.start j + span T
  · rw [P.right j hj.le _ lo pre]
    simp [erase,clamp]
    omega
  by_cases post : P.start (j+1) ≤ r.p c
  · rw [P.left _ hj _ post hi]
    simp [erase,clamp]
    omega
  let k := r.p c - (P.start j + span T)
  have klt : k < w.len := by unfold k; omega
  have val : erase (u.letter (r.p c)) = w.letter k := by
    have v := P.body j hj k klt
    rwa [show P.start j + span T + k = r.p c by unfold k; omega] at v
  rw [val,ite_eq_right (w.nonzero k klt)]
  unfold clamp
  refine ⟨by omega,fun _ => congrArg w.letter ?_⟩
  unfold k
  omega

theorem project {w u : Word} {n : ℕ} {T : Tags} (P : Packed T w u)
    (r : Row u n) (j : ℕ) (hj : j < T.copies) (a b : ℕ) (ab : a ≤ b) (last : b ≤ n)
    (start : P.start j + stop T ≤ r.p a) (left : r.p a < P.start j + span T)
    (right : P.start (j+1) ≤ r.p b) (finish : r.p b < P.start (j+1) + slab T) :
    ∃ s : Row w (b-a), ∀ c, s.x c = erase (r.x (a+c)) := by
  have h (c : ℕ) (hc : c < b-a) := projectStep P r j hj (a+c) (by omega)
    (start.trans (cursor r (Nat.le_add_right _ _) (by omega)))
    ((cursor r (show a+c ≤ b by omega) last).trans_lt finish)
  refine ⟨⟨fun c => erase (r.x (a+c)),fun c => clamp w (P.start j + span T) (r.p (a+c)),
    ?_,?_,?_,?_⟩, fun _ => rfl⟩
  · unfold clamp
    rw [add_zero]
    omega
  · unfold clamp
    rw [Nat.add_sub_of_le ab]
    have := P.next j hj
    omega
  · intro c hc
    rw [← add_assoc]
    exact (h c hc).1
  exact fun c hc => (h c hc).2

theorem extract {I : Type} [Fintype I] {w u : I → Word} {n : ℕ} {T : Tags}
    (d : Cost) (metric : GuardMetric d) (P : ∀ i, Packed T (w i) (u i))
    (A : ∀ i, Row (u i) n) (v : ℕ) (opt : floorCost d w v)
    (j : ℕ) (hj : j < T.copies) (a b : ℕ) (ab : a ≤ b) (last : b ≤ n)
    (ends : ∀ i, (P i).start j + stop T ≤ (A i).p a ∧
      (A i).p a < (P i).start j + span T ∧ (P i).start (j+1) ≤ (A i).p b ∧
      (A i).p b < (P i).start (j+1) + slab T) :
    v ≤ bill (fun c => column d (fun i => (A i).x c)) a b := by
  choose R eq using fun i => project (P i) (A i) j hj a b ab last
    (ends i).1 (ends i).2.1 (ends i).2.2.1 (ends i).2.2.2
  apply (opt _ R).trans
  rw [bill,sum_Ico_eq_sum_range]
  apply sum_le_sum
  intro c _
  unfold column
  simp_rw [eq]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => metric.projection _ _

end RepeatSP
