module
public import BinaryPad.Charge
@[expose] public noncomputable section
namespace BinaryPad
open scoped Classical
open Finset

variable {k : ℕ}

theorem account (f : Frame k) (t : Tight f) (D B T N e : ℕ)
    (s : Fin k → ℕ) (ls : Fin k → List Word) (x y u : Word)
    (big : (k+1)*D ≤ B) (len : ∀ i, (ls i).length = N + s i)
    (bad : Lonely ls e) (ws : List Word) (U : ℕ) (n : U + ws.length = N)
    (m : ∀ a ∈ ws, a.length ≤ D)
    (z : u.length ≤ (B+D)*U + 2*B*ws.length + mass ws)
    (r : ∀ i, ∃ b, (x ++ y).Sublist (tape (f.a i) b) ∧
      b + D * cost (ls i) ws ≤ T*f.v i + D*(ls i).length + T*f.v i) :
    (x ++ u ++ y).length ≤ scoreBase f D B T N e s := by
  choose b q using r
  have p := tape_upper f t _ b (fun i => (q i).1)
  have v := sum_le_sum (s := univ) (fun i _ => (q i).2)
  have eq (i : Fin k) : T*f.v i + D*(ls i).length + T*f.v i =
      (T*f.v i + D*s i + T*f.v i) + D*N := by rw [len];ring
  simp only [eq,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,
    smul_eq_mul] at v
  have w := combined_mass ls D e bad ws m
  have h := Nat.mul_le_mul_right U big
  have a := Nat.zero_le (e*U)
  rw [← n] at v ⊢
  unfold scoreBase
  simp only [List.length_append] at p ⊢
  simp only [sum_add_distrib,← mul_sum]
  nlinarith only [p,v,w,h,a,z]

theorem negative (f : Frame k) (t : Tight f) (D B T N e : ℕ)
    (s : Fin k → ℕ) (ls : Fin k → List Word) (j : Fin k) (first : j.val = 0)
    (noExtra : s j = 0) (big : (k+1)*D ≤ B) (len : ∀ i, (ls i).length = N + s i)
    (ok : ∀ i, ∀ w ∈ ls i, Clean w ∧ w.length ≤ D) (bad : Lonely ls e)
    (w : Word) (common : ∀ i, w.Sublist (instanceRow f D B T ls i)) :
    w.length ≤ scoreBase f D B T N e s := by
  have h := common j
  simp only [instanceRow,guarded,gap,first,ite_true] at h
  obtain ⟨p,y,rfl,l,r⟩ := List.sublist_append_iff.mp h
  obtain ⟨x,u,rfl,a,b⟩ := List.sublist_append_iff.mp l
  obtain ⟨ws,U,n,d,m,z⟩ := extract (ok j) b
  rw [len,noExtra,add_zero] at n
  apply account f t D B T N e s ls x y u big len bad ws U n (fun v i => (m v i).2.1) z
  intro i
  have cp := ((d.append_left x).append_right y).trans (common i)
  obtain ⟨v,g,p⟩ := reserve (all := ls i) (bits a) (bits r)
    (fun z h => (ok i z h).1) (fun _ h => h) (fun z h => (m z h).1) cp
  refine ⟨v,g,?_⟩
  by_cases h : i.val = 0
  · have h' : i = j := Fin.ext (h.trans first.symm)
    subst i
    simp only [gap,first,ite_true,zero_mul] at p
    rw [anchor_cost _ _ (fun z g => (m z g).2.2),len,noExtra,add_zero]
    have := Nat.mul_le_mul_left D (show ws.length ≤ N by omega)
    omega
  simpa only [gap,h,ite_false] using p

end BinaryPad
