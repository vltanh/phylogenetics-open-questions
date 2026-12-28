module
public import BinaryPad.Window
@[expose] public noncomputable section
namespace BinaryPad
open scoped Classical
open Finset

variable {k : ℕ}

theorem copy_len (l : List Word) (i : Fin k) :
    (copies i l).length = l.length + slack l.length i := by
  unfold copies slack
  split <;> simp

theorem copy_mem (l : List Word) (i : Fin k) (x : Word) : x ∈ copies i l ↔ x ∈ l := by
  unfold copies
  split <;> simp

theorem placements (f : Frame k) (D B T N : ℕ) (ls : Fin k → List Word)
    (j : Fin k) (first : j.val = 0) (len : ∀ i, (ls i).length = N)
    (base w : Word) (common : ∀ i, ∀ z ∈ ls i, base.Sublist z) (h : ∀ i, fits (ls i) w) :
    ∃ m n, m+1+n = N ∧
    ∀ i, ∃ p q, p+q = slack N i ∧
      (tape (f.a i) (T*f.v i + D*p) ++ window B m n base w ++
       tape (f.a i) (T*f.v i + D*q)).Sublist (instanceRow f D B T (cycleRows ls) i) := by
  obtain ⟨z,g,p⟩ := h j
  obtain ⟨l,r,e⟩ := List.mem_iff_append.mp g
  have a := len j
  rw [e,List.length_append,List.length_cons] at a
  refine ⟨l.length,r.length,by omega,fun i => ?_⟩
  by_cases d : i.val = 0
  · obtain rfl : i = j := Fin.ext (d.trans first.symm)
    refine ⟨0,0,by simp [slack,d],?_⟩
    have v := pack_window (f.a i) 0 B l r (base := base) (by rw [← e];exact common i) p
    simpa only [instanceRow,cycleRows,guarded,copies,gap,d,ite_true,e,mul_zero,add_zero] using
      (v.append_left (tape (f.a i) (T*f.v i))).append_right (tape (f.a i) (T*f.v i))
  obtain ⟨p,q,m,b⟩ := can_pack (f.a i) B D (T*f.v i) (ls i) base w (common i) (h i)
    l.length r.length (by rw [len];omega) (by rw [len];omega)
  simp only [List.length_append,len] at m
  exact ⟨p,q,by simp [slack,d];omega,by simpa [instanceRow,cycleRows,copies,gap,d] using b⟩

theorem positive_case (f : Frame k) (t : Tight f) (ok : ∀ i, 1 < f.a i)
    (D B T N e : ℕ) (ls : Fin k → List Word) (j : Fin k) (first : j.val = 0)
    (room : reserveSize f D N ≤ T) (len : ∀ i, (ls i).length = N)
    (base : Word) (size : base.length = e) (common : ∀ i, ∀ z ∈ ls i, base.Sublist z)
    (good : ¬ Lonely ls e) :
    ∃ u : Word, scoreBase f D B T N e (slack N) < u.length ∧
      ∀ i, u.Sublist (instanceRow f D B T (cycleRows ls) i) := by
  unfold Lonely at good
  push Not at good
  obtain ⟨w,c,g⟩ := good
  obtain ⟨m,n,z,v⟩ := placements f D B T N ls j first len base w common c
  choose p q a using v
  have safe (x : Fin k → ℕ) (b : ∀ i, x i ≤ slack N i) :
      Room f (fun i => T*f.v i + D*x i) :=
    allocation f t ok _ _ ((sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (b i))).trans room)
  obtain ⟨l,l',al⟩ := safe p (fun i => by rw [← (a i).1];omega)
  obtain ⟨r,r',ar⟩ := safe q (fun i => by rw [← (a i).1];omega)
  refine ⟨l ++ window B m n base w ++ r,?_,fun i =>
    (((al i).append_right _).append (ar i)).trans (a i).2⟩
  have eq : (∑ i, (T*f.v i+D*slack N i+T*f.v i)) = l.length + r.length := by
    rw [l',r',← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [← (a i).1]
    ring
  rw [scoreBase,eq,List.length_append,List.length_append,window_length,size,z]
  omega

theorem selection (f : Frame k) (t : Tight f) (ok : ∀ i, 1 < f.a i)
    (D B T N e : ℕ) (ls : Fin k → List Word) (hk : 0 < k)
    (room : reserveSize f D N ≤ T) (big : (k+1)*D ≤ B)
    (len : ∀ i, (ls i).length = N) (payload : ∀ i, ∀ w ∈ ls i, Clean w ∧ w.length ≤ D)
    (base : Word) (size : base.length = e) (common : ∀ i, ∀ z ∈ ls i, base.Sublist z) :
    beats (instanceRow f D B T (cycleRows ls)) (scoreBase f D B T N e (slack N)) ↔
      ¬ Lonely ls e := by
  refine ⟨?_,positive_case f t ok D B T N e ls ⟨0,hk⟩ rfl room len base size common⟩
  rintro ⟨w,g,h⟩ z
  apply Nat.not_lt.mpr _ g
  refine negative f t D B T N e (slack N) _ ⟨0,hk⟩ rfl (by simp [slack]) big ?_ ?_ ?_ w h
  · intro i
    rw [cycleRows,copy_len,len]
  · exact fun i a m => payload i a ((copy_mem _ _ _).mp m)
  intro u p
  apply z u
  intro i
  obtain ⟨a,g,s⟩ := p i
  exact ⟨a,(copy_mem _ _ _).mp g,s⟩

end BinaryPad
