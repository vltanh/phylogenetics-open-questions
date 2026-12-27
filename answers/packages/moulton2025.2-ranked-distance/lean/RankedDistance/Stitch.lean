module
public import RankedDistance.Slice
@[expose] public noncomputable section
namespace RankedDistance
open scoped Classical
open Finset
variable {n : ℕ} {X Y : Chain n} {C D P Q : Cover n} {A B H : Cluster n} {a b c : Fin n}

def paid (p q : ℕ) (X Y : Chain n) (k : ℕ) :=
  ∃ d, Route (window n p q) X d Y ∧ regular p q d ∧
    (∑ i ∈ window n p q, surplus X Y d i) = k

variable {p q u v : ℕ}

theorem paid.join (l : paid 0 p X Y u) (r : paid p q X Y v) (h : p < n) (k : p ≤ q) :
    paid 0 q X Y (u+v) := by
  obtain ⟨d,a,b,c⟩ := l
  obtain ⟨e,f,g,j⟩ := r
  have y := window_seam (Nat.zero_le _) k h
  obtain ⟨x,t,u',v'⟩ := y.weave a f (b _ (.inr rfl)) (g _ (.inl rfl))
  rw [window_join (Nat.zero_le _) k] at t
  have free (i : Fin n) (w : i.val = p) : surplus X Y x i = 0 := by
    apply t.free (in_window.mpr ⟨Nat.zero_le _,by omega⟩)
    rw [u' i (in_window.mpr ⟨Nat.zero_le _,w.le⟩)]
    exact b _ (.inr w)
  refine ⟨_,t,?_,?_⟩
  · intro i y
    rcases y with z|z
    · rw [u' i (in_window.mpr ⟨Nat.zero_le _,by omega⟩)]
      exact b i (.inl z)
    rw [v' i (in_window.mpr ⟨by omega,z.le⟩)]
    exact g i (.inr z)
  rw [sum_glue k free,surplus_eq X Y u',surplus_eq X Y v',c,j]

theorem tileWalk.pay (w : tileWalk (tileOf X p q) (tileOf Y p q)
    (changes (tileOf X p q) (tileOf Y p q) + u)) (h : q < n) : paid p q X Y u := by
  obtain ⟨d,r,t,z⟩ := w.route h
  rw [r.total,tile_sum X Y p h] at z
  exact ⟨d,r,t,Nat.add_left_cancel z⟩

theorem paid.initial (h : valid X) (w : valid Y) : paid 0 0 X Y 0 := by
  have e : matchesOn (window n 0 0) X Y := by
    intro i j
    have b := Nat.eq_zero_of_le_zero (in_window.mp j).2
    exact (h.1 _ b).trans (w.1 _ b).symm
  exact ⟨0,.nil (fun i _ j _ => h.2.2 i j) e,fun _ _ => Nat.zero_le _,by simp [surplus]⟩

theorem paid.bound (t : paid 0 q X Y u) (l : q+1 = n)
    (h : valid X) (w : valid Y) : dist valid X Y ≤ hamming X Y + u := by
  obtain ⟨d,r,v,e⟩ := t
  rw [window_all l] at r e
  have a := r.whole h (r.endpoints h w (by
    intro i x
    exact v _ (x.imp_right fun f => by omega)))
  rw [← e,← r.cost]
  exact a.bound

end RankedDistance
