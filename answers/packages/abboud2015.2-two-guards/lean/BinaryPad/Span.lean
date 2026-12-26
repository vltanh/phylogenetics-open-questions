module
public import BinaryPad.Chunks
@[expose] public noncomputable section
namespace BinaryPad
open scoped Classical
open Finset

open Letter

variable {a B D P Q : ℕ} {x y w : Word} {l : List Word}

theorem skip_run {p t : Word} {ws : List Word} (b : Bits y)
    (e : ∀ c ∈ p, c = right) (h : (thin ws ++ y).Sublist (p ++ t)) :
    (thin ws ++ y).Sublist t := by
  obtain ⟨u,v,g,m,j⟩ := List.sublist_append_iff.mp h
  cases u with
  | nil => simpa [g] using j
  | cons d u =>
    have z := e d (m.subset (by simp))
    subst d
    cases ws with
    | nil =>
      have w : right ∈ thin [] ++ y := by rw [g];simp
      have k := b right (by simpa [thin] using w)
      contradiction
    | cons f l => simp [thin] at g

theorem pop_left (b : Bits x) (c : ∀ w ∈ l, Clean w)
    (h : (x ++ left :: y).Sublist (guarded a D B P Q l)) :
    ∃ r u, l = r ++ u ∧ x.Sublist (tape a (P+D*r.length)) ∧
      y.Sublist (guarded a D B 0 Q u) := by
  obtain ⟨r,w,s,p,q,rfl,g,m,n⟩ := locate (by rfl) h
  refine ⟨r,w::s,rfl,?_,?_⟩
  · have u : ∀ z ∈ r, Clean z := fun z j => c z (by simp [j])
    have a' := m.filter binary
    simpa only [List.filter_append,List.filter_eq_self.mpr b,bit_filter,row_bits _ _ _ u,
      before_left (c w (by simp)) g,List.append_nil,tape_add] using a'
  have v : q.Sublist (chunk a D B w) := by rw [g];simp
  simpa only [guarded,tape_zero,List.nil_append,row,List.flatMap_cons] using
    n.trans ((v.append_right (row a D B s)).append_right (tape a Q))

theorem pop_right {ws all : List Word} (b : Bits y) (c : ∀ w ∈ l, Clean w)
    (u : ∀ w ∈ l, w ∈ all) (z : Clean x)
    (h : (x ++ right :: (thin ws ++ y)).Sublist (guarded a D B 0 Q l)) :
    ∃ r w s, l = r ++ w :: s ∧ tax all x ≤ r.length+1 ∧
      (thin ws ++ y).Sublist (guarded a D B 0 Q s) := by
  obtain ⟨r,w,s,p,q,rfl,g,m,n⟩ := locate (by rfl) h
  refine ⟨r,w,s,rfl,?_,?_⟩
  · unfold tax
    split
    · omega
    rename_i bad
    cases r with
    | cons => simp
    | nil =>
      apply False.elim
      apply bad
      refine ⟨w,u w (by simp),?_⟩
      have v : p.Sublist (chunk a D B w) := by rw [g];exact List.sublist_append_left _ _
      have mp : x.Sublist p := by simpa [tape_zero,row] using m
      simpa only [List.filter_eq_self.mpr z,chunk_data a D B (c w (by simp))] using
        (mp.trans v).filter data
  rw [List.append_assoc] at n
  simpa only [guarded,tape_zero,List.nil_append] using
    skip_run b (after_right (c w (by simp)) g) n

theorem reserve {all ws : List Word} (b : Bits x) (e : Bits y)
    (c : ∀ w ∈ l, Clean w) (u : ∀ w ∈ l, w ∈ all) (m : ∀ w ∈ ws, Clean w)
    (h : (x ++ thin ws ++ y).Sublist (guarded a D B P Q l)) :
    ∃ n, (x ++ y).Sublist (tape a n) ∧
      n + D * cost all ws ≤ P + D*l.length + Q := by
  induction ws generalizing x P l with
  | nil =>
    refine ⟨P+D*l.length+Q,?_,by simp [cost]⟩
    simpa only [thin,List.flatMap_nil,List.append_nil,List.filter_append,List.filter_eq_self.mpr b,
      List.filter_eq_self.mpr e,guard_filter a D B P Q c] using h.filter binary
  | cons w ws ih =>
    have h' : (x ++ left :: (w ++ right :: (thin ws ++ y))).Sublist (guarded a D B P Q l) := by
      simpa [thin] using h
    obtain ⟨r,v,rfl,i,j⟩ := pop_left b c h'
    obtain ⟨s,o,t,rfl,q,g⟩ := pop_right e (fun a h => c a (by simp [h]))
      (fun a h => u a (by simp [h])) (m w (by simp)) j
    have v : ([] ++ thin ws ++ y).Sublist (guarded a D B 0 Q t) := g
    obtain ⟨n,sub,le⟩ := ih (x := []) (by simp [Bits]) (fun a h => c a (by simp [h]))
      (fun a h => u a (by simp [h])) (fun a h => m a (by simp [h])) v
    refine ⟨P+D*r.length+n,by rw [tape_add];exact i.append sub,?_⟩
    have z := Nat.mul_le_mul_left D q
    simp only [cost,List.map_cons,List.sum_cons,List.length_append,List.length_cons,mul_add,
      mul_one] at le z ⊢
    omega

end BinaryPad
