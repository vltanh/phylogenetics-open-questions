module

public import LogDetAnomalies.Mixture

@[expose] public section

namespace LogDetAnomalies
open Finset

theorem strict_path {E : Type*} [DecidableEq E] (a b k : E → ℝ) (s O R : ℝ)
    (hs : 0 < s) (hk : ∀ e, 0 < k e) (hO : 0 < O) (hR : O ≤ Real.exp (-s * R))
    (t : ℝ) (ht : 0 ≤ t) (V W : Finset E) (L : List E) (hl : chronological a b R t L)
    (sub : ∀ e ∈ L, e ∈ V → e ∈ W) (extra : ∃ e ∈ L, e ∈ W ∧ e ∉ V) :
    pathValue a b k s O V L < pathValue a b k s O W L := by
  induction L generalizing t with
  | nil => simp at extra
  | cons e es ih =>
    obtain ⟨ha,hab,h⟩ := hl
    have ht' := (ht.trans ha).trans hab.le
    have sub' : ∀ x ∈ es, x ∈ V → x ∈ W := fun x hx => sub x (List.mem_cons_of_mem _ hx)
    obtain ⟨x,hx,hw,hv⟩ := extra
    simp only [pathValue]
    by_cases eV : e ∈ V
    · have eW := sub e List.mem_cons_self eV
      have xt : x ∈ es := (List.mem_cons.mp hx).resolve_left (by rintro rfl; contradiction)
      have hlt := ih _ ht' h sub' ⟨x,xt,hw,hv⟩
      simp only [eV,eW,↓reduceIte,stage]
      exact add_lt_add_right (mul_lt_mul_of_pos_left hlt (survival_bounds (hk e) hab).1) _
    · by_cases eW : e ∈ W
      · obtain ⟨lo,hi⟩ := path_bounds a b k s O R hs hk hO hR _ ht' W es h
        have hp := stage_bounds hs (hk e) (ht.trans ha) hab (hO.le.trans lo) hi
        simp only [eV,eW,↓reduceIte]
        exact (path_comparison a b k s O R hs hk hO hR _ ht' _ _ _ h sub').trans_lt hp.1
      · have xt : x ∈ es := (List.mem_cons.mp hx).resolve_left (by rintro rfl; contradiction)
        simp only [eV,eW,↓reduceIte]
        exact ih _ ht' h sub' ⟨x,xt,hw,hv⟩

theorem corner_mean {E H : Type*} [DecidableEq E] [Fintype H] [DecidableEq H]
    (a b k : E → ℝ) (s O : ℝ) (A : (H → Bool) → List E) (V : (H → Bool) → Finset E)
    (t : H → Bool) (α : H → ℝ) :
    meanValue a b k s O (switchProb (fun h => if t h then 1 else 0) α)
      (A ∘ firstSwitch) (V ∘ secondSwitch) = pathValue a b k s O (V t) (A t) := by
  let z : Draw H := fun h => (t h,t h)
  have eq (x : Draw H) : switchProb (fun h => if t h then 1 else 0) α x =
      if x = z then 1 else 0 := by
    split
    · next h =>
      subst x
      apply prod_eq_one
      intro i _
      dsimp [z]
      cases t i <;> simp [localLaw,profile]
    · next ne =>
      obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
      apply prod_eq_zero (mem_univ i)
      change x i ≠ (t i,t i) at hi
      rcases he : x i with ⟨u,v⟩
      rw [he] at hi
      cases ht : t i <;> cases u <;> cases v <;> simp_all [localLaw,profile]
  unfold meanValue
  simp only [eq,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,↓reduceIte]
  rfl

end LogDetAnomalies
