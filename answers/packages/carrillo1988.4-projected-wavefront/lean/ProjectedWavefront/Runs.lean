module
public import ProjectedWavefront.Geometry
@[expose] public section
noncomputable section
namespace ProjectedWavefront

lemma common_zero (w : Words α k) (c : Fin k) (x : Pos k) (hx : bounded w x) :
    common w c x 0 := by
  refine ⟨?_,?_⟩
  · intro i; simpa [shift] using hx i
  · intro j hj; omega
lemma common_bdd (w : Words α k) (c : Fin k) (x : Pos k) :
    BddAbove {r | common w c x r} := by
  refine ⟨(w c).length,?_⟩
  intro r hr
  have h := hr.1 c
  simp only [shift] at h
  omega
lemma extension_common (w : Words α k) (c : Fin k) (x : Pos k) (hx : bounded w x) :
    common w c x (sSup {r | common w c x r}) :=
  Nat.sSup_mem ⟨0,common_zero w c x hx⟩ (common_bdd w c x)
lemma extend_bounded (w : Words α k) (c : Fin k) (x : Pos k) (hx : bounded w x) :
    bounded w (extend w c x) := (extension_common w c x hx).1
lemma common_add (w : Words α k) (c : Fin k) (x : Pos k) (r t : Nat)
    (hr : common w c x r) (ht : common w c (shift x r) t) :
    common w c x (r+t) := by
  refine ⟨?_,?_⟩
  · intro i
    simpa only [shift,Nat.add_assoc] using ht.1 i
  · intro j hj i
    by_cases h : j < r
    · exact hr.2 j h i
    · have hh := ht.2 (j-r) (by omega) i
      simpa only [shift,show r+(j-r)=j by omega,Nat.add_assoc] using hh
lemma extension_maximal (w : Words α k) (c : Fin k) (x : Pos k) (hx : bounded w x) :
    ¬ common w c (extend w c x) 1 := by
  intro h
  have hh := common_add w c x _ 1 (extension_common w c x hx) h
  have hu := le_csSup (common_bdd w c x) hh
  omega

/-- Columns of the actual common run, with the original row lookups. -/
def runCols (w : Words α k) (x : Pos k) : Nat → Aln α k
  | 0 => []
  | r+1 => runCols w x r ++ [fun i => (w i)[x i+r]?]
lemma spell_runCols (w : Words α k) (x : Pos k) (r : Nat) (i : Fin k) :
    spell (runCols w x r) i = ((w i).drop (x i)).take r := by
  induction r with
  | zero => simp [runCols,spell]
  | succ r ih =>
    rw [runCols,spell_append,ih,List.take_add_one]
    simp only [spell,List.filterMap_cons,List.filterMap_nil,List.getElem?_drop]
    cases (w i)[x i+r]? <;> rfl
lemma valid_runCols (w : Words α k) (c : Fin k) (x : Pos k) (r : Nat)
    (hx : bounded w (shift x r)) :
    valid (runCols w x r) (fun i => ((w i).drop (x i)).take r) := by
  refine ⟨?_,spell_runCols w x r⟩
  induction r with
  | zero => simp [runCols]
  | succ r ih =>
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · apply ih _ q hq
      intro i
      have hi := hx i
      simp only [shift] at *
      omega
    · have he : q = (fun i => (w i)[x i+r]?) := List.mem_singleton.mp hq
      subst q
      have hi : x c+r < (w c).length := by
        have hi := hx c
        simp only [shift] at hi
        omega
      exact ⟨c,by simp [List.getElem?_eq_getElem hi]⟩

lemma cost_runCols (d : Prices α k) (hd : allowedPrices d) (w : Words α k)
    (c : Fin k) (x : Pos k) (r : Nat) (h : common w c x r) :
    cost d (runCols w x r) = 0 := by
  induction r with
  | zero => simp [runCols,cost]
  | succ r ih =>
    have hr : common w c x r := by
      refine ⟨?_,fun l hl i => h.2 l (by omega) i⟩
      intro i
      have hi := h.1 i
      simp only [shift] at *
      omega
    rw [runCols,cost_append,ih hr]
    simp only [cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.zero_add,Nat.add_zero]
    unfold colCost
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    split_ifs with hij
    · change d i j ((w i)[x i+r]?) ((w j)[x j+r]?) = 0
      rw [h.2 r (by omega) i,h.2 r (by omega) j]
      exact ((hd i j hij).2 _ _).2 rfl
    · rfl

lemma extend_prefix_witness (d : Prices α k) (hd : allowedPrices d) (w : Words α k)
    (c : Fin k) (x : Pos k) (hx : bounded w x) (A : Aln α k)
    (ha : valid A («prefix» w x)) :
    ∃ B, valid B («prefix» w (extend w c x)) ∧ cost d B = cost d A := by
  let r := sSup {r | common w c x r}
  have hr := extension_common w c x hx
  refine ⟨A ++ runCols w x r,?_,?_⟩
  · have hv := valid_append A (runCols w x r) _ _ ha (valid_runCols w c x r hr.1)
    convert hv using 1
    funext i
    exact List.take_add
  · rw [cost_append,cost_runCols d hd w c x r hr,Nat.add_zero]

end ProjectedWavefront
