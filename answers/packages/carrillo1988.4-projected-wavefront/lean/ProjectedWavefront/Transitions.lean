module
public import ProjectedWavefront.Runs
@[expose] public section
noncomputable section
namespace ProjectedWavefront

def mask (q : Col α k) : Finset (Fin k) := Finset.univ.filter (fun i => (q i).isSome)
lemma mem_mask (q : Col α k) (i : Fin k) : i ∈ mask q ↔ (q i).isSome := by simp [mask]
lemma mask_nonempty (q : Col α k) (hq : live q) : (mask q).Nonempty := by
  obtain ⟨i,hi⟩ := hq
  exact ⟨i,(mem_mask q i).2 hi⟩
lemma continuation_lookup (w : Words α k) (p : Pos k) (q : Col α k) (B : Aln α k)
    (hb : valid (q::B) (suffix w p)) (i : Fin k) (a : α) (hi : q i = some a) :
    (w i)[p i]? = some a := by
  have h := congrArg (fun l : List α => l[0]?) (hb.2 i)
  simpa [spell_cons,hi,suffix,List.getElem?_drop] using h.symm
lemma continuation_step (w : Words α k) (p : Pos k) (hp : bounded w p)
    (q : Col α k) (B : Aln α k) (hb : valid (q::B) (suffix w p)) :
    bounded w (step p (mask q)) ∧ stepCol w p (mask q) = q ∧
      valid B (suffix w (step p (mask q))) := by
  have hbound : bounded w (step p (mask q)) := by
    intro i
    cases hi : q i with
    | none => simpa [step,mask,hi] using hp i
    | some a =>
      have hh := (List.getElem?_eq_some_iff.mp (continuation_lookup w p q B hb i a hi)).1
      simpa [step,mask,hi] using Nat.succ_le_of_lt hh
  refine ⟨hbound,?_,?_,?_⟩
  · funext i
    cases hi : q i with
    | none => simp [stepCol,mask,hi]
    | some a => simpa [stepCol,mask,hi] using continuation_lookup w p q B hb i a hi
  · intro z hz
    exact hb.1 z (List.mem_cons_of_mem q hz)
  · intro i
    have hh := hb.2 i
    cases hi : q i with
    | none => simpa [spell_cons,suffix,step,mask,hi] using hh
    | some a =>
      have hh' := congrArg List.tail hh
      simpa [spell_cons,hi,suffix,step,mask,List.tail_drop] using hh'

lemma prefix_step (w : Words α k) (p : Pos k) (q : Col α k) (A B : Aln α k)
    (ha : valid A («prefix» w p)) (hb : valid (q::B) (suffix w p)) :
    valid (A++[q]) («prefix» w (step p (mask q))) := by
  refine ⟨?_,?_⟩
  · intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact ha.1 z hz
    · have he := List.mem_singleton.mp hz
      exact he ▸ hb.1 q (List.mem_cons_self)
  · intro i
    rw [spell_append,ha.2 i]
    cases hi : q i with
    | none => simp [spell,«prefix»,step,mask,hi]
    | some a =>
      have hl := continuation_lookup w p q B hb i a hi
      simpa [spell,«prefix»,step,mask,hi,hl] using
        (List.take_add_one (l := w i) (i := p i)).symm

lemma spell_singleton (q : Col α k) (i : Fin k) : spell [q] i = (q i).toList := by
  cases hi : q i <;> simp [spell,hi]

lemma step_live (w : Words α k) (p : Pos k) (J : Finset (Fin k))
    (hJ : J.Nonempty) (hb : bounded w (step p J)) : live (stepCol w p J) := by
  obtain ⟨i,hi⟩ := hJ
  have hlen : p i < (w i).length := by
    have hh := hb i
    simp only [step,ite_eq_left hi] at hh
    omega
  exact ⟨i,by simp [stepCol,hi,List.getElem?_eq_getElem hlen]⟩
lemma prefix_advance (w : Words α k) (p : Pos k) (J : Finset (Fin k))
    (hJ : J.Nonempty) (hb : bounded w (step p J)) (A : Aln α k)
    (ha : valid A («prefix» w p)) :
    valid (A++[stepCol w p J]) («prefix» w (step p J)) := by
  refine ⟨?_,?_⟩
  · intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact ha.1 q hq
    · have he := List.mem_singleton.mp hq
      exact he ▸ step_live w p J hJ hb
  · intro i
    rw [spell_append,ha.2 i]
    by_cases hi : i ∈ J
    · simpa [spell_singleton,«prefix»,stepCol,step,hi] using
        (List.take_add_one (l := w i) (i := p i)).symm
    · simp [spell_singleton,«prefix»,stepCol,step,hi]

lemma pair_col_le (d : Prices α k) (q : Col α k) (i j : Fin k) (hij : i < j) :
    d i j (q i) (q j) ≤ colCost d q := by
  have h1 : (if i < j then d i j (q i) (q j) else 0) ≤
      ∑ t : Fin k, if i < t then d i t (q i) (q t) else 0 :=
    Finset.single_le_sum (f := fun t : Fin k => if i < t then d i t (q i) (q t) else 0)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have h2 : (∑ t : Fin k, if i < t then d i t (q i) (q t) else 0) ≤ colCost d q :=
    Finset.single_le_sum (f := fun u : Fin k => ∑ t : Fin k, if u < t then d u t (q u) (q t) else 0)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  simp only [ite_eq_left hij] at h1
  exact h1.trans h2
lemma zero_col_equal (d : Prices α k) (hd : allowedPrices d) (q : Col α k)
    (hq : colCost d q = 0) (i j : Fin k) : q i = q j := by
  rcases lt_trichotomy i j with h | rfl | h
  · exact ((hd i j h).2 _ _).1 (Nat.eq_zero_of_le_zero (hq ▸ pair_col_le d q i j h))
  · rfl
  · exact (((hd j i h).2 _ _).1 (Nat.eq_zero_of_le_zero (hq ▸ pair_col_le d q j i h))).symm
lemma zero_continuation_common (d : Prices α k) (hd : allowedPrices d)
    (w : Words α k) (c : Fin k) (p : Pos k) (q : Col α k) (B : Aln α k)
    (hb : valid (q::B) (suffix w p)) (hq : colCost d q = 0) : common w c p 1 := by
  obtain ⟨i,hi⟩ := hb.1 q List.mem_cons_self
  cases hv : q i with
  | none => simp [hv] at hi
  | some a =>
    have hall (j : Fin k) : q j = some a := (zero_col_equal d hd q hq j i).trans hv
    have hget (j : Fin k) := continuation_lookup w p q B hb j a (hall j)
    refine ⟨?_,?_⟩
    · intro j
      have hh := (List.getElem?_eq_some_iff.mp (hget j)).1
      simpa [shift] using Nat.succ_le_of_lt hh
    · intro l hl j
      have : l = 0 := by omega
      subst l
      simp only [Nat.add_zero,hget j,hget c]

end ProjectedWavefront
