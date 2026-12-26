module
public import ProjectedWavefront.Clipping
@[expose] public section
noncomputable section
namespace ProjectedWavefront

lemma spell_append (A B : Aln α k) (i : Fin k) : spell (A++B) i = spell A i ++ spell B i := by
  simp [spell,List.filterMap_append]
lemma cost_append (d : Prices α k) (A B : Aln α k) : cost d (A++B) = cost d A + cost d B := by
  simp [cost,List.map_append,List.sum_append]
lemma pairSum_append (d : Price α) (A B : Aln α k) (i j : Fin k) :
    pairSum d (A++B) i j = pairSum d A i j + pairSum d B i j := by
  simp [pairSum,List.map_append,List.sum_append]
lemma valid_append (A B : Aln α k) (u v : Words α k) (ha : valid A u) (hb : valid B v) :
    valid (A++B) (fun i => u i ++ v i) := by
  refine ⟨?_,?_⟩
  · intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact ha.1 q hq
    · exact hb.1 q hq
  · intro i
    rw [spell_append,ha.2 i,hb.2 i]
lemma spell_reverse (A : Aln α k) (i : Fin k) : spell A.reverse i = (spell A i).reverse := by
  simp [spell,List.filterMap_reverse]
lemma valid_reverse (A : Aln α k) (w : Words α k) (ha : valid A w) :
    valid A.reverse (fun i => (w i).reverse) := by
  refine ⟨?_,?_⟩
  · intro q hq
    exact ha.1 q (List.mem_reverse.mp hq)
  · intro i
    rw [spell_reverse,ha.2 i]
lemma pairSum_reverse (d : Price α) (A : Aln α k) (i j : Fin k) :
    pairSum d A.reverse i j = pairSum d A i j := by
  simp [pairSum,List.map_reverse]

def rowCol (i : Fin k) (a : α) : Col α k := fun j => if j = i then some a else none
def serialFor (rows : List (Fin k)) (w : Words α k) : Aln α k :=
  rows.flatMap (fun i => (w i).map (rowCol i))

lemma spell_row (i j : Fin k) (u : List α) :
    spell (u.map (rowCol i)) j = if j = i then u else [] := by
  by_cases h : j = i
  · subst j
    induction u with
    | nil => simp [spell]
    | cons a u ih => simpa [spell,rowCol] using congrArg (List.cons a) ih
  · simp [spell,List.filterMap_map,rowCol,h]

lemma spell_serialFor (rows : List (Fin k)) (w : Words α k) (hn : rows.Nodup) (i : Fin k) :
    spell (serialFor rows w) i = if i ∈ rows then w i else [] := by
  induction rows with
  | nil => simp [serialFor,spell]
  | cons j rows ih =>
    change spell ((w j).map (rowCol j) ++ serialFor rows w) i = _
    rw [spell_append,spell_row,ih (List.nodup_cons.mp hn).2]
    by_cases h : i = j
    · subst j
      simp [(List.nodup_cons.mp hn).1]
    · simp [h]

lemma live_serialFor (rows : List (Fin k)) (w : Words α k) :
    ∀ q ∈ serialFor rows w, live q := by
  intro q hq
  obtain ⟨i,_,hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hq
  exact ⟨i,by simp [rowCol]⟩

def serial (w : Words α k) : Aln α k := serialFor (List.finRange k) w
lemma valid_serial (w : Words α k) : valid (serial w) w := by
  refine ⟨live_serialFor _ _,?_⟩
  intro i
  simpa [serial,List.mem_finRange] using spell_serialFor (List.finRange k) w (List.nodup_finRange k) i

lemma optimum_attained (d : Prices α k) (w : Words α k) :
    ∃ A, valid A w ∧ cost d A = optimum d w :=
  show optimum d w ∈ {z | ∃ A, valid A w ∧ cost d A = z} from
    Nat.sInf_mem ⟨cost d (serial w),serial w,valid_serial w,rfl⟩
lemma optimum_le (d : Prices α k) (A : Aln α k) (w : Words α k) (ha : valid A w) :
    optimum d w ≤ cost d A := Nat.sInf_le ⟨A,ha,rfl⟩
lemma pairOpt_attained (d : Price α) (u v : List α) :
    ∃ A : Aln α 2, valid A ![u,v] ∧ pairSum d A 0 1 = pairOpt d u v :=
  show pairOpt d u v ∈ {z | ∃ A : Aln α 2, valid A ![u,v] ∧ pairSum d A 0 1 = z} from
    Nat.sInf_mem ⟨pairSum d (serial ![u,v]) 0 1,serial ![u,v],valid_serial _,rfl⟩
lemma pairOpt_le (d : Price α) (A : Aln α 2) (u v : List α) (ha : valid A ![u,v]) :
    pairOpt d u v ≤ pairSum d A 0 1 := Nat.sInf_le ⟨A,ha,rfl⟩

lemma pairOpt_reverse (d : Price α) (u v : List α) :
    pairOpt d u.reverse v.reverse = pairOpt d u v := by
  have one (u v : List α) : pairOpt d u.reverse v.reverse ≤ pairOpt d u v := by
    obtain ⟨A,ha,hcost⟩ := pairOpt_attained d u v
    have hv : valid A.reverse ![u.reverse,v.reverse] := by
      convert valid_reverse A ![u,v] ha using 1
      funext i
      fin_cases i <;> rfl
    simpa [pairSum_reverse,hcost] using pairOpt_le d A.reverse _ _ hv
  exact Nat.le_antisymm (one u v) (by simpa using one u.reverse v.reverse)

lemma pairOpt_from_aln (d : Price α) (hd : zeroDiag d) (hc : sides d)
    (A : Aln α k) (i j : Fin k) :
    pairOpt d (spell A i) (spell A j) ≤ pairSum d A i j := by
  let B : Aln α 2 := A.map (fun q => ![q i,q j])
  have hb0 : spell B 0 = spell A i := by
    simp [B,spell,List.filterMap_map,Function.comp_def]
  have hb1 : spell B 1 = spell A j := by
    simp [B,spell,List.filterMap_map,Function.comp_def]
  have hv : valid (clipped (fun _ => 0) B) ![spell A i,spell A j] := by
    refine ⟨live_clipped _ _,?_⟩
    intro l
    fin_cases l <;> simp only [spell_clipped,List.drop_zero] <;> assumption
  obtain ⟨gL,gR,hL,hR⟩ := gap_constants d hc
  have hcost := pair_clip_credit d gL gR hd hL hR B (fun _ => 0) 0 1
  have hm : pairSum d B 0 1 = pairSum d A i j := by simp [B,pairSum,List.map_map,Function.comp_def]
  have hcost' : pairSum d (clipped (fun _ => 0) B) 0 1 ≤ pairSum d A i j := by
    simpa [natCredit,hm] using hcost
  exact (pairOpt_le d _ _ _ hv).trans hcost'

end ProjectedWavefront
