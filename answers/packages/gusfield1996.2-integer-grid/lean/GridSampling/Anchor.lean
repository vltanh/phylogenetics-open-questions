module
public import GridSampling.Defs

/-! A marker matched inside a delimiter has the same position in both rows. -/
@[expose] public noncomputable section
namespace GridSampling
open Letter
abbrev Ls (z : Alignment) := z.filterMap Prod.fst
abbrev Rs (z : Alignment) := z.filterMap Prod.snd
def eqs (z : Alignment) := (z.map «matches»).sum
abbrev mark : Col := (some D,some D)

@[simp] theorem left_app (z w : Alignment) : Ls (z++w) = Ls z ++ Ls w :=
  List.filterMap_append
@[simp] theorem right_app (z w : Alignment) : Rs (z++w) = Rs z ++ Rs w :=
  List.filterMap_append
@[simp] theorem left_mark (z : Alignment) : Ls (mark::z) = D::Ls z := by simp [Ls,mark]
@[simp] theorem right_mark (z : Alignment) : Rs (mark::z) = D::Rs z := by simp [Rs,mark]
@[simp] theorem eqs_app (z w : Alignment) : eqs (z++w) = eqs z + eqs w := by simp [eqs]
@[simp] theorem eqs_mark (z : Alignment) : eqs (mark::z) = 1+eqs z := by simp [eqs,mark,«matches»]

theorem eqs_le (z : Alignment) : eqs z ≤ (Ls z).length ∧ eqs z ≤ (Rs z).length := by
  induction z with
  | nil => simp [eqs,Ls,Rs]
  | cons c z ih =>
    rw [show eqs (c::z) = «matches» c + eqs z by simp [eqs]]
    rcases c with ⟨_ | a,_ | b⟩ <;> simp [«matches»,Ls,Rs] at * <;> (try split) <;> omega

theorem no_mark (z : Alignment) (h : mark ∉ z) :
    eqs z + (Ls z).count D ≤ (Ls z).length := by
  induction z with
  | nil => simp [Ls,eqs]
  | cons c z ih =>
    simp only [List.mem_cons,not_or] at h
    specialize ih h.2
    rw [show eqs (c::z) = «matches» c + eqs z by simp [eqs]]
    rcases c with ⟨_ | a,_ | b⟩ <;> try cases a
    all_goals try cases b
    all_goals simp [mark,Ls,«matches»] at *
    all_goals omega

theorem marker_index (U i j : ℕ) (forward : i*(U+1) ≤ j*(U+1)+U)
    (backward : j*(U+1) ≤ i*(U+1)+U) : i=j := by
  rcases lt_trichotomy i j with less | eq | more
  · have := Nat.mul_le_mul_right (U+1) (Nat.succ_le_of_lt less)
    rw [Nat.succ_mul] at this
    omega
  · exact eq
  · have := Nat.mul_le_mul_right (U+1) (Nat.succ_le_of_lt more)
    rw [Nat.succ_mul] at this
    omega

theorem delimiter_length (U : ℕ) : (delimiter U).length=(U+1)^2 := by
  simp [delimiter, pow_two, List.length_flatten]

def chunk (U m : ℕ) := (List.replicate m (List.replicate U C ++ [D])).flatten
theorem chunk_succ (U m : ℕ) : chunk U (m+1) = List.replicate U C ++ D::chunk U m := by
  simp [chunk,List.replicate_succ]
theorem count_marker (U m : ℕ) : (chunk U m).count D = m := by
  induction m with
  | zero => simp [chunk]
  | succ m ih => simp [chunk_succ,List.count_append,ih,List.count_replicate]

theorem marker_location (U m i : ℕ) (h : (chunk U m)[i]? = some D) :
    ∃ k, i = k*(U+1)+U := by
  induction m generalizing i with
  | zero => simp [chunk] at h
  | succ m ih =>
    rw [chunk_succ] at h
    by_cases hi : i < U
    · rw [List.getElem?_append_left (by simpa)] at h
      simp [hi] at h
    rw [List.getElem?_append_right (by simpa using le_of_not_gt hi),List.length_replicate] at h
    cases he : i-U with
    | zero => exact ⟨0,by simp; omega⟩
    | succ n =>
      rw [he,List.getElem?_cons_succ] at h
      obtain ⟨k,hk⟩ := ih n h
      exact ⟨k+1,by rw [Nat.succ_mul]; omega⟩

def Spaced (U : ℕ) (w : List Letter) := ∀ i, w[i]? = some D → U ≤ i

theorem marker_after (U : ℕ) (a s : List Letter) (hs : Spaced U s) (i : ℕ)
    (h : (a ++ delimiter U ++ s)[i]? = some D) (lo : a.length+U ≤ i+U)
    (hi : i < a.length+(delimiter U).length+U) :
    ∃ k, i = a.length+k*(U+1)+U := by
  by_cases hlt : i < (a++delimiter U).length
  · rw [List.getElem?_append_left hlt,List.getElem?_append_right (by omega)] at h
    obtain ⟨k,hk⟩ := marker_location U (U+1) _ h
    exact ⟨k,by omega⟩
  rw [List.getElem?_append_right (by omega)] at h
  have := hs _ h
  simp only [List.length_append] at *
  omega

theorem d_index (a s : List Letter) : (a ++ D::s)[a.length]? = some D := by
  rw [List.getElem?_append_right (by omega)]
  simp

theorem choose_marker (z : Alignment) (U : ℕ) (a s : List Letter)
    (hl : Ls z = a ++ delimiter U ++ s) (h : (Ls z).length ≤ eqs z + U) :
    ∃ l r, z = l ++ mark::r ∧ a.length ≤ (Ls l).length ∧
      (Ls l).length < a.length+(delimiter U).length := by
  rw [List.append_assoc] at hl
  obtain ⟨p,y,rfl,hp,hy⟩ := List.filterMap_eq_append_iff.mp hl
  obtain ⟨g,q,rfl,hg,hq⟩ := List.filterMap_eq_append_iff.mp hy
  change Ls p = a at hp
  change Ls g = delimiter U at hg
  have hm : mark ∈ g := by
    by_contra hn
    have loss := no_mark g hn
    have cg : (Ls g).count D = U+1 := by rw [hg]; exact count_marker U (U+1)
    have ep := (eqs_le p).1
    have eq := (eqs_le q).1
    simp only [left_app,List.length_append,eqs_app] at h
    omega
  obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp hm
  refine ⟨p++u,v++q,by simp,?_⟩
  simp only [left_app,left_mark] at hg
  rw [left_app,hp,←hg]
  simp only [List.length_append,List.length_cons]
  omega

theorem cut_marker (z : Alignment) (U : ℕ) (a b s t : List Letter)
    (hl : Ls z = a ++ delimiter U ++ s) (hr : Rs z = b ++ delimiter U ++ t)
    (hlen : a.length = b.length) (ht : Spaced U t)
    (h1 : (Ls z).length ≤ eqs z + U) (h2 : (Rs z).length ≤ eqs z + U) :
    ∃ l r d e, z = l ++ mark::r ∧ delimiter U = d ++ D::e ∧
      Ls l = a ++ d ∧ Rs l = b ++ d ∧ Ls r = e ++ s ∧ Rs r = e ++ t := by
  obtain ⟨l,r,rfl,lo,hi⟩ := choose_marker z U a s hl h1
  simp only [left_app,right_app,left_mark,right_mark,eqs_app,eqs_mark,List.length_append,
    List.length_cons] at h1 h2 hl hr
  have l1 := eqs_le l
  have r1 := eqs_le r
  have aa := d_index (Ls l) (Ls r)
  rw [hl,List.getElem?_append_left (by simp only [List.length_append]; omega),
    List.getElem?_append_right lo] at aa
  obtain ⟨k,hk⟩ := marker_location U (U+1) _ aa
  have bb := d_index (Rs l) (Rs r)
  rw [hr] at bb
  obtain ⟨j,hj⟩ := marker_after U b t ht (Rs l).length bb (by omega) (by omega)
  have hkj := marker_index U k j (by omega) (by omega)
  subst j
  have same : (Ls l).length = (Rs l).length := by omega
  have own : ∃ d e, delimiter U = d ++ D::e ∧ d.length = (Ls l).length - a.length := by
    obtain ⟨h,hget⟩ := List.getElem?_eq_some_iff.mp aa
    refine ⟨(delimiter U).take ((Ls l).length-a.length),(delimiter U).drop ((Ls l).length-a.length+1),?_,?_⟩
    · rw [←hget,←List.drop_eq_getElem_cons,List.take_append_drop]
    rw [List.length_take,Nat.min_eq_left (Nat.le_of_lt h)]
  obtain ⟨d,e,hd,hdlen⟩ := own
  rw [hd,←List.append_assoc,List.append_assoc (a++d),List.cons_append] at hl
  rw [hd,←List.append_assoc,List.append_assoc (b++d),List.cons_append] at hr
  obtain ⟨ha,hb⟩ := List.append_inj hl (by rw [List.length_append]; omega)
  obtain ⟨hc,hd'⟩ := List.append_inj hr (by rw [List.length_append]; omega)
  exact ⟨l,r,d,e,rfl,hd,ha,hc,(List.cons.inj hb).2,(List.cons.inj hd').2⟩
end GridSampling
