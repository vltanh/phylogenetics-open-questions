module
public import GridSampling.Alternating
public import GridSampling.Pam

/-! Cutting at a marker in each delimiter gives a sum of local score bounds. -/
@[expose] public noncomputable section
namespace GridSampling
open Letter

def letters (m : Bool) := if m then pamWord else word
def peak (m : Bool) (x y : ℝ) (j : ℕ) :=
  if m then max (44*(j:ℝ)) (50*(j:ℝ)-2*j*x-2*y) else max 0 (2*((j:ℝ)-x-y))
def aft (m : Bool) (g : List Letter) (js : List ℕ) (b : Bool) :=
  (js.map (fun j => letters m j b ++ g)).flatten
def total (m : Bool) (g : List Letter) (js : List ℕ) (x y : ℝ) :=
  (js.length:ℝ)*base m g + (js.map (peak m x y)).sum

theorem letters_length (m : Bool) (j : ℕ) :
    (letters m j true).length = (letters m j false).length := by
  cases m <;> simp [letters,alternating_length,pamWord]
  omega

theorem separated (m b : Bool) (U : ℕ) (js : List ℕ) :
    Spaced U (aft m (delimiter U) js b) := by
  intro i hi
  cases js with
  | nil => simp [aft] at hi
  | cons j js =>
    change ((letters m j b ++ delimiter U) ++ aft m (delimiter U) js b)[i]? = some D at hi
    rw [List.append_assoc,show delimiter U = List.replicate U C ++ D::chunk U U from chunk_succ U U,List.append_assoc (List.replicate U C)] at hi
    by_cases h : i < (letters m j b).length
    · rw [List.getElem?_append_left h] at hi
      have hd := List.mem_of_getElem? hi
      cases m <;> cases b <;> simp [letters,pamWord,word,List.mem_flatten] at hd
    rw [List.getElem?_append_right (by omega)] at hi
    by_contra hn
    rw [List.getElem?_append_left (by simp; omega)] at hi
    have := List.mem_of_getElem? hi
    simp at this

@[simp] theorem aft_cons (m b : Bool) (g : List Letter) (j : ℕ) (js : List ℕ) :
    aft m g (j::js) b = (letters m j b ++ g) ++ aft m g js b := rfl

theorem total_cons (m : Bool) (g : List Letter) (j : ℕ) (js : List ℕ) (x y : ℝ) :
    total m g (j::js) x y = (base m g:ℝ) + peak m x y j + total m g js x y := by
  simp [total]; ring

theorem block_cap {z : Alignment} {u v : List Letter} {j : ℕ} {m : Bool}
    (hu : Guard u) (hv : Guard v)
    (hl : Ls z = u ++ letters m j true ++ v) (hr : Rs z = u ++ letters m j false ++ v)
    (good : (none,none) ∉ z) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    net m x y z false false ≤ (base m u:ℝ) + base m v + peak m x y j := by
  cases m
  · exact alternating_upper hu hv hl hr good hx hy
  exact pam_upper hu hv hl hr good hx hy

theorem aft_bound (m b : Bool) (U : ℕ) (js : List ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (z : Alignment) (e : List Letter) (hg : Guard e)
    (ok : valid z (e ++ aft m (delimiter U) js true) (e ++ aft m (delimiter U) js false))
    (bl : (Ls z).length ≤ eqs z + U) (br : (Rs z).length ≤ eqs z + U) :
    net m x y z false b ≤ base m e + total m (delimiter U) js x y := by
  induction js generalizing z e with
  | nil =>
    simp [total]
    exact guard_only (w:=e) (by simpa [aft,Ls] using ok.1) (by simpa [aft,Rs] using ok.2.1)
      hg hx hy m false b
  | cons j js ih =>
    obtain ⟨hl,hr,hn⟩ := ok
    rw [aft_cons,←List.append_assoc,←List.append_assoc] at hl hr
    obtain ⟨l,r,d,f,rfl,hd,h1,h2,h3,h4⟩ := cut_marker z U _ _ _ _ hl hr
      (by simp [letters_length]) (separated m false U js) bl br
    obtain ⟨gd,gf⟩ := guard_parts hd
    have hlb := block_cap hg gd h1 h2 (by intro h; exact hn (by simp [h])) hx hy
    have hle := eqs_le l
    simp only [left_app,left_mark,right_app,right_mark,eqs_app,eqs_mark,List.length_append,
      List.length_cons] at bl br
    have hrb := ih r f gf ⟨h3,h4,by intro h; exact hn (by simp [h])⟩ (by omega) (by omega)
    rw [net_cut,total_cons,hd,base_app,base_cons]
    rw [hd] at hrb
    push_cast
    linarith

theorem global_bound (m b : Bool) (U : ℕ) (js : List ℕ) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (z : Alignment)
    (ok : valid z (delimiter U ++ aft m (delimiter U) js true)
      (delimiter U ++ aft m (delimiter U) js false))
    (bl : (Ls z).length ≤ eqs z + U) (br : (Rs z).length ≤ eqs z + U) :
    net m x y z b b ≤ base m (delimiter U) + total m (delimiter U) js x y := by
  obtain ⟨l,r,d,e,rfl,hd,h1,h2,h3,h4⟩ := cut_marker z U [] [] _ _
    (by simpa [Ls] using ok.1) (by simpa [Rs] using ok.2.1) rfl (separated m false U js) bl br
  obtain ⟨gd,ge⟩ := guard_parts hd
  have hlb := guard_only h1 h2 gd hx hy m b false
  rw [List.nil_append] at hlb
  have hle := eqs_le l
  simp only [left_app,left_mark,right_app,right_mark,eqs_app,eqs_mark,List.length_append,
    List.length_cons] at bl br
  have hrb := aft_bound m b U js hx hy r e ge ⟨h3,h4,by intro h; exact ok.2.2 (by simp [h])⟩
    (by omega) (by omega)
  rw [net_cut,hd,base_app,base_cons]
  rw [hd] at hrb
  push_cast
  linarith
end GridSampling
