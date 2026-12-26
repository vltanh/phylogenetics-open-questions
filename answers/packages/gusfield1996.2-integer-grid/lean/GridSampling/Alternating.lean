module
public import GridSampling.Capacity

/-! An alternating block cannot earn a match without a shift. -/
@[expose] public noncomputable section
namespace GridSampling
open Letter

def diag (w : List Letter) := w.map (fun a => pair a a)
@[simp] theorem diag_append (u v : List Letter) : diag (u ++ v) = diag u ++ diag v :=
  List.map_append
@[simp] theorem diag_length (u : List Letter) : (diag u).length = u.length := by simp [diag]
@[simp] theorem diag_score (m : Bool) {u : List Letter} (h : Guard u) :
    raw m (diag u) = base m u := by
  induction u with
  | nil => rfl
  | cons c u ih =>
    have hs := ih (fun a ha => h a (by simp [ha]))
    change raw m (pair c c :: diag u) = _
    rw [raw_cons,hs,base_cons]
    rcases h c (by simp) with rfl|rfl <;> cases m <;> rfl

theorem alternating_length (j : ℕ) (side : Bool) : (word j side).length=2*j+1 := by
  cases side <;> simp [word, List.length_flatten] <;> omega

theorem word_aux (j : ℕ) :
    (word j false).count A = j ∧ (word j true).count B = j ∧
    base false (word j false) = 0 ∧ base false (word j true) = 0 ∧
    raw false (List.zipWith pair (word j true) (word j false)) = 0 := by
  induction j with
  | zero => decide
  | succ j ih =>
    have e : word (j+1) true = A::B::word j true := by simp [word,List.replicate_succ]
    have f : word (j+1) false = B::A::word j false := by simp [word,List.replicate_succ]
    obtain ⟨h1,h2,h3,h4,h5⟩ := ih
    simp [e,f,h1,h2,h3,h4,h5,credit,show reward false (pair A B) = 0 from rfl,
      show reward false (pair B A) = 0 from rfl]

theorem ungapped (z : Alignment) (h : (Ls z).length = z.length) (h' : (Rs z).length = z.length) :
    z = List.zipWith pair (Ls z) (Rs z) := by
  induction z with
  | nil => rfl
  | cons c z ih =>
    have ll : (Ls z).length ≤ z.length := List.length_filterMap_le _ _
    have rr : (Rs z).length ≤ z.length := List.length_filterMap_le _ _
    rcases c with ⟨_ | a,_ | b⟩ <;> simp [Ls,Rs] at h h' ll rr
    · omega
    · omega
    · omega
    exact congrArg (pair a b :: ·) (ih (by simpa [Ls] using h) (by simpa [Rs] using h'))

theorem zip_diag (w : List Letter) : List.zipWith pair w w = diag w := by
  induction w with
  | nil => rfl
  | cons c w ih => exact congrArg (pair c c :: ·) ih

theorem alternating_upper {z : Alignment} {u v : List Letter} {j : ℕ}
    (hu : Guard u) (hv : Guard v) (hl : Ls z = u ++ word j true ++ v)
    (hr : Rs z = u ++ word j false ++ v) (good : (none,none) ∉ z) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    net false x y z false false ≤ (base false u:ℝ) + base false v + max 0 (2*((j:ℝ)-x-y)) := by
  have same : (Ls z).length = (Rs z).length := by rw [hl,hr]; simp [alternating_length]
  obtain ⟨h1,h2,h3,h4,h5⟩ := word_aux j
  by_cases hs : (Ls z).length < z.length
  · have rawB : raw false z ≤ base false u + base false v + 2*j := by
      have hc := raw_cap false z
      have hp := caps z
      rw [hl,hr] at hc hp
      obtain ⟨ua,ub⟩ := guard_AB hu
      obtain ⟨va,vb⟩ := guard_AB hv
      simp [h1,h2,ua,ub,va,vb] at hp
      simp [bonus,h3,h4] at hc
      omega
    have hr' : (raw false z:ℝ) ≤ (base false u:ℝ) + base false v + 2*j := by exact_mod_cast rawB
    have hf := fee_lower z x y hy good same hs
    have hgap : (1:ℝ) ≤ ((z.length - (Ls z).length:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ _ by omega : 1 ≤ z.length - (Ls z).length)
    change (raw false z:ℝ) - gapScore x y .aligned z ≤ _
    nlinarith [le_max_right 0 (2*((j:ℝ)-x-y))]
  have ll : (Ls z).length ≤ z.length := List.length_filterMap_le _ _
  have e := ungapped z (by omega) (by omega)
  rw [hl,hr,List.append_assoc,List.append_assoc,List.zipWith_append rfl,
    List.zipWith_append (by simp [alternating_length]),zip_diag,zip_diag] at e
  apply (net_le hx hy false z false false).trans
  rw [e,raw_app,raw_app,diag_score false hu,diag_score false hv,h5]
  simp only [Nat.cast_add,Nat.cast_zero]
  linarith [le_max_left 0 (2*((j:ℝ)-x-y))]
end GridSampling
