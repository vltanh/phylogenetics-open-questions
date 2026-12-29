module
public import BellmanConvex
public import BellmanSound
public import BellmanBoxes
@[expose] public section
noncomputable section
namespace FiveLeaf.Bellman

def Dom (q : Data) (i h j k : ℕ) : Prop :=
  ∀s,i≤s → s≤h → ∀e,j≤e → e<k → e<s → ∀t:ℝ,0≤t → t≤1 →
    reward (posAt q s) (lerp (posAt q e) (posAt q (e+1)) t)+lerp (valAt q e) (valAt q (e+1)) t≤valAt q s

private theorem support_formula (q : Data) (m s : ℕ) (d : 0<(q.d:ℝ)) (v : 0<(q.v:ℝ))
    (den : 0<((q.get (m+1)).pos:ℝ)-(q.get m).pos) :
    support (posAt q) (valAt q) m (posAt q s) =
    (((q.get m).ordinate:ℝ)*((q.get (m+1)).pos-(q.get m).pos)+
      ((q.get s).pos-(q.get m).pos)*((q.get (m+1)).ordinate-(q.get m).ordinate))/
      ((q.v:ℝ)*((q.get (m+1)).pos-(q.get m).pos)) := by
  unfold support slope posAt valAt
  have nz : ((q.get (m+1)).pos:ℝ)/q.d-(q.get m).pos/q.d≠0 := by
    rw [←sub_div]; exact div_ne_zero den.ne' d.ne'
  field_simp [v.ne',d.ne',den.ne',nz]

theorem pair_sound (q : Data) {n i h j k : ℕ} (np : 0<n)
    (dp : 0<(q.d:ℝ)) (vp : 0<(q.v:ℝ)) (grid : ConvexGrid (posAt q) (valAt q) n)
    (z0 : posAt q 0=0) (z1 : posAt q n=1) (hn : h≤n) (kn : k≤n)
    (test : pairCheck q n i h j k=true) : Dom q i h j k := by
  intro s il sh e jle ek es t t0 t1
  let m := middle n i h
  have mn : m<n := lt_of_le_of_lt (min_le_right ..) (by omega)
  have den : 0<((q.get (m+1)).pos:ℝ)-(q.get m).pos := by
    have inc := grid.increasing m mn
    unfold posAt at inc
    exact sub_pos.mpr ((div_lt_div_iff_of_pos_right dp).mp inc)
  let D := (q.get (m+1)).pos-(q.get m).pos
  let rise := (q.get (m+1)).ordinate-(q.get m).ordinate
  let chk := fun s => chkF q.d (q.v*D) (q.get s).pos (q.get j).pos ((q.get k).pos-(q.get j).pos)
    ((q.get m).ordinate*D+((q.get s).pos-(q.get m).pos)*rise) ((q.get j).ordinate*D) ((q.get k).ordinate*D)
  change (decide (k ≤ i) && chk i && chk h)=true at test
  simp only [Bool.and_eq_true] at test
  obtain ⟨⟨_,low⟩,high⟩ := test
  let w := lerp (posAt q e) (posAt q (e+1)) t
  obtain ⟨r,r0,r1,wr,yr⟩ := grid.destination jle ek kn t0 t1
  have check (s : ℕ) (passed : chk s=true) :
      reward (posAt q s) w+lerp (valAt q e) (valAt q (e+1)) t ≤
      support (posAt q) (valAt q) m (posAt q s) := by
    have cf := fine_cast (chkF_sound passed)
    simp only [D,rise,Int.cast_mul,Int.cast_sub,Int.cast_add] at cf
    have h := fine_sound dp (mul_pos vp den) cf r r0 r1
    rw [show (↑(q.get j).pos:ℝ)+((q.get k).pos-(q.get j).pos)=(q.get k).pos by ring] at h
    have cj (u : ℤ) : (u:ℝ)*((q.get (m+1)).pos-(q.get m).pos) /
        ((q.v:ℝ)*((q.get (m+1)).pos-(q.get m).pos))=u/q.v := by field_simp [den.ne',vp.ne']
    rw [cj,cj,←support_formula q m s dp vp den] at h
    change reward (posAt q s) (lerp (posAt q j) (posAt q k) r)+lerp (valAt q j) (valAt q k) r≤_ at h
    rw [wr] at h;exact le_trans (add_le_add le_rfl yr) h
  have loww := grid.coord_le (Nat.zero_le e) (show e≤n by omega)
  rw [z0] at loww
  have inc := grid.increasing e (by omega)
  have w0 : 0≤w := by unfold w lerp;nlinarith [mul_nonneg t0 (sub_nonneg.mpr inc.le)]
  exact grid.starting il sh hn mn w0 (z1 ▸ grid.coord_le hn le_rfl) (check i low) (check h high)

theorem checkBox_sound (q : Data) (n : ℕ) (np : 0<n) (dp : 0<(q.d:ℝ)) (vp : 0<(q.v:ℝ))
    (grid : ConvexGrid (posAt q) (valAt q) n) (z0 : posAt q 0=0) (z1 : posAt q n=1)
    (depth i h j k bits : ℕ) (hn : h≤n) (kn : k≤n)
    (tested : (checkBox q n depth i h j k bits).1=true) : Dom q i h j k := by
  induction depth generalizing i h j k bits with
  | zero => simp [checkBox] at tested
  | succ d ih =>
    intro s is sh e je ek es t t0 t1
    simp only [checkBox] at tested
    split at tested
    · omega
    split at tested
    · exact pair_sound q np dp vp grid z0 z1 hn kn tested s is sh e je ek es t t0 t1
    split at tested
    · split at tested
      · rename_i left
        by_cases b : s≤(i+h)/2
        · exact ih _ _ _ _ _ (by omega) kn left s is b e je ek es t t0 t1
        · exact ih _ _ _ _ _ hn kn tested s (by omega) sh e je ek es t t0 t1
      · contradiction
    · split at tested
      · rename_i left
        by_cases b : e<(j+k)/2
        · exact ih _ _ _ _ _ hn (by omega) left s is sh e je b es t t0 t1
        · exact ih _ _ _ _ _ hn kn tested s is sh e (by omega) ek es t t0 t1
      · contradiction

end FiveLeaf.Bellman
