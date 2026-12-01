module
public import BellmanMesh
@[expose] public section
noncomputable section
namespace FiveLeaf.Bellman

def slope (X Y : ℕ → ℝ) (i : ℕ) := (Y (i+1)-Y i)/(X (i+1)-X i)

structure ConvexGrid (X Y : ℕ → ℝ) (n : ℕ) : Prop where
  increasing : ∀i<n,X i<X (i+1)
  slopes : ∀i,i+1<n → slope X Y i≤slope X Y (i+1)

theorem sequence_mono {f : ℕ → ℝ} {n : ℕ} (steps : ∀i<n,f i≤f (i+1)) {a b : ℕ}
    (ab : a≤b) (bn : b≤n) : f a≤f b := by
  induction b with
  | zero => have e : a=0 := by omega
            simp [e]
  | succ b ih => by_cases u : a≤b
                 · exact (ih u (by omega)).trans (steps b (by omega))
                 · have e : a=b+1 := by omega
                   rw [e]

theorem ConvexGrid.coord_le {X Y n} (m : ConvexGrid X Y n) {i j : ℕ} (a : i≤j) (b : j≤n) :
    X i≤X j := sequence_mono (fun t h => (m.increasing t h).le) a b

theorem ConvexGrid.coord_lt {X Y n} (m : ConvexGrid X Y n) {i j : ℕ} (a : i<j) (b : j≤n) :
    X i<X j := (m.increasing i (by omega)).trans_le (m.coord_le (by omega : i+1≤j) b)

theorem ConvexGrid.slope_le {X Y n} (m : ConvexGrid X Y n) {i j : ℕ} (a : i≤j) (b : j<n) :
    slope X Y i≤slope X Y j := sequence_mono (n:=n-1) (fun t h => m.slopes t (by omega)) a (by omega)

/-- A supporting line to the convex polygonal function at a mesh edge. -/
def support (X Y : ℕ → ℝ) (k : ℕ) (x : ℝ) := Y k+(x-X k)*slope X Y k

theorem support_lerp (X Y : ℕ → ℝ) (k : ℕ) (a b t : ℝ) :
    support X Y k (lerp a b t)=lerp (support X Y k a) (support X Y k b) t := by
  unfold support lerp;ring

theorem support_left (X Y : ℕ → ℝ) (k : ℕ) : support X Y k (X k)=Y k := by simp [support]
theorem support_right {X Y n} (m : ConvexGrid X Y n) {k : ℕ} (kn : k<n) :
    support X Y k (X (k+1))=Y (k+1) := by
  unfold support slope;field_simp [(sub_pos.mpr (m.increasing k kn)).ne'];ring

theorem ConvexGrid.support_node {X Y n} (m : ConvexGrid X Y n) {k : ℕ} (kn : k<n)
    {j : ℕ} (jn : j≤n) : support X Y k (X j)≤Y j := by
  let gap := fun t => Y t-support X Y k (X t)
  have inc (t : ℕ) (tn : t<n) : gap (t+1)-gap t =
      (X (t+1)-X t)*(slope X Y t-slope X Y k) := by
    have nz := (sub_pos.mpr (m.increasing t tn)).ne'
    have id : (X (t+1)-X t)*slope X Y t=Y (t+1)-Y t := by unfold slope;field_simp
    unfold gap support;linarith only [id]
  have same : gap k=0 := by simp [gap,support_left]
  by_cases side : k≤j
  · have mono (t : ℕ) (h : t<n-k) : gap (k+t)≤gap (k+(t+1)) := by
      have z := inc (k+t) (by omega)
      have q := mul_nonneg (sub_nonneg.mpr (m.increasing (k+t) (by omega)).le)
        (sub_nonneg.mpr (m.slope_le (show k≤k+t by omega) (show k+t<n by omega)))
      change gap (k+t)≤gap ((k+t)+1)
      linarith
    have g := sequence_mono (f:=fun t => gap (k+t)) mono (show 0≤j-k by omega) (show j-k≤n-k by omega)
    simpa [gap,support_left,Nat.add_sub_of_le side] using g
  · have mono (t : ℕ) (h : t<k) : -gap t≤ -gap (t+1) := by
      have z := inc t (by omega)
      have q := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (m.increasing t (by omega)).le)
        (sub_nonpos.mpr (m.slope_le (show t≤k by omega) kn))
      linarith
    have g := sequence_mono (f:=fun t => -gap t) mono (show j≤k by omega) le_rfl
    rw [same] at g;unfold gap at g;linarith

/-- Dominating an entire destination range by the chord between its outer nodes. -/
theorem ConvexGrid.destination {X Y n} (m : ConvexGrid X Y n) {j k t : ℕ}
    (jt : j≤t) (tk : t<k) (kn : k≤n) {u : ℝ} (u0 : 0≤u) (u1 : u≤1) :
    let w := lerp (X t) (X (t+1)) u
    ∃r,0≤r ∧ r≤1 ∧ lerp (X j) (X k) r=w ∧
        lerp (Y t) (Y (t+1)) u ≤ lerp (Y j) (Y k) r := by
  dsimp only
  let w := lerp (X t) (X (t+1)) u
  have jtk := m.coord_lt (show j<k by omega) kn
  have l := m.coord_le jt (show t≤n by omega)
  have r := m.coord_le (show t+1≤k by omega) kn
  have inc := m.increasing t (by omega)
  have wl : X j≤w := by unfold w lerp;nlinarith [mul_nonneg u0 (sub_nonneg.mpr inc.le)]
  have wh : w≤X k := by unfold w lerp;nlinarith [mul_nonneg (sub_nonneg.mpr u1) (sub_nonneg.mpr inc.le)]
  let p := (w-X j)/(X k-X j)
  have den := sub_pos.mpr jtk
  have p0 : 0≤p := div_nonneg (sub_nonneg.mpr wl) den.le
  have p1 : p≤1 := (div_le_one den).mpr (by linarith)
  have ee : lerp (X j) (X k) p=w := by unfold lerp p;field_simp;ring
  refine ⟨p,p0,p1,ee,?_⟩
  have a := mul_le_mul_of_nonneg_left (m.support_node (k:=t) (by omega) (j:=j) (by omega)) (sub_nonneg.mpr p1)
  have b := mul_le_mul_of_nonneg_left (m.support_node (k:=t) (by omega) (j:=k) kn) p0
  have id : lerp (support X Y t (X j)) (support X Y t (X k)) p=lerp (Y t) (Y (t+1)) u := by
    rw [←support_lerp,ee,support_lerp,support_left,support_right m (by omega)]
  unfold lerp at id ⊢;linarith

/-- A starting range is certified by a supporting line of the ordinate table. -/
theorem ConvexGrid.starting {X Y n} (m : ConvexGrid X Y n) {i h j a : ℕ} (ij : i≤j) (jh : j≤h)
    (hn : h≤n) (an : a<n) {w L : ℝ} (w0 : 0≤w) (one : X h≤1)
    (left : reward (X i) w+L≤support X Y a (X i))
    (right : reward (X h) w+L≤support X Y a (X h)) : reward (X j) w+L≤Y j := by
  apply le_trans _ (m.support_node an (show j≤n by omega))
  by_cases eq : i=h
  · have jj : i=j := by omega
    rwa [←jj]
  have den := sub_pos.mpr (m.coord_lt (show i<h by omega) hn)
  let t := (X j-X i)/(X h-X i)
  have low := m.coord_le ij (show j≤n by omega)
  have high := m.coord_le jh hn
  have t0 : 0≤t := div_nonneg (sub_nonneg.mpr low) den.le
  have t1 : t≤1 := (div_le_one den).mpr (by linarith)
  have eq : lerp (X i) (X h) t=X j := by unfold lerp t;field_simp;ring
  have ch := reward_chord (low.trans (high.trans one)) one w0 t0 t1
  have l := mul_le_mul_of_nonneg_left left (sub_nonneg.mpr t1)
  have r := mul_le_mul_of_nonneg_left right t0
  rw [←eq,support_lerp]
  unfold lerp at *;nlinarith only [ch,l,r]

end FiveLeaf.Bellman
