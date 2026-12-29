module
public import BellmanUpper
@[expose] public section
noncomputable section
namespace FiveLeaf.Bellman

def lerp (a b t : ℝ) := (1-t)*a+t*b

theorem pow_chord {a b t : ℝ} (ha : 0≤a) (hb : 0≤b) (lo : 0≤t) (hi : t≤1) (k : ℕ) :
    (lerp a b t)^k ≤ lerp (a^k) (b^k) t := by
  simpa only [lerp,smul_eq_mul] using (convexOn_pow (𝕜:=ℝ) k).2 ha hb (sub_nonneg.mpr hi) lo
    (show 1-t+t=1 by ring)

theorem exit_chord {a b t : ℝ} (ha : 0≤a) (hb : 0≤b) (lo : 0≤t) (hi : t≤1) :
    exitReward (lerp a b t)≤lerp (exitReward a) (exitReward b) t := by
  have eq (r : ℝ) : 16*exitReward r = r^5+24*r^4+216*r^3+864*r^2+1296*r := by unfold exitReward;ring
  have aux := fun k => pow_chord ha hb lo hi k
  have h := add_le_add (aux 5) <| add_le_add (mul_le_mul_of_nonneg_left (aux 4) (by norm_num : (0:ℝ)≤24))
    <| add_le_add (mul_le_mul_of_nonneg_left (aux 3) (by norm_num : (0:ℝ)≤216)) (mul_le_mul_of_nonneg_left (aux 2) (by norm_num : (0:ℝ)≤864))
  unfold lerp exitReward at *
  nlinarith only [h]

theorem reward_chord {a b w t : ℝ} (aa : a≤1) (bb : b≤1) (hw : 0≤w) (lo : 0≤t) (hi : t≤1) :
    reward (lerp a b t) w≤lerp (reward a w) (reward b w) t := by
  have h := fun k => pow_chord (sub_nonneg.mpr aa) (sub_nonneg.mpr bb) lo hi k
  have c2 : 0≤8*w^2+21*w+6 := by positivity
  have c3 : 0≤5*w+8 := by positivity
  have h' := mul_le_mul_of_nonneg_left (add_le_add (h 4)
    (add_le_add (mul_le_mul_of_nonneg_left (h 3) c3) (mul_le_mul_of_nonneg_left (h 2) c2)))
    (show 0≤6+w by linarith)
  unfold lerp reward at *;nlinarith only [h']

/-- The mesh fixes left and right endpoint values. A cell check tests all real destinations
inside that cell against a single starting grid point to its right. -/
structure Mesh (X Y : ℕ → ℝ) (n : ℕ) : Prop where
  positive : 0<n
  first : X 0=0
  last : X n=1
  inc : ∀i<n,X i<X (i+1)
  exitNodes : ∀i≤n,exitReward (X i)≤Y i
  cells : ∀i≤n,∀j < i,∀t,0≤t → t≤1 →
    reward (X i) (lerp (X j) (X (j+1)) t)+lerp (Y j) (Y (j+1)) t≤Y i

theorem Mesh.mono {X Y n} (m : Mesh X Y n) {i j : ℕ} (ij : i≤j) (bound : j≤n) : X i≤X j := by
  induction j with
  | zero => have := Nat.eq_zero_of_le_zero ij; simp [this]
  | succ j ih => by_cases l : i≤j
                 · exact (ih l (by omega)).trans (m.inc j (by omega)).le
                 · have e : i=j+1 := by omega
                   rw [e]

theorem Mesh.coord {X Y n} (m : Mesh X Y n) {i} (iN : i≤n) : 0≤X i ∧ X i≤1 := by
  exact ⟨m.first ▸ m.mono (Nat.zero_le i) iN,m.last ▸ m.mono iN le_rfl⟩

theorem Mesh.cover {X Y n} (m : Mesh X Y n) {z : ℝ} (lo : 0≤z) (hi : z≤1) :
    ∃i<n,X i≤z ∧ z≤X (i+1) := by
  have go (k : ℕ) (kp : 0<k) (kb : k≤n) (hk : z≤X k) : ∃i<k,X i≤z ∧ z≤X (i+1) := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases fits : z≤X k
      · by_cases e : k=0
        · subst k;exact ⟨0,by omega,m.first ▸ lo,hk⟩
        · obtain ⟨i,low,tl,tr⟩ := ih (by omega) (by omega) fits
          exact ⟨i,by omega,tl,tr⟩
      · exact ⟨k,by omega,le_of_not_ge fits,hk⟩
  exact go n m.positive le_rfl (m.last ▸ hi)

def position (X : ℕ → ℝ) (i : ℕ) (z : ℝ) := (z-X i)/(X (i+1)-X i)
def line (X Y : ℕ → ℝ) (i : ℕ) (z : ℝ) := lerp (Y i) (Y (i+1)) (position X i z)

theorem position_spec {X : ℕ → ℝ} {i : ℕ} {z : ℝ} (inc : X i<X (i+1))
    (lo : X i≤z) (hi : z≤X (i+1)) :
    0≤position X i z ∧ position X i z≤1 ∧ lerp (X i) (X (i+1)) (position X i z)=z := by
  have p := sub_pos.mpr inc
  unfold position lerp
  exact ⟨div_nonneg (sub_nonneg.mpr lo) p.le,(div_le_one p).mpr (by linarith),by field_simp; ring⟩

theorem line_left {X Y : ℕ → ℝ} (i : ℕ) : line X Y i (X i)=Y i := by simp [line,position,lerp]
theorem line_right {X Y : ℕ → ℝ} {i : ℕ} (inc : X i<X (i+1)) : line X Y i (X (i+1))=Y (i+1) := by
  simp [line,position,lerp,(sub_pos.mpr inc).ne']
theorem line_lerp (X Y : ℕ → ℝ) (i : ℕ) (a b t : ℝ) : line X Y i (lerp a b t)=lerp (line X Y i a) (line X Y i b) t := by
  unfold line lerp position;ring

def envelope {X Y n} (m : Mesh X Y n) (z : ℝ) := if h : 0≤z ∧ z≤1 then
  line X Y (Classical.choose (m.cover h.1 h.2)) z else 0

theorem envelope_spec {X Y n} (m : Mesh X Y n) {z : ℝ} (lo : 0≤z) (hi : z≤1) :
    ∃i<n,X i≤z ∧ z≤X (i+1) ∧ envelope m z=line X Y i z := by
  let i := Classical.choose (m.cover lo hi)
  obtain ⟨a,b,c⟩ := Classical.choose_spec (m.cover lo hi)
  exact ⟨i,a,b,c,by simp [envelope,lo,hi,i]⟩

private theorem affine_dom {X Y : ℕ → ℝ} {i : ℕ} {a b w z L : ℝ} (ll : a≤z) (rr : z≤b)
    (b1 : b≤1) (w0 : 0≤w) (l : reward a w+L≤line X Y i a) (r : reward b w+L≤line X Y i b) :
    reward z w+L≤line X Y i z := by
  by_cases e : a=b
  · have q : a=z := by linarith
    rwa [←q]
  have gap : 0<b-a := sub_pos.mpr (lt_of_le_of_ne (ll.trans rr) e)
  let t := (z-a)/(b-a)
  have p : 0≤t := div_nonneg (sub_nonneg.mpr ll) gap.le
  have q : t≤1 := (div_le_one gap).mpr (by linarith)
  have ez : lerp a b t=z := by unfold lerp t;field_simp;ring
  have hh := reward_chord (ll.trans (rr.trans b1)) b1 w0 p q
  show reward z w+L≤line X Y i z
  rw [←ez,line_lerp]
  have kl := mul_le_mul_of_nonneg_left l (sub_nonneg.mpr q)
  have kr := mul_le_mul_of_nonneg_left r p
  unfold lerp at hh ⊢;nlinarith only [hh,kl,kr]

theorem mesh_super {X Y n} (m : Mesh X Y n) : Super (envelope m) := by
  constructor
  · intro z lo hi
    obtain ⟨i,inside,l,r,eq⟩ := envelope_spec m lo hi
    obtain ⟨p,q,ez⟩ := position_spec (m.inc i inside) l r
    have ec := exit_chord (m.coord (show i≤n by omega)).1 (m.coord (show i+1≤n by omega)).1 p q
    rw [ez] at ec
    rw [eq]
    have l' := mul_le_mul_of_nonneg_left (m.exitNodes i (by omega)) (sub_nonneg.mpr q)
    have r' := mul_le_mul_of_nonneg_left (m.exitNodes (i+1) (by omega)) p
    unfold line lerp at *;linarith
  · intro z w w0 wz z1
    by_cases e : w=z
    · subst z;simp [reward]
    obtain ⟨i,ii,zi,zr,eu⟩ := envelope_spec m (w0.trans wz) z1
    obtain ⟨j,jj,wi,wr,ev⟩ := envelope_spec m w0 (wz.trans z1)
    have cmp : j ≤ i := by
      by_contra! no
      have h := m.mono (show i+1≤j by omega) (show j≤n by omega)
      exact e (le_antisymm wz (zr.trans (h.trans wi)))
    obtain ⟨p,q,ew⟩ := position_spec (m.inc j jj) wi wr
    have nd (k : ℕ) (kN : k≤n) (lt : j<k) : reward (X k) w+line X Y j w≤Y k := by
      have ck := m.cells k kN j lt _ p q
      simpa only [ew,line] using ck
    rw [eu,ev]
    have ndR := nd (i+1) (by omega) (by omega)
    rw [←line_right (Y:=Y) (m.inc i ii)] at ndR
    have one := (m.coord (show i+1≤n by omega)).2
    by_cases eq : j=i
    · subst j; exact affine_dom wz zr one w0 (by simp [reward]) ndR
    · have ndL := nd i (by omega) (by omega)
      rw [←line_left (X:=X) (Y:=Y) i] at ndL
      exact affine_dom zi zr one w0 ndL ndR

theorem envelope_one {X Y n} (m : Mesh X Y n) : envelope m 1=Y n := by
  obtain ⟨i,ii,_,high,e⟩ := envelope_spec m (by norm_num : (0:ℝ)≤1) le_rfl
  have eq : i+1=n := by
    by_contra! wrong
    have a := m.inc (i+1) (by omega)
    have b := (m.coord (show i+1+1≤n by omega)).2
    linarith
  rw [e,←m.last,←eq,line_right (m.inc i ii)]

end FiveLeaf.Bellman
