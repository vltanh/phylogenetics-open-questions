module
public import FiveLeaf
@[expose] public section
open LeafGrowth
noncomputable section
namespace FiveLeaf

/-- A terminal block of size x, continued by balanced splits. -/
def base (N x : ℝ) : ℝ := N*x^4/14-x^5/15

def gain (N a b : ℝ) : ℝ := a*b*(a-b)^2*(7*(a+b)-6*N)/21

theorem gain_identity (N a b : ℝ) :
    (N-(a+b))*a^2*b^2 + base N a + base N b = base N (a+b)+gain N a b := by
  unfold base gain; ring

theorem base_bounds {N x : ℝ} (h : 0≤x) (hN : x≤N) : 0≤base N x ∧ base N x≤N*x^4 := by
  have p := mul_nonneg (sub_nonneg.mpr hN) (pow_nonneg h 4)
  have q := pow_nonneg h 5
  unfold base; constructor <;> nlinarith

theorem gain_nonpos {N a b : ℝ} (ha : 0≤a) (hb : 0≤b) (h : 7*(a+b)≤6*N) :
    gain N a b≤0 := by
  unfold gain
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)) (by linarith)) (by norm_num)

/-- A terminal stores an arbitrary positive integral mass, represented by a seed tree. -/
inductive Plan | block (T : Tree) | fork (a b : Plan)

def collapse : Plan → Tree
  | .block t => t
  | .fork a b => .node (collapse a) (collapse b)

def size (p : Plan) := mass (collapse p)

@[simp] theorem size_block (t : Tree) : size (.block t)=mass t := rfl
@[simp] theorem size_fork (a b : Plan) : size (.fork a b)=size a+size b := by simp [size,collapse]
@[simp] theorem mass_collapse (p : Plan) : mass (collapse p)=size p := rfl
theorem size_pos (p : Plan) : 0<size p := mass_pos _

def value (N : ℝ) : Plan → ℝ
  | .block t => base N (mass t)
  | .fork a b => (N-(size a+size b))*(size a)^2*(size b)^2 + value N a + value N b

theorem small_subtree (p : Plan) (N : ℝ) (small : 7*size p≤6*N) : value N p≤base N (size p) := by
  induction p with
  | block => exact le_rfl
  | fork a b ha hb =>
    rw [size_fork] at small ⊢
    have pa := size_pos a
    have pb := size_pos b
    have na := ha (by linarith)
    have nb := hb (by linarith)
    have g := gain_nonpos pa.le pb.le small
    have id := gain_identity N (size a) (size b)
    unfold value; linarith

/-- Along a spine, one daughter at each branching point is a balanced block. -/
inductive Spine : Plan → Prop
  | block (t) : Spine (.block t)
  | left (t) {p} (s : Spine p) : Spine (.fork (.block t) p)
  | right (t) {p} (s : Spine p) : Spine (.fork p (.block t))

/-- Every weighted skeleton is dominated by a spine of the same integral size. -/
theorem spine_dominates (p : Plan) (N : ℝ) (fits : size p≤N) :
    ∃ q, Spine q ∧ size q=size p ∧ value N p≤value N q := by
  induction p with
  | block t => exact ⟨_,.block t,rfl,le_rfl⟩
  | fork a b ha hb =>
    rw [size_fork] at fits
    have pa := size_pos a
    have pb := size_pos b
    by_cases sm : 7*size a≤6*N
    · obtain ⟨q,sp,sz,val⟩ := hb (by linarith)
      refine ⟨_,.left (collapse a) sp,by simp [sz],?_⟩
      have small := small_subtree a N sm
      simp only [value,size_block,mass_collapse,sz]; change _ ≤ _ + base N (size a) + _
      linarith
    · obtain ⟨q,sp,sz,val⟩ := ha (by linarith)
      refine ⟨_,.right (collapse b) sp,by simp [sz],?_⟩
      have small := small_subtree b N (by linarith)
      simp only [value,size_block,mass_collapse,sz]; change _ ≤ _ + _ + base N (size b)
      linarith

/-- Replacing each singleton of a finite host by a block gives its weighted skeleton. -/
def skeleton : Tree → Plan
  | .leaf => .block .leaf
  | .node a b => .fork (skeleton a) (skeleton b)

@[simp] theorem collapse_skeleton (t : Tree) : collapse (skeleton t)=t := by
  induction t <;> simp [skeleton,collapse, *]
@[simp] theorem size_skeleton (t : Tree) : size (skeleton t)=mass t := by simp [size]

/-- Ordered pairs sampled with replacement within each side of the quartet split. -/
def raw (N : ℝ) : Tree → ℝ
  | .leaf => 0
  | .node a b => (N-(mass a+mass b))*(mass a)^2*(mass b)^2 + raw N a + raw N b

theorem counts_sandwich (N : ℝ) (t : Tree) (h : mass t≤N) :
    exact N t ≤ raw N t ∧ raw N t - exact N t ≤ N*(mass t)^3/3 := by
  induction t with
  | leaf => simp [raw,exact_leaf] at *; linarith
  | node a b ha hb =>
    simp only [mass_node] at h ⊢
    have pa := mass_one_le a
    have pb := mass_one_le b
    obtain ⟨a₁,a₂⟩ := ha (by linarith)
    obtain ⟨b₁,b₂⟩ := hb (by linarith)
    rw [exact_node];simp only [raw,mass_node]
    have key : (mass a)^2*(mass b)^2-(mass a*(mass a-1))*(mass b*(mass b-1)) =
        mass a*mass b*(mass a+mass b-1) := by ring
    have hm : 0 ≤ mass a*mass b := mul_nonneg (by linarith) (by linarith)
    have pos := mul_nonneg (sub_nonneg.mpr h)
      (mul_nonneg hm (show 0≤mass a+mass b-1 by linarith))
    have e1 := mul_nonneg (show 0≤mass a+mass b by linarith)
      (mul_nonneg hm (show 0≤mass a+mass b-1 by linarith))
    have e2 := mul_nonneg (show 0≤N by linarith) hm
    constructor <;> nlinarith

theorem raw_bounds (N : ℝ) (t : Tree) (h : mass t≤N) : 0≤raw N t ∧ raw N t≤N*(mass t)^4 := by
  induction t with
  | leaf => simp [raw] at *;linarith
  | node a b ha hb =>
    simp only [mass_node] at h ⊢
    have pa := (mass_pos a).le
    have pb := (mass_pos b).le
    have pN : 0≤N := by linarith
    obtain ⟨a₁,a₂⟩ := ha (by linarith)
    obtain ⟨b₁,b₂⟩ := hb (by linarith)
    simp only [raw]
    constructor
    · have pp := mul_nonneg (mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (mass a))) (sq_nonneg (mass b))
      linarith
    · have pp : 0≤N*(4*(mass a)^3*mass b+5*(mass a)^2*(mass b)^2+4*mass a*(mass b)^3) := by positivity
      have qq : 0≤(mass a+mass b)*(mass a)^2*(mass b)^2 := by positivity
      linarith only [a₂,b₂,show (N-(mass a+mass b))*(mass a)^2*(mass b)^2 +
        N*(mass a)^4+N*(mass b)^4≤N*(mass a+mass b)^4 by nlinarith only [pp,qq]]

theorem raw_le_skeleton (N : ℝ) (t : Tree) (h : mass t≤N) : raw N t ≤ value N (skeleton t) := by
  induction t with
  | leaf => exact (base_bounds (mass_pos _).le h).1
  | node a b ha hb =>
    simp only [mass_node] at h
    have pa := mass_pos a
    have pb := mass_pos b
    simp only [skeleton,value,size_skeleton,raw]
    linarith [ha (by linarith),hb (by linarith)]

end FiveLeaf
