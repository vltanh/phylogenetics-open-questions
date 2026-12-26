module
public import MetricPieces.Chain
@[expose] public noncomputable section
namespace MetricPieces
open Finset

private theorem pairs (a b c d e f : ℝ)
    (p : min c f ≤ a) (q : min e d ≤ a) (r : min c e ≤ b) (s : min f d ≤ b) :
    min (c+d) (e+f) ≤ a+b := by
  by_contra! hbad
  obtain ⟨l,u⟩ := lt_min_iff.mp hbad
  rcases min_le_iff.mp p with h|h <;> rcases min_le_iff.mp q with i|i <;>
    rcases min_le_iff.mp r with j|j <;> rcases min_le_iff.mp s with k|k <;>
    linarith only [h,i,j,k,l,u]

variable {X : Type} {s : Finset X}

private theorem raw (m : Distance X) (z : X) (q : X → X → ℝ)
    (h : ∀ x ∈ s, ∀ y ∈ s, gp m.d z x y ≤ q x y ∧ Reach s (gp m.d z) (q x y) x y)
    (sym : ∀ x ∈ s, ∀ y ∈ s, q x y = q y x)
    (chain : ∀ x ∈ s, ∀ y ∈ s, ∀ w ∈ s, min (q x y) (q y w) ≤ q x w) :
    TreeOn s (fun x y => m.d z x + m.d z y - q x y) := by
  constructor
  · intro x hx
    obtain ⟨a,n,hn,p,w,rfl,e⟩ := h x hx x hx
    have b := w.edge 0 hn
    unfold gp at a b
    linarith only [a,b,m.diag (p 0),m.tri z (p 0) (p (0+1))]
  · intro x hx y hy
    linarith only [sym _ hx _ hy]
  intro x hx y hy u hu v hv
  have a := chain _ hx _ hu _ hy
  have b := chain _ hx _ hv _ hy
  have c := chain _ hu _ hx _ hv
  have d := chain _ hu _ hy _ hv
  rw [sym _ hu _ hy] at a d
  rw [sym _ hv _ hy] at b
  rw [sym _ hu _ hx] at c
  rcases min_le_iff.mp (pairs _ _ _ _ _ _ a b c d) with g|g
  · exact le_max_of_le_left (by linarith only [g])
  exact le_max_of_le_right (by linarith only [g])

private theorem pend [DecidableEq X] (a : X → X → ℝ) (g : TreeOn s a)
    (E : ℝ) (h : 0 ≤ E) :
    TreeOn s (fun x y => if x = y then 0 else a x y + E) := by
  let b (x y : X) := if x = y then 0 else a x y + E
  have sy (x : X) (hx : x ∈ s) (y : X) (hy : y ∈ s) : b x y = b y x := by
    simp [b,g.sym _ hx _ hy,eq_comm]
  refine ⟨by simp,sy,?_⟩
  intro x hx y hy z hz w hw
  change b x y + b z w ≤ max (b x z + b y w) (b x w + b y z)
  by_cases i : x = z
  · subst z; exact le_max_of_le_right (by rw [sy _ hy _ hx,add_comm])
  by_cases j : x = w
  · subst w; exact le_max_of_le_left (by rw [sy _ hz _ hx,sy _ hy _ hx,add_comm])
  by_cases k : y = z
  · subst z; exact le_max_of_le_left le_rfl
  by_cases l : y = w
  · subst w; exact le_max_of_le_right (by rw [sy _ hz _ hy])
  have upper (u : X) (hu : u ∈ s) (v : X) : b u v ≤ a u v + E := by
    by_cases p : u = v
    · subst v; simpa [b,g.diag _ hu]
    simp [b,p]
  apply (add_le_add (upper _ hx y) (upper _ hz w)).trans
  simp only [b,ite_eq_right i,ite_eq_right j,ite_eq_right k,ite_eq_right l]
  rcases le_max_iff.mp (g.four _ hx _ hy _ hz _ hw) with v|v
  · exact le_max_of_le_left (by linarith only [v])
  exact le_max_of_le_right (by linarith only [v])

theorem additive {X : Type} (m : Distance X) (s : Finset X) (b h : ℕ) (ε : ℝ)
    (hb : 2 ≤ b) (n : b+2 ≤ s.card) (enough : s.card ≤ b^h) (e : 0 ≤ ε)
    (loc : ∀ t ⊆ s, t.card = b+2 → Fits m t (1+ε)) :
    Approx m s (3*(h : ℝ)*ε) := by
  classical
  intro t ht D diam d
  by_cases v : t.Nonempty
  · obtain ⟨z,hz⟩ := v
    have sym (x y : X) : gp m.d z x y = gp m.d z y x := by
      unfold gp
      rw [m.sym x y,add_comm]
    obtain ⟨q,w,k,a⟩ := closure t _ sym
    have base := raw m z q w k a
    refine ⟨_,pend _ base (3*(h : ℝ)*ε*D) (by positivity),?_⟩
    intro x hx y hy
    split
    · next he => simp [he,m.diag]; positivity
    have small (i : Finset X) (sub : i ⊆ t) (l : i.card ≤ b+2) :=
      local_small m s (b+2) ε n loc i (Subset.trans sub ht) l
    obtain ⟨lower,r⟩ := w x hx y hy
    have upper := r.bound m z hz b (by omega) ε D e diam small h
      ((card_le_card ht).trans enough)
    unfold gp at lower upper
    constructor <;> linarith only [lower,upper]
  rw [not_nonempty_iff_eq_empty.mp v]
  exact ⟨fun _ _ => 0,⟨by simp,by simp,by simp⟩,by simp⟩

theorem local_global {X : Type} (m : Distance X) (s : Finset X) (b h : ℕ) (ε R : ℝ)
    (hb : 2 ≤ b) (n : b+2 ≤ s.card) (enough : s.card ≤ b^h) (e : 0 ≤ ε)
    (loc : ∀ t ⊆ s, t.card = b+2 → Fits m t (1+ε)) (r : 2 < R) :
    Fits m s ((1+3*(h : ℝ)*ε*(R+1)^(s.card-2))*R/(R-2)) := by
  exact universal m s R _ r (by positivity) (additive m s b h ε hb n enough e loc)

end MetricPieces
