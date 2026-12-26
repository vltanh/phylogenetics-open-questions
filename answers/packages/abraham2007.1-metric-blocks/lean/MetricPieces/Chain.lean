module
public import MetricPieces.Walk
@[expose] public noncomputable section
namespace MetricPieces
open Finset

variable {X : Type} {s : Finset X} {z : X} {a : X → X → ℝ}

private theorem along (t : TreeOn s a) (hz : z ∈ s) (c : ℝ) (n : ℕ)
    (p : ℕ → X) (h : Walk s (gp a z) c n p) (hn : 0 < n) :
    c ≤ gp a z (p 0) (p n) := by
  induction n with
  | zero => omega
  | succ i ih =>
    by_cases l : i = 0
    · subst i; exact h.edge 0 (by omega)
    have x := h.atV 0 (by omega)
    have y := h.atV (i+1) le_rfl
    have w := h.atV i (by omega)
    have g := ih ⟨fun j b => h.atV j (by omega),fun j b => h.edge j (by omega)⟩ (by omega)
    have k := h.edge i (by omega)
    unfold gp at g k ⊢
    rcases le_max_iff.mp (t.four _ x _ y _ hz _ w) with u|u
    · linarith only [u,k,t.sym _ x _ hz,t.sym _ y _ w]
    · linarith only [u,g,t.sym _ y _ hz]

private theorem block (m : Distance X) (z : X) (hz : z ∈ s) (b : ℕ) (hb : 0 < b)
    (ε D c : ℝ) (e : 0 ≤ ε) (diam : ∀ x ∈ s, ∀ y ∈ s, m.d x y ≤ D)
    (loc : ∀ t ⊆ s, t.card ≤ b+2 → Fits m t (1+ε))
    (p : ℕ → X) (h : Walk s (gp m.d z) c b p) :
    c - 3*ε*D ≤ gp m.d z (p 0) (p b) := by
  classical
  let t := insert z ((range (b+1)).image p)
  have sub : t ⊆ s := by
    intro x hx
    rcases mem_insert.mp hx with rfl|hh
    · exact hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hh
    exact h.atV _ (Nat.le_of_lt_succ (mem_range.mp hi))
  have size : t.card ≤ b+2 := by
    exact (card_insert_le _ _).trans (Nat.add_le_add_right
      (card_image_le.trans (card_range (b+1)).le) 1)
  obtain ⟨a,g,k⟩ := loc _ sub size
  have w : z ∈ t := mem_insert_self _ _
  have f (i : ℕ) (hi : i ≤ b) : p i ∈ t :=
    mem_insert_of_mem (mem_image_of_mem p (mem_range.mpr (by omega)))
  have u (x : X) (hx : x ∈ t) (y : X) (hy : y ∈ t) : a x y ≤ m.d x y + ε*D := by
    linarith only [(k x hx y hy).2,
      mul_le_mul_of_nonneg_left (diam _ (sub hx) _ (sub hy)) e]
  have walk : Walk t (gp a z) (c-ε*D) b p := by
    refine ⟨f,?_⟩
    intro i hi
    have l := f i hi.le
    have r := f (i+1) hi
    have edge := h.edge i hi
    unfold gp at edge ⊢
    linarith only [edge,(k _ w _ l).1,(k _ w _ r).1,u _ l _ r]
  have y := along g w _ _ _ walk hb
  have a0 := f 0 (by omega)
  have ab := f b le_rfl
  unfold gp at y ⊢
  linarith only [y,u _ w _ a0,u _ w _ ab,(k _ a0 _ ab).1]

private theorem compress (m : Distance X) (z : X) (hz : z ∈ s) (b : ℕ) (hb : 0 < b)
    (ε D : ℝ) (e : 0 ≤ ε) (diam : ∀ x ∈ s, ∀ y ∈ s, m.d x y ≤ D)
    (loc : ∀ t ⊆ s, t.card ≤ b+2 → Fits m t (1+ε))
    (h : ℕ) (c : ℝ) (p : ℕ → X) (w : Walk s (gp m.d z) c (b^h) p) :
    c - 3*(h : ℝ)*ε*D ≤ gp m.d z (p 0) (p (b^h)) := by
  induction h generalizing p with
  | zero => simpa using w.edge 0 (by simp)
  | succ h ih =>
    let q (i : ℕ) := p (i*b^h)
    rw [pow_succ'] at w ⊢
    have ww : Walk s (gp m.d z) (c - 3*(h : ℝ)*ε*D) b q := by
      refine ⟨fun i hi => w.atV _ (Nat.mul_le_mul_right _ hi),?_⟩
      intro i hi
      have small : i*b^h+b^h ≤ b*b^h := by
        simpa [Nat.add_mul] using Nat.mul_le_mul_right (b^h) hi
      have u : Walk s (gp m.d z) c (b^h) (fun j => p (i*b^h+j)) := by
        refine ⟨fun j hj => w.atV _ (by omega),?_⟩
        intro j hj
        simpa only [Nat.add_assoc] using w.edge (i*b^h+j) (by omega)
      simpa [q,Nat.add_mul] using ih _ u
    have a := block m z hz b hb ε D _ e diam loc q ww
    simp only [q,zero_mul,Nat.cast_succ] at a ⊢
    linarith only [a]

theorem Reach.bound (m : Distance X) (z : X) (hz : z ∈ s) (b : ℕ) (hb : 0 < b)
    (ε D : ℝ) (e : 0 ≤ ε) (diam : ∀ x ∈ s, ∀ y ∈ s, m.d x y ≤ D)
    (loc : ∀ t ⊆ s, t.card ≤ b+2 → Fits m t (1+ε))
    (h : ℕ) (enough : s.card ≤ b^h) {x y : X} {c : ℝ}
    (a : Reach s (gp m.d z) c x y) :
    c - 3*(h : ℝ)*ε*D ≤ gp m.d z x y := by
  obtain ⟨n,hn,positive,p,w,rfl,rfl⟩ := a.short
  let q (i : ℕ) := p (min i n)
  have pad : Walk s (gp m.d z) c (b^h) q := by
    refine ⟨fun i _ => w.atV _ (min_le_right _ _),?_⟩
    intro i _
    by_cases l : i < n
    · simpa only [q,min_eq_left l.le,min_eq_left (show i+1 ≤ n from l)] using w.edge i l
    simp only [q,min_eq_right (show n ≤ i by omega),min_eq_right (show n ≤ i+1 by omega)]
    have edge := w.edge (n-1) (by omega)
    rw [Nat.sub_add_cancel positive] at edge
    unfold gp at edge ⊢
    linarith only [edge,m.tri z (p n) (p (n-1)),m.sym (p n) (p (n-1)),m.diag (p n)]
  simpa [q,min_eq_right (hn.trans enough)] using compress m z hz b hb ε D e diam loc h c q pad

theorem local_small {X : Type} (m : Distance X) (s : Finset X) (k : ℕ) (ε : ℝ)
    (n : k ≤ s.card) (h : ∀ t ⊆ s, t.card = k → Fits m t (1+ε))
    (v : Finset X) (i : v ⊆ s) (l : v.card ≤ k) : Fits m v (1+ε) := by
  obtain ⟨w,p,q,r⟩ := exists_subsuperset_card_eq i l n
  obtain ⟨a,t,f⟩ := h w q r
  exact ⟨a,⟨fun _ hx => t.diag _ (p hx),fun _ hx _ hy => t.sym _ (p hx) _ (p hy),
    fun _ hx _ hy _ hz _ hw => t.four _ (p hx) _ (p hy) _ (p hz) _ (p hw)⟩,
    fun _ hx _ hy => f _ (p hx) _ (p hy)⟩

end MetricPieces
