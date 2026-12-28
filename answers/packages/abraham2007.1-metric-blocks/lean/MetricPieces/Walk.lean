module
public import MetricPieces.Fit
@[expose] public noncomputable section
namespace MetricPieces
open Finset

variable {X : Type}

def gp (a : X → X → ℝ) (z x y : X) := a z x + a z y - a x y

structure Walk (s : Finset X) (g : X → X → ℝ) (c : ℝ) (n : ℕ) (p : ℕ → X) : Prop where
  atV : ∀ i ≤ n, p i ∈ s
  edge : ∀ i < n, c ≤ g (p i) (p (i+1))

def Reach (s : Finset X) (g : X → X → ℝ) (c : ℝ) (x y : X) :=
  ∃ n : ℕ, 0 < n ∧ ∃ p, Walk s g c n p ∧ p 0 = x ∧ p n = y

variable {s : Finset X} {g : X → X → ℝ} {c : ℝ} {x y w : X}

theorem direct (g : X → X → ℝ) (hx : x ∈ s) (hy : y ∈ s) :
    Reach s g (g x y) x y := by
  refine ⟨1,by decide,fun i => if i = 0 then x else y,⟨?_,?_⟩,rfl,rfl⟩
  · intro i _
    split <;> assumption
  intro i h
  have : i = 0 := by omega
  simp [this]

theorem Reach.reverse (a : Reach s g c x y) (sym : ∀ i j, g i j = g j i) :
    Reach s g c y x := by
  obtain ⟨n,h,p,u,rfl,rfl⟩ := a
  refine ⟨n,h,fun i => p (n-i),⟨fun i _ => u.atV _ (by omega),?_⟩,rfl,by simp⟩
  intro i hi
  rw [sym]
  simpa only [show n-(i+1)+1 = n-i by omega] using u.edge (n-(i+1)) (by omega)

theorem Reach.lower (a : Reach s g c x y) {d : ℝ} (h : d ≤ c) : Reach s g d x y := by
  obtain ⟨n,e,p,u,l,r⟩ := a
  exact ⟨n,e,p,⟨u.atV,fun i hi => h.trans (u.edge i hi)⟩,l,r⟩

theorem Reach.append (a : Reach s g c x y) (b : Reach s g c y w) :
    Reach s g c x w := by
  obtain ⟨n,hn,p,u,rfl,rfl⟩ := a
  obtain ⟨m,hm,q,v,l,rfl⟩ := b
  let f (i : ℕ) := if i < n then p i else q (i-n)
  have tail (i : ℕ) (hi : n ≤ i) : f i = q (i-n) := ite_eq_right (by omega)
  have front (i : ℕ) (hi : i ≤ n) : f i = p i := by
    rcases hi.eq_or_lt with rfl|lt
    · simp [f,l]
    simp [f,lt]
  refine ⟨n+m,by omega,f,⟨?_,?_⟩,front 0 (by omega),by rw [tail _ (by omega),Nat.add_sub_cancel_left]⟩
  · intro i hi
    rcases le_total i n with h|h
    · rw [front i h]; exact u.atV _ h
    rw [tail i h]
    exact v.atV _ (by omega)
  intro i hi
  by_cases h : i < n
  · rw [front i h.le,front _ h]
    exact u.edge _ h
  rw [tail i (by omega),tail _ (by omega),show i+1-n = i-n+1 by omega]
  exact v.edge _ (by omega)

theorem Reach.short (a : Reach s g c x y) :
    ∃ n ≤ s.card, 0 < n ∧ ∃ p, Walk s g c n p ∧ p 0 = x ∧ p n = y := by
  classical
  unfold Reach at a
  have ex : ∃ n, (0 < n ∧ ∃ p, Walk s g c n p ∧ p 0 = x ∧ p n = y) ∧
      ∀ m < n, ¬ (0 < m ∧ ∃ p, Walk s g c m p ∧ p 0 = x ∧ p m = y) :=
    ⟨_,Nat.find_spec a,fun _ => Nat.find_min a⟩
  obtain ⟨n,⟨hn,p,u,rfl,rfl⟩,least⟩ := ex
  refine ⟨n,?_,hn,p,u,rfl,rfl⟩
  have diff (i j : ℕ) (h : i < j) (hj : j < n) (e : p i = p j) : False := by
    let f (k : ℕ) := if k < i then p k else p (k+(j-i))
    have front (k : ℕ) (hk : k ≤ i) : f k = p k := by
      rcases hk.eq_or_lt with rfl|lt
      · simp [f, Nat.add_sub_of_le h.le,e]
      simp [f,lt]
    have tail (k : ℕ) (hk : i ≤ k) : f k = p (k+(j-i)) := ite_eq_right (by omega)
    apply least (n-(j-i)) (by omega)
    refine ⟨by omega,f,⟨?_,?_⟩,front 0 (by omega),?_⟩
    · intro k hk
      dsimp [f]
      split <;> exact u.atV _ (by omega)
    · intro k hk
      by_cases b : k < i
      · rw [front _ b.le,front _ b]
        exact u.edge _ (by omega)
      rw [tail _ (by omega),tail _ (by omega),show k+1+(j-i) = k+(j-i)+1 by omega]
      exact u.edge _ (by omega)
    · rw [tail _ (by omega),Nat.sub_add_cancel (by omega)]
  rw [← card_range n]
  apply card_le_card_of_injOn p
  · intro i hi
    exact u.atV _ (mem_range.mp hi).le
  intro i hi j hj e
  rcases lt_trichotomy i j with l|l|l
  · exact (diff i j l (mem_range.mp hj) e).elim
  · exact l
  · exact (diff j i l (mem_range.mp hi) e.symm).elim

theorem closure (s : Finset X) (g : X → X → ℝ) (sym : ∀ i j, g i j = g j i) :
    ∃ q : X → X → ℝ, (∀ x ∈ s, ∀ y ∈ s, g x y ≤ q x y ∧ Reach s g (q x y) x y) ∧
      (∀ x ∈ s, ∀ y ∈ s, q x y = q y x) ∧
      ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, min (q x y) (q y z) ≤ q x z := by
  classical
  let e := (s ×ˢ s).image fun p => g p.1 p.2
  have best (x y : X) : ∃ d, x ∈ s → y ∈ s →
      d ∈ e ∧ Reach s g d x y ∧ ∀ c ∈ e, Reach s g c x y → c ≤ d := by
    by_cases h : x ∈ s ∧ y ∈ s
    · have m : g x y ∈ e := mem_image.mpr ⟨(x,y),mem_product.mpr h,rfl⟩
      let r := e.filter fun c => Reach s g c x y
      have hm : g x y ∈ r := mem_filter.mpr ⟨m,direct _ h.1 h.2⟩
      obtain ⟨d,hd,a⟩ := exists_max_image r id ⟨_,hm⟩
      have b := mem_filter.mp hd
      exact ⟨d,fun _ _ => ⟨b.1,b.2,fun c mc rc => a _ (mem_filter.mpr ⟨mc,rc⟩)⟩⟩
    exact ⟨0,fun hx hy => (h ⟨hx,hy⟩).elim⟩
  choose q h using best
  refine ⟨q,?_,?_,?_⟩
  · intro x hx y hy
    have a := h x y hx hy
    exact ⟨a.2.2 _ (mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩)
      (direct g hx hy),a.2.1⟩
  · intro x hx y hy
    have a := h x y hx hy
    have b := h y x hy hx
    exact le_antisymm (b.2.2 _ a.1 (a.2.1.reverse sym)) (a.2.2 _ b.1 (b.2.1.reverse sym))
  intro x hx y hy z hz
  have a := h x y hx hy
  have b := h y z hy hz
  refine (h x z hx hz).2.2 _ ?_ ((a.2.1.lower (min_le_left _ _)).append
    (b.2.1.lower (min_le_right _ _)))
  rcases le_total (q x y) (q y z) with v|v
  · rw [min_eq_left v]; exact a.1
  rw [min_eq_right v]
  exact b.1

end MetricPieces
