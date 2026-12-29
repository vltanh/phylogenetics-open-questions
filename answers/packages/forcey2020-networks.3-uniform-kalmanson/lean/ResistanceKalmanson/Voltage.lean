module

public import ResistanceKalmanson.VoltageDefs

@[expose] public section

noncomputable section
namespace ResistanceKalmanson
variable {V : Type*} {n : ℕ}

theorem block_circular (j : Fin n) (S : Set (Fin n)) (hj : j ∉ S) :
    BlockAt j S ↔ Circular S := by
  constructor
  · intro h i x k z ht hi hx hk hz
    have jx : j ≠ x := fun he => hj (he.symm ▸ hx)
    have jz : j ≠ z := fun he => hj (he.symm ▸ hz)
    have hor : Turn j x k z ∨ Turn j z i x := by
      unfold Turn at *
      grind
    rcases hor with h₁ | h₂
    · exact hk (h x k z h₁ hx hz)
    · exact hi (h z i x h₂ hz hx)
  · intro h x y z ht hx hz
    by_contra hy
    exact h j x y z ht hj hx hy hz

theorem quartet_rotate (D : V → V → ℝ) (sym : ∀ x y, D x y = D y x)
    (a b c d : V) (h : quartetKalmanson D a b c d) : quartetKalmanson D b c d a := by
  unfold quartetKalmanson at *
  rw [sym d a, sym b a, sym c a]
  constructor <;> linarith [h.1, h.2]

theorem turn_quartet (D : V → V → ℝ) (sym : ∀ x y, D x y = D y x)
    (t : Fin n → V) (h : KalmansonOrder D t) (i j k l : Fin n) (ht : Turn i j k l) :
    quartetKalmanson D (t i) (t j) (t k) (t l) := by
  have rot := quartet_rotate D sym
  rcases ht with ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩
  · exact h i j k l a b c
  · exact rot _ _ _ _ (rot _ _ _ _ (rot _ _ _ _ (h j k l i a b c)))
  · exact rot _ _ _ _ (rot _ _ _ _ (h k l i j a b c))
  · exact rot _ _ _ _ (h l i j k a b c)

theorem voltage_rows_iff (D : V → V → ℝ) (sym : ∀ x y, D x y = D y x)
    (t : Fin n → V) : KalmansonOrder D t ↔ VoltageRows D t := by
  constructor
  · intro h i j hij z x y w turn hx hw
    have hor : y = i ∨ Turn j i y w ∨ Turn j x y i := by
      unfold Turn at *
      grind
    rcases hor with rfl | left | right
    · exact Or.inl rfl
    · have q := (turn_quartet D sym t h _ _ _ _ left).2
      rcases hw with hw | ⟨_, hw⟩
      · unfold Turn at left
        omega
      · exact Or.inr ⟨by unfold Turn at turn; omega, by linarith⟩
    · have q := (turn_quartet D sym t h _ _ _ _ right).1
      rw [sym (t y) (t i), sym (t x) (t i)] at q
      rcases hx with hx | ⟨_, hx⟩
      · unfold Turn at right
        omega
      · exact Or.inr ⟨by unfold Turn at turn; omega, by linarith⟩
  · intro h i j k l a b c
    have turn : Turn i j k l := Or.inl ⟨a, b, c⟩
    have first := h i l (by omega) k i j k (by unfold Turn; omega)
    have second := h j i (by omega) l j k l turn
    have h₁ := first (Or.inl rfl) (Or.inr ⟨by omega, le_rfl⟩)
    have h₂ := second (Or.inl rfl) (Or.inr ⟨by omega, le_rfl⟩)
    simp only [shore, Set.mem_ofPred_eq, ne_of_gt a, ne_of_gt b, false_or] at h₁ h₂
    unfold quartetKalmanson
    constructor <;> linarith [h₁.2, h₂.2, sym (t l) (t j), sym (t k) (t l)]

theorem fits_iff (D : V → V → ℝ) (sym : ∀ x y, D x y = D y x) (t : Fin n → V)
    (σ : Equiv.Perm (Fin n)) :
    KalmansonOrder D (t ∘ σ) ↔ FitsRows D t σ := by
  rw [voltage_rows_iff D sym]
  have reindex : ∀ i j z, shore D (t ∘ σ) i j z = σ ⁻¹' shore D t (σ i) (σ j) (σ z) := by
    intro i j z
    ext x
    simp [shore]
  have ex : ∀ i j z, i ≠ j → j ∉ shore D (t ∘ σ) i j z := by
    intro i j z h
    simp [shore, Ne.symm h]
  constructor
  · intro h i j hij z
    obtain ⟨x,rfl⟩ := σ.surjective i
    obtain ⟨y,rfl⟩ := σ.surjective j
    obtain ⟨u,rfl⟩ := σ.surjective z
    have xy : x ≠ y := fun eq => hij (congrArg σ eq)
    rw [← reindex]
    exact (block_circular y _ (ex x y u xy)).mp (h x y xy u)
  · intro h i j hij z
    apply (block_circular j _ (ex i j z hij)).mpr
    rw [reindex]
    exact h _ _ (σ.injective.ne hij) _

theorem away_iff [NeZero n] (S : Set (Fin n)) :
    Circular S ↔ Consecutive (away 0 S) := by
  have rot : ∀ i j k l : Fin n, Turn i j k l → Turn j k l i := by
    unfold Turn
    grind
  have co : ∀ T : Set (Fin n), Circular T → Circular Tᶜ := by
    intro T h i j k l ht hi hj hk hl
    exact h j k l i (rot i j k l ht) hj (not_not.mp hk) hl (not_not.mp hi)
  have eq : Circular S ↔ Circular (away 0 S) := by
    by_cases h : (0 : Fin n) ∈ S
    · rw [show away 0 S = Sᶜ by ext; simp [away,h]]
      exact ⟨co S, fun h' => by simpa using co _ h'⟩
    · rw [show away 0 S = S by ext; simp [away,h]]
  have h0 : (0 : Fin n) ∉ away 0 S := by simp [away]
  have zero : (0 : Fin n).val = 0 := rfl
  rw [eq, ← block_circular 0 _ h0]
  constructor
  · intro h x y z xy yz hx hz
    have x0 : x ≠ 0 := fun he => h0 (he ▸ hx)
    exact h x y z (Or.inl ⟨by omega,xy,yz⟩) hx hz
  · intro h x y z ht
    unfold Turn at ht
    exact h x y z (by omega) (by omega)

variable [Fintype V] [DecidableEq V]

theorem resistance_symm (G : SimpleGraph V) (w : Sym2 V → ℝ) (a b : V) :
    resistance G w a b = resistance G w b a := by
  unfold resistance separationMass
  congr 1
  refine Finset.sum_congr rfl ?_
  intro F _
  have eq : F.Reachable a b ↔ F.Reachable b a := ⟨fun h => h.symm, fun h => h.symm⟩
  by_cases h : F.Reachable a b
  · simp [separated, h, eq.mp h]
  · simp [separated, h, mt eq.mpr h]

theorem fixed_rows (G : SimpleGraph V) (w : Sym2 V → ℝ) (t : Fin n → V)
    (σ : Equiv.Perm (Fin n)) :
    KalmansonOrder (resistance G w) (t ∘ σ) ↔ FitsRows (resistance G w) t σ :=
  fits_iff _ (resistance_symm G w) t σ

theorem common_order [NeZero n] (G : SimpleGraph V) (W : Set (Sym2 V → ℝ))
    (t : Fin n → V) (r : Fin n) (σ : Equiv.Perm (Fin n)) (hr : σ 0 = r) :
    (∀ w ∈ W, KalmansonOrder (resistance G w) (t ∘ σ)) ↔
      ∀ w ∈ W, ∀ i j, i ≠ j → ∀ z,
        Consecutive (σ ⁻¹' away r (shore (resistance G w) t i j z)) := by
  have move : ∀ S : Set (Fin n), σ ⁻¹' away r S = away 0 (σ ⁻¹' S) := by
    intro S
    ext
    simp [away, hr]
  simp_rw [fixed_rows, FitsRows, move, away_iff]

end ResistanceKalmanson
