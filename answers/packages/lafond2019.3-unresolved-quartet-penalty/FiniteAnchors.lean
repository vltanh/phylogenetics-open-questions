module
public import TreeTransfer

@[expose] public noncomputable section
namespace QuartetPenalty.FiniteAnchors
open Finset AnchorTree TreeTransfer

/-- Finite labels for the rank variables followed by two anchor sets. -/
abbrev Taxa (n H : ℕ) := Fin (n+H+H)

def ordinary (n H : ℕ) (i : Fin n) : Taxa n H := ⟨i.val, by omega⟩
def left (n H : ℕ) (i : Fin H) : Taxa n H := ⟨n+i.val, by omega⟩
def right (n H : ℕ) (i : Fin H) : Taxa n H := ⟨n+H+i.val, by omega⟩

theorem ord_inj (n H : ℕ) : Function.Injective (ordinary n H) :=
  fun _ _ eq => Fin.ext (congrArg (fun x : Taxa n H => x.val) eq)
theorem left_inj (n H : ℕ) : Function.Injective (left n H) := by
  intro i j e; apply Fin.ext
  have h := congrArg Fin.val e; dsimp [left] at h; omega
theorem right_inj (n H : ℕ) : Function.Injective (right n H) := by
  intro i j e; apply Fin.ext
  have h := congrArg Fin.val e; dsimp [right] at h; omega

theorem disjoint_images {a b t : ℕ} (f : Fin a → Fin t) (g : Fin b → Fin t)
    (sep : ∀ i j, f i ≠ g j) : Disjoint (univ.image f) (univ.image g) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨j,_,eq⟩ := mem_image.mp hy
  exact sep i j eq.symm

def groups (n H : ℕ) : Ends (Taxa n H) :=
  orderedEnds (univ.image (left n H)) (univ.image (right n H)) (univ.image (ordinary n H))
    (disjoint_images _ _ fun i j eq => by have h := congrArg Fin.val eq; dsimp [left,right] at h; omega)
    (disjoint_images _ _ fun i j eq => by have h := congrArg Fin.val eq; dsimp [left,ordinary] at h; omega)
    (disjoint_images _ _ fun i j eq => by have h := congrArg Fin.val eq; dsimp [right,ordinary] at h; omega)
    (fun x => x.val)

def names (n H : ℕ) : Names (groups n H) n where
  name := ordinary n H
  injective := ord_inj n H
  ordinary i := mem_image_of_mem _ (mem_univ i)
  onto _ h := by obtain ⟨i,_,hi⟩ := mem_image.mp h; exact ⟨i,hi⟩

theorem group_sizes (n H : ℕ) : (groups n H).left.card = H ∧
    (groups n H).right.card = H ∧ (groups n H).ordinary.card = n := by
  change (univ.image (left n H)).card = H ∧ (univ.image (right n H)).card = H ∧
    (univ.image (ordinary n H)).card = n
  simp [card_image_of_injective _ (left_inj n H), card_image_of_injective _ (right_inj n H),
    card_image_of_injective _ (ord_inj n H)]

theorem group_cover (n H : ℕ) :
    (groups n H).left ∪ (groups n H).right ∪ (groups n H).ordinary = univ := by
  apply eq_univ_of_forall
  intro x
  by_cases lo : x.val < n
  · exact mem_union_right _ (mem_image.mpr ⟨⟨x.val, lo⟩,mem_univ _,Fin.ext rfl⟩)
  by_cases mid : x.val < n+H
  · apply mem_union_left _; apply mem_union_left _
    exact mem_image.mpr ⟨⟨x.val-n,by omega⟩,mem_univ _,Fin.ext (by dsimp [left]; omega)⟩
  · apply mem_union_left _; apply mem_union_right _
    exact mem_image.mpr ⟨⟨x.val-(n+H),by omega⟩,mem_univ _,Fin.ext (by dsimp [right]; omega)⟩

def liftRank {n H : ℕ} (v : Fin n → ℤ) : Taxa n H → ℤ :=
  Function.extend (ordinary n H) v (fun _ => 0)

theorem lift_apply {n H : ℕ} (v : Fin n → ℤ) (i : Fin n) :
    liftRank (H:=H) v (ordinary n H i) = v i :=
  (ord_inj n H).extend_apply v (fun _ => 0) i

theorem ballot_binary {n H : ℕ} (v : Fin n → ℤ) (inj : Function.Injective v) :
    Binary (caterpillar (groups n H) (liftRank v)) := by
  refine strict_spine _ _ ?_ (group_cover n H) ?_
  · rintro x hx y hy eq
    obtain ⟨i, rfl⟩ := (names n H).onto x hx
    obtain ⟨j, rfl⟩ := (names n H).onto y hy
    change liftRank v (ordinary n H i)=liftRank v (ordinary n H j) at eq
    rw [lift_apply,lift_apply] at eq
    exact congrArg _ (inj eq)
  · intro q many
    have injID : Function.Injective (fun x : Taxa n H => (x.val : ℤ)) :=
      fun a b ab => Fin.ext (Int.ofNat_inj.mp ab)
    exact ends_resolve _ _ _ _ _ _ _ injID q many

/-- An explicit anchor size for any permitted additive quantum. -/
def chooseH (n m : ℕ) (p q : ℚ) : ℕ :=
  ⌈m * max 1 p * ((n.choose 4:ℚ) + 2 * n.choose 3) / q⌉₊ + 1

theorem amplification (n m : ℕ) (p q : ℚ) (hp : 0≤p) (hq : 0<q) :
    let E := groups n (chooseH n m p q)
    remainderBound p m E < E.left.card * E.right.card * q := by
  dsimp only
  let H := chooseH n m p q
  let C := (m:ℚ)*max 1 p
  have nn : 0≤C := mul_nonneg (by positivity) (hp.trans (le_max_right _ _))
  have big : C*((n.choose 4:ℚ)+2*n.choose 3) < (H:ℚ)*q := by
    apply (div_lt_iff₀ hq).mp
    have ceilBound := Nat.le_ceil (C*((n.choose 4:ℚ)+2*n.choose 3)/q)
    dsimp [H,chooseH,C] at *
    push_cast
    linarith only [ceilBound]
  have h1 : 1≤H := Nat.succ_le_succ (Nat.zero_le _)
  have h1' : (1:ℚ)≤H := by exact_mod_cast h1
  have hpos : (0:ℚ)<H := by linarith
  obtain ⟨hl,hr,ho⟩ := group_sizes n H
  change remainderBound p m (groups n H)< (↑(groups n H).left.card:ℚ)*(groups n H).right.card*q
  simp only [remainderBound,hl,hr,ho,Nat.cast_add,Nat.cast_mul]
  have pad := mul_le_mul_of_nonneg_right h1' (show 0 ≤ C*(n.choose 4:ℚ) by positivity)
  have enough := mul_lt_mul_of_pos_left big hpos
  change C*_ < _
  nlinarith only [pad,enough]

def comparisons {n m : ℕ} (orders : Fin m → Fin n → ℤ) (b : Fin m) (i j : Fin n) :=
  decide (orders b i < orders b j)

def treeScore {n m : ℕ} (H : ℕ) (p : ℚ) (orders : Fin m → Fin n → ℤ)
    (T : Family (Taxa n H)) : ℚ :=
  literalScore p (names n H) (fun b => liftRank (orders b)) T

def threshold (n m H : ℕ) (p K : ℚ) : ℚ :=
  H * H * K + m * max 1 p * (n.choose 4 + (H+H) * n.choose 3 : ℕ)

theorem same_votes {n m : ℕ} (H : ℕ) (orders : Fin m → Fin n → ℤ) :
    votes (names n H) (fun b => liftRank (orders b)) = comparisons orders := by
  funext b i j
  change decide (liftRank (orders b) (ordinary n H i) < liftRank (orders b) (ordinary n H j)) = _
  simp [lift_apply,comparisons]

theorem strict_lifts {n m : ℕ} (H : ℕ) (orders : Fin m → Fin n → ℤ)
    (strict : ∀ b, Function.Injective (orders b)) :
    ∀ b, Function.Injective (liftRank (orders b) ∘ (names n H).name) := by
  intro b i j eq
  change liftRank (orders b) (ordinary n H i) = liftRank (orders b) (ordinary n H j) at eq
  simpa only [lift_apply,(strict b).eq_iff] using eq

theorem same_threshold (n m H : ℕ) (p K : ℚ) :
    (↑(groups n H).left.card:ℚ) * (groups n H).right.card * K +
    remainderBound p m (groups n H) = threshold n m H p K := by
  obtain ⟨l,r,u⟩ := group_sizes n H
  simp only [remainderBound,l,r,u,threshold]

/-- Concrete finite binary ballots implement the entire weak-ranking decision problem. -/
theorem weak_concrete {m n : ℕ} (orders : Fin m → Fin n → ℤ) (strict : ∀ b, Function.Injective (orders b))
    (p K q : ℚ) (hp : 0≤p) (upper : p≤1) (hq : 0<q)
    (grid : ∀ v, K < rankScore p (comparisons orders) (pairs n) v →
      K + q ≤ rankScore p (comparisons orders) (pairs n) v) :
    let H := chooseH n m p q
    (∃ v, rankScore p (comparisons orders) (pairs n) v ≤ K) ↔
      ∃ T, Laminar T ∧ treeScore H p orders T ≤ threshold n m H p K := by
  dsimp only
  let H := chooseH n m p q
  have eq := weak_tree_decision p hp upper (names n H) (fun b => liftRank (orders b))
    (strict_lifts H orders strict) K q (by simpa only [same_votes] using grid) (amplification n m p q hp hq)
  simpa only [same_votes,same_threshold,treeScore] using eq

/-- Concrete finite binary ballots implement strict-ranking decisions for p at least one half. -/
theorem strict_concrete {m n : ℕ} (orders : Fin m → Fin n → ℤ) (strict : ∀ b, Function.Injective (orders b))
    (p K q : ℚ) (hp : 0≤p) (half : 1≤2*p) (hq : 0<q)
    (grid : ∀ v, Function.Injective v → K < rankScore p (comparisons orders) (pairs n) v →
      K + q ≤ rankScore p (comparisons orders) (pairs n) v) :
    let H := chooseH n m p q
    (∃ v, Function.Injective v ∧ rankScore p (comparisons orders) (pairs n) v ≤ K) ↔
      ∃ T, Laminar T ∧ treeScore H p orders T ≤ threshold n m H p K := by
  dsimp only
  let H := chooseH n m p q
  have eq := strict_tree_decision p hp half (names n H) (fun b => liftRank (orders b))
    (strict_lifts H orders strict) K q (by simpa only [same_votes] using grid) (amplification n m p q hp hq)
  simpa only [same_votes,same_threshold,treeScore] using eq

end QuartetPenalty.FiniteAnchors
