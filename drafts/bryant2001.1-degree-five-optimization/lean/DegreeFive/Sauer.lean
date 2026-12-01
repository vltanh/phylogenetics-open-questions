module

public import DegreeFive.Defs

@[expose] public section

namespace DegreeFive
open Finset

/-! An elementary, deliberately coarse multiclass Sauer bound.  The counting
argument is classical.  Ordered pairs of colors give the constant `q*q` and
avoid any need for a sharp binomial coefficient estimate. -/

private def chop {n q : ℕ} (f : Fin (n + 1) → Fin q) : Fin n → Fin q :=
  fun i => f i.castSucc

private def extend {n q : ℕ} (f : Fin n → Fin q) (a : Fin q) :
    Fin (n + 1) → Fin q :=
  fun i => if h : i.val < n then f ⟨i.val, h⟩ else a

@[simp] private theorem extend_castSucc {n q : ℕ} (f : Fin n → Fin q)
    (a : Fin q) (i : Fin n) : extend f a i.castSucc = f i := by
  simp [extend, i.isLt]

@[simp] private theorem extend_last {n q : ℕ} (f : Fin n → Fin q)
    (a : Fin q) : extend f a (Fin.last n) = a := by
  simp [extend]

private theorem chop_last_ext {n q : ℕ} {f g : Fin (n + 1) → Fin q}
    (hc : chop f = chop g) (hl : f (Fin.last n) = g (Fin.last n)) : f = g := by
  funext x
  by_cases hx : x.val < n
  · let i : Fin n := ⟨x.val, hx⟩
    have hi : i.castSucc = x := by apply Fin.ext; rfl
    have h := congrFun hc i
    change f i.castSucc = g i.castSucc at h
    simpa only [hi] using h
  · have he : x = Fin.last n := by
      apply Fin.ext
      change x.val = n
      have hlt := x.isLt
      omega
    simpa only [he] using hl

private theorem extend_chop {n q : ℕ} (f : Fin (n + 1) → Fin q) :
    extend (chop f) (f (Fin.last n)) = f := by
  apply chop_last_ext
  · funext i
    simp [chop]
  · simp

private theorem castSucc_inj (n : ℕ) : Function.Injective (@Fin.castSucc n) := by
  intro i j h
  exact Fin.ext (congrArg (fun x : Fin (n+1) => x.val) h)

private noncomputable def prefixFamily {n q : ℕ} (F : Finset (Fin (n + 1) → Fin q)) :
    Finset (Fin n → Fin q) := by
  classical
  exact F.image chop

private noncomputable def colorSlice {n q : ℕ} (F : Finset (Fin (n + 1) → Fin q))
    (a : Fin q) : Finset (Fin n → Fin q) := by
  classical
  exact (F.filter (fun f => f (Fin.last n) = a)).image chop

private theorem prefix_dimension {n q d : ℕ} (z : Fin q)
    (F : Finset (Fin (n + 1) → Fin q)) (hF : NDimLE F d) :
    NDimLE (prefixFamily F) d := by
  classical
  intro I hI
  rcases hI with ⟨lo, hi, hne, hcube⟩
  have hs : NShatters F (I.image Fin.castSucc) := by
    refine ⟨extend lo z, extend hi z, ?_, ?_⟩
    · intro x hx
      obtain ⟨i, hiI, rfl⟩ := mem_image.mp hx
      simpa using hne i hiI
    · intro S hS
      let S₀ := I.filter (fun i => i.castSucc ∈ S)
      obtain ⟨u, hu, huv⟩ := hcube S₀ (filter_subset _ _)
      obtain ⟨f, hf, hfu⟩ := mem_image.mp hu
      refine ⟨f, hf, ?_⟩
      intro x hx
      obtain ⟨i, hiI, rfl⟩ := mem_image.mp hx
      have hv : f i.castSucc = u i := congrFun hfu i
      rw [hv, huv i hiI]
      simp [S₀, hiI]
  have h := hF (I.image Fin.castSucc) hs
  simpa only [card_image_of_injective _ (castSucc_inj n)] using h

private theorem slice_intersection_dimension {n q d : ℕ}
    (F : Finset (Fin (n + 1) → Fin q)) (hF : NDimLE F (d + 1))
    (a b : Fin q) (hab : a ≠ b) :
    NDimLE (colorSlice F a ∩ colorSlice F b) d := by
  classical
  intro I hI
  rcases hI with ⟨lo, hi, hne, hcube⟩
  have hlast : Fin.last n ∉ I.image Fin.castSucc := by
    intro h
    obtain ⟨i, _, he⟩ := mem_image.mp h
    have hv : i.val = n := congrArg Fin.val he
    have hi := i.isLt
    omega
  have hs : NShatters F (insert (Fin.last n) (I.image Fin.castSucc)) := by
    refine ⟨extend lo a, extend hi b, ?_, ?_⟩
    · intro x hx
      rcases mem_insert.mp hx with hx | hx
      · subst x
        simpa using hab
      · obtain ⟨i, hiI, rfl⟩ := mem_image.mp hx
        simpa using hne i hiI
    · intro S hS
      let S₀ := I.filter (fun i => i.castSucc ∈ S)
      obtain ⟨u, hu, huv⟩ := hcube S₀ (filter_subset _ _)
      let c : Fin q := if Fin.last n ∈ S then a else b
      have hc : u ∈ colorSlice F c := by
        dsimp [c]
        split_ifs with h
        · exact (mem_inter.mp hu).1
        · exact (mem_inter.mp hu).2
      obtain ⟨f, hf, hfu⟩ := mem_image.mp hc
      have hf' := mem_filter.mp hf
      refine ⟨f, hf'.1, ?_⟩
      intro x hx
      rcases mem_insert.mp hx with hx | hx
      · subst x
        simpa [c] using hf'.2
      · obtain ⟨i, hiI, rfl⟩ := mem_image.mp hx
        have hv : f i.castSucc = u i := congrFun hfu i
        rw [hv, huv i hiI]
        simp [S₀, hiI]
  have h := hF _ hs
  rw [card_insert_of_notMem hlast,
    card_image_of_injective _ (castSucc_inj n)] at h
  omega

private theorem dimension_zero_card {n q : ℕ} (F : Finset (Fin n → Fin q))
    (hF : NDimLE F 0) : F.card ≤ 1 := by
  classical
  apply card_le_one.mpr
  intro f hf g hg
  funext x
  by_contra hfg
  have hs : NShatters F {x} := by
    refine ⟨f, g, ?_, ?_⟩
    · intro y hy
      have he : y = x := mem_singleton.mp hy
      subst y
      exact hfg
    · intro S hS
      by_cases hx : x ∈ S
      · refine ⟨f, hf, ?_⟩
        intro y hy
        have he : y = x := mem_singleton.mp hy
        subst y
        simp [hx]
      · refine ⟨g, hg, ?_⟩
        intro y hy
        have he : y = x := mem_singleton.mp hy
        subst y
        simp [hx]
  have h := hF {x} hs
  simp only [card_singleton] at h
  omega

/-- A representative per prefix, plus extensions from unequal-color slice
intersections, cover the original class.  Ordered pairs overcount harmlessly. -/
private theorem class_card_recurrence {n q B : ℕ}
    (F : Finset (Fin (n + 1) → Fin q))
    (hB : ∀ a b : Fin q, a ≠ b → (colorSlice F a ∩ colorSlice F b).card ≤ B) :
    F.card ≤ (prefixFamily F).card + q * q * B := by
  classical
  let A := prefixFamily F
  let rep : {u // u ∈ A} → (Fin (n + 1) → Fin q) :=
    fun u => Classical.choose (mem_image.mp u.property)
  have hrep (u : {u // u ∈ A}) : rep u ∈ F ∧ chop (rep u) = u.val :=
    Classical.choose_spec (mem_image.mp u.property)
  let R := A.attach.image rep
  let E := fun a b : Fin q =>
    if a = b then (∅ : Finset (Fin (n + 1) → Fin q))
    else (colorSlice F a ∩ colorSlice F b).image (fun u => extend u a)
  let D := univ.biUnion (fun a : Fin q => univ.biUnion (E a))
  have hcover : F ⊆ R ∪ D := by
    intro f hf
    have hu : chop f ∈ A := mem_image.mpr ⟨f, hf, rfl⟩
    let u : {u // u ∈ A} := ⟨chop f, hu⟩
    let g := rep u
    have hg : g ∈ F ∧ chop g = chop f := hrep u
    by_cases hfg : f = g
    · apply mem_union_left
      exact mem_image.mpr ⟨u, by simp, hfg.symm⟩
    · have hab : f (Fin.last n) ≠ g (Fin.last n) := by
        intro he
        exact hfg (chop_last_ext hg.2.symm he)
      have hfa : chop f ∈ colorSlice F (f (Fin.last n)) :=
        mem_image.mpr ⟨f, mem_filter.mpr ⟨hf, rfl⟩, rfl⟩
      have hgb : chop f ∈ colorSlice F (g (Fin.last n)) :=
        mem_image.mpr ⟨g, mem_filter.mpr ⟨hg.1, rfl⟩, hg.2⟩
      apply mem_union_right
      apply mem_biUnion.mpr
      refine ⟨f (Fin.last n), mem_univ _, mem_biUnion.mpr ?_⟩
      refine ⟨g (Fin.last n), mem_univ _, ?_⟩
      dsimp [E]
      rw [if_neg hab]
      exact mem_image.mpr ⟨chop f, mem_inter.mpr ⟨hfa, hgb⟩, extend_chop f⟩
  have hR : R.card ≤ A.card := by
    calc
      R.card ≤ A.attach.card := card_image_le
      _ = A.card := by simp
  have hE (a b : Fin q) : (E a b).card ≤ B := by
    by_cases hab : a = b
    · simp [E, hab]
    · dsimp [E]
      rw [if_neg hab]
      exact card_image_le.trans (hB a b hab)
  have hD : D.card ≤ q * q * B := by
    calc
      D.card ≤ ∑ a : Fin q, (univ.biUnion (E a)).card := card_biUnion_le
      _ ≤ ∑ a : Fin q, ∑ b : Fin q, (E a b).card :=
        sum_le_sum (fun _ _ => card_biUnion_le)
      _ ≤ ∑ _a : Fin q, ∑ _b : Fin q, B :=
        sum_le_sum (fun a _ => sum_le_sum (fun b _ => hE a b))
      _ = q * q * B := by simp [mul_assoc]
  calc
    F.card ≤ (R ∪ D).card := card_le_card hcover
    _ ≤ R.card + D.card := card_union_le _ _
    _ ≤ A.card + q * q * B := Nat.add_le_add hR hD

private theorem power_step (x d : ℕ) : x ^ (d + 1) + x ^ d ≤ (x + 1) ^ (d + 1) := by
  calc
    x ^ (d + 1) + x ^ d = (x + 1) * x ^ d := by rw [pow_succ]; ring
    _ ≤ (x + 1) * (x + 1) ^ d :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ x) d)
    _ = (x + 1) ^ (d + 1) := by rw [pow_succ]; ring

/-- Coarse multiclass Sauer bound, sufficient to preserve the exponent.
The two witnesses in `NShatters` may depend on the selected coordinate. -/
theorem multiclass_sauer (q n d : ℕ) (z : Fin q)
    (F : Finset (Fin n → Fin q)) (hF : NDimLE F d) :
    F.card ≤ (q * q + 1) ^ d * (n + 1) ^ d := by
  classical
  revert F
  induction n generalizing d with
  | zero =>
    intro F hF
    have hf : F.card ≤ 1 := by
      apply card_le_one.mpr
      intro f hf g hg
      funext x
      exact Fin.elim0 x
    calc
      F.card ≤ 1 := hf
      _ ≤ (q * q + 1) ^ d * (0 + 1) ^ d := by
        simp only [Nat.zero_add, one_pow, mul_one]
        exact one_le_pow₀ (by omega)
  | succ n ih =>
    intro F hF
    cases d with
    | zero => simpa using dimension_zero_card F hF
    | succ d =>
      let c := q * q + 1
      have hp : (prefixFamily F).card ≤ c ^ (d + 1) * (n + 1) ^ (d + 1) :=
        ih (d := d + 1) (prefixFamily F) (prefix_dimension z F hF)
      have hs (a b : Fin q) (hab : a ≠ b) :
          (colorSlice F a ∩ colorSlice F b).card ≤ c ^ d * (n + 1) ^ d :=
        ih (d := d) _ (slice_intersection_dimension F hF a b hab)
      have hc : q * q * c ^ d ≤ c ^ (d + 1) := by
        calc
          q * q * c ^ d ≤ c * c ^ d := Nat.mul_le_mul_right _ (by dsimp [c]; omega)
          _ = c ^ (d + 1) := by rw [pow_succ]; ring
      have hct : q * q * (c ^ d * (n + 1) ^ d) ≤ c ^ (d + 1) * (n + 1) ^ d := by
        calc
          _ = (q * q * c ^ d) * (n + 1) ^ d := by ring
          _ ≤ c ^ (d + 1) * (n + 1) ^ d := Nat.mul_le_mul_right _ hc
      calc
        F.card ≤ (prefixFamily F).card + q * q * (c ^ d * (n + 1) ^ d) :=
          class_card_recurrence F hs
        _ ≤ c ^ (d + 1) * (n + 1) ^ (d + 1) + q * q * (c ^ d * (n + 1) ^ d) :=
          Nat.add_le_add_right hp _
        _ ≤ c ^ (d + 1) * (n + 1) ^ (d + 1) + c ^ (d + 1) * (n + 1) ^ d :=
          Nat.add_le_add_left hct _
        _ = c ^ (d + 1) * ((n + 1) ^ (d + 1) + (n + 1) ^ d) := by ring
        _ ≤ c ^ (d + 1) * ((n + 1) + 1) ^ (d + 1) :=
          Nat.mul_le_mul_left _ (power_step (n + 1) d)

end DegreeFive
