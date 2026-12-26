import LocusSymmetry.Defs

noncomputable section
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace LocusSymmetry

@[simp] theorem swapSite_swap {k : ℕ} (x : Site k) : swapSite (swapSite x) = x := by
  rcases x with ⟨a,b,c,d⟩
  rfl

@[simp] theorem flipLocus_flip {k m : ℕ} (x : Locus k m) :
    flipLocus (flipLocus x) = x := by
  funext j
  simp [flipLocus, Function.comp_def]

theorem siteContrast_swap {k : ℕ} (x : Site k) (q : Coord k) :
    siteContrast (swapSite x) q = -siteContrast x q := by
  simp only [siteContrast, swapSite_swap]
  ring

theorem representative_not_swap {k : ℕ} (p q : Coord k) :
    swapSite p.val ≠ q.val := by
  intro h
  have h1 := congrArg (fun x : Site k => x.2.2.1) h
  have h2 := congrArg (fun x : Site k => x.2.2.2) h
  have hp := p.property
  have hq := q.property
  simp only [swapSite] at h1 h2
  omega

theorem siteContrast_representative {k : ℕ} (p q : Coord k) :
    siteContrast p.val q = if p = q then 1 else 0 := by
  simp [siteContrast, representative_not_swap, Subtype.val_inj]

theorem siteContrast_fixed (k : ℕ) (q : Coord (k + 2)) :
    siteContrast (fixedSite k) q = 0 := by
  simp [siteContrast, fixedSite, swapSite]

theorem locusContrast_flip {k m : ℕ} (x : Locus k m) (q : Coord k) :
    locusContrast (flipLocus x) q = -locusContrast x q := by
  simp only [locusContrast, flipLocus, Function.comp_apply, siteContrast_swap,
    Finset.sum_neg_distrib]

theorem locusContrast_action {k : ℕ} {L : Type*} {lengths : L → ℕ}
    (s : Signs L) (x : Data k L lengths) (i : L) (q : Coord k) :
    locusContrast (flipData s x i) q = signValue (s i) * locusContrast (x i) q := by
  cases h : s i <;> simp [flipData, h, signValue, locusContrast,
    siteContrast_swap, Finset.sum_neg_distrib]

theorem rawScore_action {k : ℕ} {L : Type*} [Fintype L] {lengths : L → ℕ}
    (s : Signs L) (x : Data k L lengths) :
    rawScore (flipData s x) = signedScore (fun i q => locusContrast (x i) q) s := by
  simp only [rawScore, dataContrast, signedScore, locusContrast_action]

theorem rawScore_nonneg {k : ℕ} {L : Type*} [Fintype L] {lengths : L → ℕ}
    (x : Data k L lengths) : 0 ≤ rawScore x := by
  exact Finset.sum_nonneg fun _ _ => abs_nonneg _

@[simp] theorem flipData_zero {k : ℕ} {L : Type*} {lengths : L → ℕ}
    (x : Data k L lengths) : flipData (fun _ => false) x = x := by
  rfl

theorem flipData_comp {k : ℕ} {L : Type*} {lengths : L → ℕ}
    (s t : Signs L) (x : Data k L lengths) :
    flipData s (flipData t x) = flipData (xorSigns s t) x := by
  funext i j
  cases hs : s i <;> cases ht : t i <;>
    simp [flipData, xorSigns, hs, ht]

@[simp] theorem flipData_self {k : ℕ} {L : Type*} {lengths : L → ℕ}
    (s : Signs L) (x : Data k L lengths) : flipData s (flipData s x) = x := by
  funext i j
  cases hs : s i <;> simp [flipData, hs]

def xorEquiv {L : Type*} (s : Signs L) : Signs L ≃ Signs L where
  toFun t := xorSigns t s
  invFun t := xorSigns t s
  left_inv t := by funext i; cases t i <;> cases s i <;> rfl
  right_inv t := by funext i; cases t i <;> cases s i <;> rfl

def dataEquiv {k : ℕ} {L : Type*} {lengths : L → ℕ}
    (s : Signs L) : Data k L lengths ≃ Data k L lengths where
  toFun := flipData s
  invFun := flipData s
  left_inv := flipData_self s
  right_inv := flipData_self s

theorem signs_card {L : Type*} [Fintype L] :
    Fintype.card (Signs L) = 2 ^ Fintype.card L := by
  classical
  simp [Signs, Fintype.card_fun]

end LocusSymmetry
