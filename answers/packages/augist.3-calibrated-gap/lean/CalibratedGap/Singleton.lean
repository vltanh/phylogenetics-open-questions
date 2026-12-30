module

public import CalibratedGap.PowerDefs
public import CalibratedGap.Triple
public import CalibratedGap.Level

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped BigOperators
open Finset

namespace CalibratedGap

variable {L : ℕ}

lemma singletonMean (w : Fin L → Fin 3) :
    meanGap (singletonRows w) = (tripleGap w : ℝ) := by
  have h (v : Fin L → Fin 3) :
      resampling (singletonRows w) v = if v = w then 1 else 0 := by
    simp only [resampling,singletonRows,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,sum_ite_eq,
      mem_univ,↓reduceIte,div_one,prod_boole]
    simp [← funext_iff,eq_comm]
  change (∑ v, (tripleGap v : ℝ) * resampling (singletonRows w) v) = _
  simp [h]

lemma assignmentEquiv (w : Fin L → Fin 3) (i : Fin L) :
    ∃ e : Fin 3 ≃ ↥(orbit (singletonRows w i)),
      ∀ j k, (e j).val k = if j = k then 1 else 0 := by
  let r := fun j k : Fin 3 => if j = k then 1 else 0
  have hr (j) : r j ∈ orbit (singletonRows w i) := by
    refine mem_image.mpr ⟨Equiv.swap (w i) j, mem_univ _, ?_⟩
    ext k
    simp [singletonRows,r,← (Equiv.swap (w i) j).symm_apply_eq]
  let f (j) : ↥(orbit (singletonRows w i)) := ⟨r j,hr j⟩
  have h : Function.Bijective f := by
    constructor
    · intro a b he
      have hx : r a b = r b b := congrFun (congrArg Subtype.val he) b
      by_contra hn
      simp [r,hn] at hx
    · intro y
      obtain ⟨σ,_,hσ⟩ := mem_image.mp y.property
      refine ⟨σ.symm (w i),Subtype.ext ?_⟩
      rw [← hσ]
      funext k
      simp [r,f,singletonRows,Equiv.symm_apply_eq]
  exact ⟨Equiv.ofBijective f h,fun _ _ => rfl⟩

/-- `prop:singleton` For singleton banks the exact permutation p-value is the uniform tail over label strings. -/
theorem singletonReference (w : Fin L → Fin 3) :
    referenceP meanGap (b := singletonRows w)
      (fun i => ⟨singletonRows w i, mem_image.mpr ⟨Equiv.refl _,mem_univ _,rfl⟩⟩) = singletonP w := by
  choose e he using assignmentEquiv w
  let E : (Fin L → Fin 3) ≃ Ref (singletonRows w) := Equiv.piCongrRight e
  have hh (v) : refBanks (E v) = singletonRows v := by
    funext i k
    exact he i (v i) k
  unfold referenceP
  rw [← Equiv.sum_comp E,← Fintype.card_congr E]
  change (∑ v, if meanGap (singletonRows w) ≤ meanGap (refBanks (E v)) then 1 else 0) /
      (Fintype.card (Fin L → Fin 3) : ℝ) = _
  simp only [hh,singletonMean,singletonP,tail,uniform,sum_div,ite_div,zero_div,one_div]

lemma fullCount (w : Fin L → Fin 3) (j : Fin 3) :
    countAt w j = L ↔ w = fun _ => j := by
  have hc : #(univ : Finset (Fin L)) = L := by simp
  have h := card_filter_eq_iff (s := univ) (p := fun i => w i = j)
  simpa only [hc,mem_univ,forall_true_left,countAt,funext_iff] using h

lemma maxGap (_hL : 0 < L) (w : Fin L → Fin 3) :
    ((L : ℝ) ≤ (tripleGap w : ℝ)) ↔
      w = (fun _ => 1) ∨ w = (fun _ => 2) := by
  have hc (j) : countAt w j ≤ L := by
    simpa [countAt] using card_filter_le univ (fun i => w i = j)
  rw [← Int.cast_natCast,Int.cast_le]
  constructor
  · intro h
    rw [← fullCount,← fullCount]
    unfold tripleGap at h
    have h1 := hc 1
    have h2 := hc 2
    omega
  · rintro (rfl|rfl) <;> simp [tripleGap,countAt]

/-- `prop:singleton` A maximal gap requires a unanimous nonnull report. -/
theorem maximalMass (hL : 0 < L) (p : Fin 3 → ℝ) :
    tail (joint (fun _ : Fin L => p)) (fun w => (tripleGap w : ℝ)) L =
      p 1 ^ L + p 2 ^ L := by
  let u := fun _ : Fin L => (1 : Fin 3)
  let v := fun _ : Fin L => (2 : Fin 3)
  have hv : u ≠ v := fun h => by
    have he : (1:Fin 3) = 2 := congrFun h ⟨0,hL⟩
    contradiction
  let q := joint (fun _ : Fin L => p)
  have hh (w : Fin L → Fin 3) : (if (L:ℝ) ≤ (tripleGap w : ℝ) then q w else 0) =
      (if w = u then q w else 0) + (if w = v then q w else 0) := by
    simp only [maxGap hL]
    change (if w = u ∨ w = v then q w else 0) = _
    by_cases h : w = u
    · simp [h,hv]
    · simp [h]
  change (∑ w, if (L:ℝ) ≤ (tripleGap w : ℝ) then q w else 0) = _
  rw [sum_congr rfl (fun w _ => hh w),sum_add_distrib,Fintype.sum_ite_eq',Fintype.sum_ite_eq']
  simp [u,v,q,joint]

/-- `prop:singleton` Reporting a random incorrect label is equivariant and violates the nominal level for resolved triples. -/
theorem antiReporter (x : ℝ) (hx : x < 1)
    (p : Fin 3 → ℝ) (hp : ∀ j, p j = (1 - species 0 (1-x) j)/2) :
    2/27 < tail (joint (fun _ : Fin 3 => p)) (fun w => (tripleGap w : ℝ)) 3 := by
  have he : 2/27 < p 1 ^ 3 + p 2 ^ 3 := by
    have h1 : (1:ℝ)/3 < p 1 := by rw [hp]; norm_num [species]; linarith
    have h2 : (1:ℝ)/3 < p 2 := by rw [hp]; norm_num [species]; linarith
    have hb := add_lt_add (pow_lt_pow_left₀ h1 (by norm_num) (by decide : 3 ≠ 0))
      (pow_lt_pow_left₀ h2 (by norm_num) (by decide : 3 ≠ 0))
    norm_num at hb
    exact hb
  simpa using he.trans_eq (maximalMass (L := 3) (by decide) p).symm

/-- `prop:singleton` One exact genealogy yields a positive score with the full discordance probability. -/
theorem falseSingleton (x : ℝ) :
    tail (joint (fun _ : Fin 1 => species 0 (1-x))) (fun w => (tripleGap w : ℝ)) 1 =
      2*x/3 := by
  simpa [species] using (maximalMass (L := 1) (by decide) (species 0 (1-x))).trans
    (show _ = 2*x/3 by norm_num [species]; ring)

/-- `prop:singleton` An equivariant incorrect-label reporter causes actual size inflation of the permutation test. -/
theorem antiSize (x : ℝ) (hx : x < 1)
    (p : Fin 3 → ℝ) (hp : ∀ j, p j = (1 - species 0 (1-x) j)/2) (h : Law p) :
    2/27 < (∑ w : Fin 3 → Fin 3, if singletonP w ≤ 2/27 then joint (fun _ => p) w else 0) := by
  apply lt_of_lt_of_le (antiReporter x hx p hp)
  have he : tail (uniform (Fin 3 → Fin 3)) (fun w => (tripleGap w : ℝ)) 3 = 2/27 := by
    have hq : joint (fun _ : Fin 3 => uniform (Fin 3)) = uniform (Fin 3 → Fin 3) := by
      ext
      norm_num [joint,uniform,Fintype.card_fun]
    rw [← hq]
    have e := maximalMass (L := 3) (by decide) (uniform (Fin 3))
    norm_num [uniform] at e
    exact e
  apply sum_le_sum
  intro w _
  split
  next hw =>
    have hb : singletonP w ≤ 2/27 := by
      rw [← he]
      unfold singletonP tail
      apply sum_le_sum
      intro v _
      split
      next h =>
        simp only [ite_eq_left (hw.trans h),le_refl]
      next =>
        split <;> first | exact le_rfl | exact (lawUniform (by simp : 0 < Fintype.card (Fin 3 → Fin 3))).1 _
    rw [ite_eq_left hb]
  next =>
    split <;> first | exact le_rfl | exact (jointLaw (fun _ : Fin 3 => p) (fun _ => h)).1 _

end CalibratedGap
