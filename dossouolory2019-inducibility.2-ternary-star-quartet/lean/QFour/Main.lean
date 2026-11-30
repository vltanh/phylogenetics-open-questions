import QFour.Centroid
import QFour.Complete
import QFour.Quartic

namespace QFour

noncomputable def centrePotential (C : Centre) : ℝ :=
  ((branches C).map (fun T => B (total C : ℝ) (leaves T : ℝ))).sum +
    match C with
    | .four a b c d => (leaves a : ℝ)*leaves b*leaves c*leaves d
    | _ => 0

noncomputable def centreDeficit (C : Centre) : ℝ :=
  ((branches C).map (branchDeficit (total C : ℝ))).sum

theorem deficit_accounting (C : Centre) :
    upper (total C : ℝ)-value C =
      (59*(total C : ℝ)^4/9984-centrePotential C)+centreDeficit C := by
  cases C <;>
    simp [upper,value,centrePotential,centreDeficit,branchDeficit,total,
      contribution,B,Nat.cast_add] <;> ring

theorem branch_half {C : Centre} (hb : balanced C) {T : Tree}
    (hT : T∈branches C) : 2*(leaves T : ℝ)≤(total C : ℝ) := by
  exact_mod_cast hb T hT

private theorem mapped_deficits_nonneg {C : Centre} (hb : balanced C) :
    ∀ x∈(branches C).map (branchDeficit (total C : ℝ)), 0≤x := by
  intro x hx
  obtain ⟨T,hT,rfl⟩ := List.mem_map.mp hx
  exact branchDeficit_nonneg T (total C : ℝ)
    (half_small _ _ (Nat.cast_nonneg _) (branch_half hb hT))

theorem centreDeficit_nonneg {C : Centre} (hb : balanced C) :
    0≤centreDeficit C := by
  exact List.sum_nonneg (mapped_deficits_nonneg hb)

theorem zero_centreDeficit {C : Centre} (hb : balanced C)
    (hz : centreDeficit C=0) {T : Tree} (hT : T∈branches C) : Perfect T := by
  have hm : branchDeficit (total C : ℝ) T ∈
      (branches C).map (branchDeficit (total C : ℝ)) := List.mem_map.mpr ⟨T,hT,rfl⟩
  have hn := mapped_deficits_nonneg hb _ hm
  have hl := List.single_le_sum (mapped_deficits_nonneg hb) _ hm
  change branchDeficit (total C : ℝ) T≤centreDeficit C at hl
  have hd : branchDeficit (total C : ℝ) T=0 := by linarith
  exact (branch_equality T _ (branch_half hb hT)).mp hd

theorem centrePotential_bound {C : Centre} (hb : balanced C) :
    centrePotential C≤59*(total C : ℝ)^4/9984 := by
  have hN : 0≤(total C : ℝ) := Nat.cast_nonneg _
  cases C with
  | two a b =>
    have ha := branch_half hb (show a∈branches (.two a b) by simp)
    have hb' := branch_half hb (show b∈branches (.two a b) by simp)
    have h := central_quartic (total (.two a b) : ℝ)
      (leaves a : ℝ) (leaves b : ℝ) 0 0
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by norm_num) (by norm_num)
      (by simp [total,Nat.cast_add]) ha hb' (by simpa using hN) (by simpa using hN)
    simpa [centrePotential,B] using h
  | three a b c =>
    have ha := branch_half hb (show a∈branches (.three a b c) by simp)
    have hb' := branch_half hb (show b∈branches (.three a b c) by simp)
    have hc := branch_half hb (show c∈branches (.three a b c) by simp)
    have h := central_quartic (total (.three a b c) : ℝ)
      (leaves a : ℝ) (leaves b : ℝ) (leaves c : ℝ) 0
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by norm_num)
      (by simp [total,Nat.cast_add]; ring) ha hb' hc (by simpa using hN)
    simpa [centrePotential,B,add_assoc] using h
  | four a b c d =>
    have ha := branch_half hb (show a∈branches (.four a b c d) by simp)
    have hb' := branch_half hb (show b∈branches (.four a b c d) by simp)
    have hc := branch_half hb (show c∈branches (.four a b c d) by simp)
    have hd := branch_half hb (show d∈branches (.four a b c d) by simp)
    have h := central_quartic (total (.four a b c d) : ℝ)
      (leaves a : ℝ) (leaves b : ℝ) (leaves c : ℝ) (leaves d : ℝ)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (by simp [total,Nat.cast_add]; ring) ha hb' hc hd
    simpa [centrePotential,add_assoc] using h

theorem centred_bound {C : Centre} (hb : balanced C) :
    value C≤upper (total C : ℝ) := by
  have hp := centrePotential_bound hb
  have hd := centreDeficit_nonneg hb
  have hi := deficit_accounting C
  linarith

theorem centre_bound (C : Centre) : value C≤upper (total C : ℝ) := by
  obtain ⟨D,hr,hb⟩ := centroid C
  have h := centred_bound hb
  rw [← reachable_total hr,← reachable_value hr] at h
  exact h

/-- The finite upper bound for every literal ternary topological tree. -/
theorem tree_bound (T : Tree) : copies T≤upper (leaves T : ℝ) := by
  cases T with
  | leaf => norm_num [copies,leaves,upper]
  | fork a b =>
    have h := centre_bound (.two a b)
    rw [initial_total (show initial (.fork a b)=some (.two a b) from rfl),
      initial_value (show initial (.fork a b)=some (.two a b) from rfl)] at h
    exact h
  | triple a b c =>
    have h := centre_bound (.three a b c)
    rw [initial_total (show initial (.triple a b c)=some (.three a b c) from rfl),
      initial_value (show initial (.triple a b c)=some (.three a b c) from rfl)] at h
    exact h

/-- The equality centre has four identical complete ternary branches. -/
theorem balanced_equality {C : Centre} (hb : balanced C)
    (he : value C=upper (total C : ℝ)) : ∃ h, C=extremalCentre h := by
  have hp := centrePotential_bound hb
  have hd := centreDeficit_nonneg hb
  have hi := deficit_accounting C
  have hz : centreDeficit C=0 := by linarith
  have heq : centrePotential C=59*(total C : ℝ)^4/9984 := by linarith
  have hpos : 0<(total C : ℝ) := by exact_mod_cast total_pos C
  cases C with
  | two a b =>
    have ha := branch_half hb (show a∈branches (.two a b) by simp)
    have hb' := branch_half hb (show b∈branches (.two a b) by simp)
    have h := (central_quartic_eq_iff (total (.two a b) : ℝ)
      (leaves a : ℝ) (leaves b : ℝ) 0 0
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by norm_num) (by norm_num)
      (by simp [total,Nat.cast_add]) ha hb'
      (by linarith) (by linarith)).mp (by simpa [centrePotential,B] using heq)
    exfalso
    linarith [h.2.2.1]
  | three a b c =>
    have ha := branch_half hb (show a∈branches (.three a b c) by simp)
    have hb' := branch_half hb (show b∈branches (.three a b c) by simp)
    have hc := branch_half hb (show c∈branches (.three a b c) by simp)
    have h := (central_quartic_eq_iff (total (.three a b c) : ℝ)
      (leaves a : ℝ) (leaves b : ℝ) (leaves c : ℝ) 0
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by norm_num)
      (by simp [total,Nat.cast_add]; ring) ha hb' hc
      (by linarith)).mp (by simpa [centrePotential,B,add_assoc] using heq)
    exfalso
    linarith [h.2.2.2]
  | four a b c d =>
    have ha := branch_half hb (show a∈branches (.four a b c d) by simp)
    have hb' := branch_half hb (show b∈branches (.four a b c d) by simp)
    have hc := branch_half hb (show c∈branches (.four a b c d) by simp)
    have hd' := branch_half hb (show d∈branches (.four a b c d) by simp)
    have h := (central_quartic_eq_iff (total (.four a b c d) : ℝ)
      (leaves a : ℝ) (leaves b : ℝ) (leaves c : ℝ) (leaves d : ℝ)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (by simp [total,Nat.cast_add]; ring) ha hb' hc hd').mp
      (by simpa [centrePotential,add_assoc] using heq)
    have pa := zero_centreDeficit hb hz (show a∈branches (.four a b c d) by simp)
    have pb := zero_centreDeficit hb hz (show b∈branches (.four a b c d) by simp)
    have pc := zero_centreDeficit hb hz (show c∈branches (.four a b c d) by simp)
    have pd := zero_centreDeficit hb hz (show d∈branches (.four a b c d) by simp)
    have ab : a=b := perfect_eq_of_leaves_eq pa pb (by exact_mod_cast h.1.trans h.2.1.symm)
    have ac : a=c := perfect_eq_of_leaves_eq pa pc (by exact_mod_cast h.1.trans h.2.2.1.symm)
    have ad : a=d := perfect_eq_of_leaves_eq pa pd (by exact_mod_cast h.1.trans h.2.2.2.symm)
    obtain ⟨k,hk⟩ := perfect_has_height a pa
    exact ⟨k,by simp only [← ab,← ac,← ad,hk,extremalCentre]⟩

theorem centre_equality (C : Centre) :
    value C=upper (total C : ℝ) ↔ ∃ h, Reachable C (extremalCentre h) := by
  constructor
  · intro he
    obtain ⟨D,hr,hb⟩ := centroid C
    have heD : value D=upper (total D : ℝ) := by
      rw [← reachable_total hr,← reachable_value hr]
      exact he
    obtain ⟨h,rfl⟩ := balanced_equality hb heD
    exact ⟨h,hr⟩
  · rintro ⟨h,hr⟩
    have he := extremal_centre_value h
    rw [← reachable_total hr,← reachable_value hr] at he
    exact he

/-- Complete finite equality characterization by actual local centre moves. -/
theorem tree_equality (T : Tree) :
    copies T=upper (leaves T : ℝ) ↔
      ∃ C h, initial T=some C ∧ Reachable C (extremalCentre h) := by
  cases T with
  | leaf => norm_num [copies,leaves,upper,initial]
  | fork a b =>
    have ht := initial_total (show initial (.fork a b)=some (.two a b) from rfl)
    have hv := initial_value (show initial (.fork a b)=some (.two a b) from rfl)
    constructor
    · intro he
      have heC : value (.two a b)=upper (total (.two a b) : ℝ) := by rw [ht,hv]; exact he
      obtain ⟨h,hr⟩ := (centre_equality (.two a b)).mp heC
      exact ⟨.two a b,h,rfl,hr⟩
    · rintro ⟨C,h,hi,hr⟩
      have hC : Centre.two a b=C := by simpa only [initial,Option.some.injEq] using hi
      subst C
      have he := (centre_equality (.two a b)).mpr ⟨h,hr⟩
      simpa only [ht,hv] using he
  | triple a b c =>
    have ht := initial_total (show initial (.triple a b c)=some (.three a b c) from rfl)
    have hv := initial_value (show initial (.triple a b c)=some (.three a b c) from rfl)
    constructor
    · intro he
      have heC : value (.three a b c)=upper (total (.three a b c) : ℝ) := by rw [ht,hv]; exact he
      obtain ⟨h,hr⟩ := (centre_equality (.three a b c)).mp heC
      exact ⟨.three a b c,h,rfl,hr⟩
    · rintro ⟨C,h,hi,hr⟩
      have hC : Centre.three a b c=C := by simpa only [initial,Option.some.injEq] using hi
      subst C
      have he := (centre_equality (.three a b c)).mpr ⟨h,hr⟩
      simpa only [ht,hv] using he

theorem equality_leaf_counts (T : Tree) (he : copies T=upper (leaves T : ℝ)) :
    ∃ h, leaves T=4*3^h := by
  obtain ⟨C,h,hi,hr⟩ := (tree_equality T).mp he
  refine ⟨h,?_⟩
  calc
    leaves T = total C := (initial_total hi).symm
    _ = total (extremalCentre h) := reachable_total hr
    _ = 4*3^h := extremal_centre_total h

end QFour
