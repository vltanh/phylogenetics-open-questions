import QFour.Defs

namespace QFour

theorem leaves_pos (T : Tree) : 0 < leaves T := by
  induction T with
  | leaf => simp
  | fork a b ha hb => simp only [leaves]; omega
  | triple a b c ha hb hc => simp only [leaves]; omega

theorem contribution_fork (N : ℝ) (a b : Tree) :
    contribution N (.fork a b) = contribution N a + contribution N b := by
  simp only [contribution,copies,stars,leaves,Nat.cast_add]
  ring

theorem contribution_triple (N : ℝ) (a b c : Tree) :
    contribution N (.triple a b c) = contribution N a + contribution N b +
      contribution N c + (N-((leaves a : ℝ)+leaves b+leaves c)) *
        (leaves a : ℝ)*leaves b*leaves c := by
  simp only [contribution,copies,stars,leaves,Nat.cast_add]
  ring

noncomputable def gap2 (N a b : ℝ) : ℝ := B N (a+b)-B N a-B N b
noncomputable def gap3 (N a b c : ℝ) : ℝ :=
  B N (a+b+c)-B N a-B N b-B N c-(N-(a+b+c))*a*b*c

theorem gap2_identity (N a b : ℝ) :
    gap2 N a b = a*b*((a+b)*(13*N-16*(a+b))+8*a*b)/104 := by
  unfold gap2 B
  ring

theorem gap3_identity (N a b c : ℝ) :
    gap3 N a b c =
      ((13*N-16*(a+b+c))*((a+b+c)*(a*b+b*c+c*a)-9*a*b*c) +
        8*((a*b+b*c+c*a)^2-3*(a+b+c)*a*b*c))/104 := by
  unfold gap3 B
  ring

theorem symmetric_cubic_nonneg {a b c : ℝ}
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    0≤(a+b+c)*(a*b+b*c+c*a)-9*a*b*c := by
  nlinarith [mul_nonneg ha (sq_nonneg (b-c)),
    mul_nonneg hb (sq_nonneg (c-a)), mul_nonneg hc (sq_nonneg (a-b))]

theorem symmetric_quartic_nonneg (a b c : ℝ) :
    0≤(a*b+b*c+c*a)^2-3*(a+b+c)*a*b*c := by
  nlinarith [sq_nonneg (a*b-b*c),sq_nonneg (b*c-c*a),sq_nonneg (c*a-a*b)]

theorem gap2_nonneg {N a b : ℝ} (ha : 0≤a) (hb : 0≤b)
    (hsmall : 16*(a+b)≤13*N) : 0≤gap2 N a b := by
  rw [gap2_identity]
  have hab := mul_nonneg ha hb
  have hs := mul_nonneg (add_nonneg ha hb) (show 0≤13*N-16*(a+b) by linarith)
  exact div_nonneg (mul_nonneg hab (by nlinarith)) (by norm_num)

theorem gap3_nonneg {N a b c : ℝ} (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (hsmall : 16*(a+b+c)≤13*N) : 0≤gap3 N a b c := by
  rw [gap3_identity]
  have h1 := symmetric_cubic_nonneg ha hb hc
  have h2 := symmetric_quartic_nonneg a b c
  have h3 := mul_nonneg (show 0≤13*N-16*(a+b+c) by linarith) h1
  exact div_nonneg (add_nonneg h3 (mul_nonneg (by norm_num) h2)) (by norm_num)

/-- Strict loss for a binary split inside a centroid branch. -/
theorem gap2_pos {N a b : ℝ} (ha : 0<a) (hb : 0<b)
    (hsmall : 2*(a+b)≤N) : 0<gap2 N a b := by
  rw [gap2_identity]
  have hf : 0<13*N-16*(a+b) := by linarith
  have hs := mul_pos (add_pos ha hb) hf
  have hab := mul_pos ha hb
  have ht : 0<(a+b)*(13*N-16*(a+b))+8*a*b := by nlinarith
  exact div_pos (mul_pos hab ht) (by norm_num)

/-- Equality in the local ternary bound forces three equal child masses. -/
theorem gap3_zero_iff {N a b c : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hsmall : 2*(a+b+c)≤N) :
    gap3 N a b c = 0 ↔ a=b ∧ a=c := by
  constructor
  · intro h
    have hf : 0<13*N-16*(a+b+c) := by linarith
    have h1 := symmetric_cubic_nonneg ha.le hb.le hc.le
    have h2 := symmetric_quartic_nonneg a b c
    have hid := gap3_identity N a b c
    have hprod : (13*N-16*(a+b+c))*
        ((a+b+c)*(a*b+b*c+c*a)-9*a*b*c)=0 := by
      nlinarith [mul_nonneg hf.le h1]
    have hz : (a+b+c)*(a*b+b*c+c*a)-9*a*b*c = 0 := by
      exact (mul_eq_zero.mp hprod).resolve_left (ne_of_gt hf)
    have hab := mul_nonneg hc.le (sq_nonneg (a-b))
    have hac := mul_nonneg hb.le (sq_nonneg (c-a))
    have hbc := mul_nonneg ha.le (sq_nonneg (b-c))
    have hzab : c*(a-b)^2=0 := by nlinarith
    have hzac : b*(c-a)^2=0 := by nlinarith
    have hsqab : (a-b)^2=0 := (mul_eq_zero.mp hzab).resolve_left (ne_of_gt hc)
    have hsqac : (c-a)^2=0 := (mul_eq_zero.mp hzac).resolve_left (ne_of_gt hb)
    constructor <;> nlinarith [sq_nonneg (a-b),sq_nonneg (c-a)]
  · rintro ⟨rfl,rfl⟩
    rw [gap3_identity]
    ring

theorem deficit_leaf (N : ℝ) : branchDeficit N .leaf=0 := by
  simp [branchDeficit,contribution]

theorem deficit_fork (N : ℝ) (a b : Tree) :
    branchDeficit N (.fork a b)=branchDeficit N a+branchDeficit N b+
      gap2 N (leaves a : ℝ) (leaves b : ℝ) := by
  simp only [branchDeficit,leaves,Nat.cast_add,contribution_fork,gap2]
  ring

theorem deficit_triple (N : ℝ) (a b c : Tree) :
    branchDeficit N (.triple a b c)=branchDeficit N a+branchDeficit N b+
      branchDeficit N c+gap3 N (leaves a : ℝ) (leaves b : ℝ) (leaves c : ℝ) := by
  simp only [branchDeficit,leaves,Nat.cast_add,contribution_triple,gap3]
  ring

theorem branchDeficit_nonneg (T : Tree) (N : ℝ)
    (hsmall : 16*(leaves T : ℝ)≤13*N) : 0≤branchDeficit N T := by
  induction T generalizing N with
  | leaf => simp [deficit_leaf]
  | fork a b ia ib =>
    simp only [leaves,Nat.cast_add] at hsmall
    have ha := Nat.cast_nonneg (α:=ℝ) (leaves a)
    have hb := Nat.cast_nonneg (α:=ℝ) (leaves b)
    have hia := ia N (by linarith)
    have hib := ib N (by linarith)
    have hg := gap2_nonneg ha hb hsmall
    rw [deficit_fork]
    linarith
  | triple a b c ia ib ic =>
    simp only [leaves,Nat.cast_add] at hsmall
    have ha := Nat.cast_nonneg (α:=ℝ) (leaves a)
    have hb := Nat.cast_nonneg (α:=ℝ) (leaves b)
    have hc := Nat.cast_nonneg (α:=ℝ) (leaves c)
    have hia := ia N (by linarith)
    have hib := ib N (by linarith)
    have hic := ic N (by linarith)
    have hg := gap3_nonneg ha hb hc hsmall
    rw [deficit_triple]
    linarith

theorem branch_bound (T : Tree) (N : ℝ) (hsmall : 16*(leaves T : ℝ)≤13*N) :
    contribution N T≤B N (leaves T : ℝ)-(leaves T : ℝ)*B N 1 := by
  have h := branchDeficit_nonneg T N hsmall
  unfold branchDeficit at h
  linarith

theorem half_small (N x : ℝ) (hx : 0≤x) (h : 2*x≤N) : 16*x≤13*N := by
  linarith

/-- A centroid branch attains its bound exactly when all branching is
ternary and every split has three equal leaf counts. -/
theorem branch_equality (T : Tree) (N : ℝ) (hsmall : 2*(leaves T : ℝ)≤N) :
    branchDeficit N T=0 ↔ Perfect T := by
  induction T generalizing N with
  | leaf => simp [deficit_leaf]
  | fork a b ia ib =>
    have ha : 0<(leaves a : ℝ) := by exact_mod_cast leaves_pos a
    have hb : 0<(leaves b : ℝ) := by exact_mod_cast leaves_pos b
    simp only [leaves,Nat.cast_add] at hsmall
    have hia := branchDeficit_nonneg a N (by linarith)
    have hib := branchDeficit_nonneg b N (by linarith)
    have hg := gap2_pos ha hb hsmall
    rw [deficit_fork]
    simp only [Perfect,iff_false]
    linarith
  | triple a b c ia ib ic =>
    have ha : 0<(leaves a : ℝ) := by exact_mod_cast leaves_pos a
    have hb : 0<(leaves b : ℝ) := by exact_mod_cast leaves_pos b
    have hc : 0<(leaves c : ℝ) := by exact_mod_cast leaves_pos c
    simp only [leaves,Nat.cast_add] at hsmall
    have haSmall : 2*(leaves a : ℝ)≤N := by linarith
    have hbSmall : 2*(leaves b : ℝ)≤N := by linarith
    have hcSmall : 2*(leaves c : ℝ)≤N := by linarith
    have da := branchDeficit_nonneg a N (half_small _ _ ha.le haSmall)
    have db := branchDeficit_nonneg b N (half_small _ _ hb.le hbSmall)
    have dc := branchDeficit_nonneg c N (half_small _ _ hc.le hcSmall)
    have dg := gap3_nonneg (N := N) ha.le hb.le hc.le (by linarith)
    rw [deficit_triple]
    constructor
    · intro h
      have hda : branchDeficit N a=0 := by linarith
      have hdb : branchDeficit N b=0 := by linarith
      have hdc : branchDeficit N c=0 := by linarith
      have hdg : gap3 N (leaves a : ℝ) (leaves b : ℝ) (leaves c : ℝ)=0 := by linarith
      obtain ⟨hab,hac⟩ := (gap3_zero_iff ha hb hc hsmall).mp hdg
      exact ⟨(ia N haSmall).mp hda,(ib N hbSmall).mp hdb,
        (ic N hcSmall).mp hdc,by exact_mod_cast hab,by exact_mod_cast hac⟩
    · rintro ⟨hpa,hpb,hpc,hab,hac⟩
      have hda := (ia N haSmall).mpr hpa
      have hdb := (ib N hbSmall).mpr hpb
      have hdc := (ic N hcSmall).mpr hpc
      have hdg := (gap3_zero_iff ha hb hc hsmall).mpr
        ⟨by exact_mod_cast hab,by exact_mod_cast hac⟩
      linarith

end QFour

