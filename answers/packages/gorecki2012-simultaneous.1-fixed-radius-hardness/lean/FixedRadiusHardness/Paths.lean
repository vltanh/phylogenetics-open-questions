import FixedRadiusHardness.Defs

namespace FixedRadiusHardness

theorem lcp_comm (p q : Path) : lcp p q = lcp q p := by
  induction p generalizing q with
  | nil => cases q <;> rfl
  | cons a p ih =>
    cases q with
    | nil => rfl
    | cons b q =>
      by_cases h : a = b
      · subst b; simp [lcp, ih]
      · simp [lcp, h, Ne.symm h]

theorem lcp_prefix_left (p q : Path) : lcp p q <+: p := by
  induction p generalizing q with
  | nil => exact ⟨[], rfl⟩
  | cons a p ih =>
    cases q with
    | nil => exact ⟨a :: p, rfl⟩
    | cons b q =>
      by_cases h : a = b
      · subst b
        rcases ih q with ⟨z,hz⟩
        exact ⟨z,by simp [lcp,hz]⟩
      · exact ⟨a :: p,by simp [lcp,h]⟩

theorem lcp_prefix_right (p q : Path) : lcp p q <+: q := by
  rw [lcp_comm]; exact lcp_prefix_left q p

theorem prefix_length {p q : Path} (h : p <+: q) : p.length ≤ q.length := by
  rcases h with ⟨z,rfl⟩; simp

theorem prefix_trans {p q r : Path} (hpq : p <+: q) (hqr : q <+: r) : p <+: r := by
  rcases hpq with ⟨a,rfl⟩
  rcases hqr with ⟨b,rfl⟩
  exact ⟨a ++ b, by simp [List.append_assoc]⟩

theorem prefix_eq_of_length {p q : Path} (h : p <+: q)
    (hlen : p.length = q.length) : p = q := by
  rcases h with ⟨z,rfl⟩
  have hzlen : z.length = 0 := by simpa using hlen.symm
  have hz : z = [] := List.length_eq_zero_iff.mp hzlen
  simp [hz]

theorem lcp_common (z p q : Path) : lcp (z ++ p) (z ++ q) = z ++ lcp p q := by
  induction z with
  | nil => rfl
  | cons b z ih => simp [lcp,ih]

theorem lcp_self (p : Path) : lcp p p = p := by
  induction p with
  | nil => rfl
  | cons b p ih => simp [lcp,ih]

theorem lcp_of_prefix {p q : Path} (h : p <+: q) : lcp p q = p := by
  rcases h with ⟨z,rfl⟩
  simpa [lcp] using lcp_common p [] z

theorem common_prefix {z p q : Path} (hp : z <+: p) (hq : z <+: q) :
    z <+: lcp p q := by
  rcases hp with ⟨a,rfl⟩
  rcases hq with ⟨b,rfl⟩
  rw [lcp_common]
  exact ⟨lcp a b,rfl⟩

theorem prefix_antisymm {p q : Path} (hpq : p <+: q) (hqp : q <+: p) : p = q :=
  prefix_eq_of_length hpq (Nat.le_antisymm (prefix_length hpq) (prefix_length hqp))

theorem lcp_assoc (p q r : Path) : lcp (lcp p q) r = lcp p (lcp q r) := by
  apply prefix_antisymm
  · apply common_prefix
    · exact prefix_trans (lcp_prefix_left _ _) (lcp_prefix_left _ _)
    · apply common_prefix
      · exact prefix_trans (lcp_prefix_left _ _) (lcp_prefix_right _ _)
      · exact lcp_prefix_right _ _
  · apply common_prefix
    · apply common_prefix
      · exact lcp_prefix_left _ _
      · exact prefix_trans (lcp_prefix_right _ _) (lcp_prefix_left _ _)
    · exact prefix_trans (lcp_prefix_right _ _) (lcp_prefix_right _ _)

theorem lcp_left_comm (p q r : Path) : lcp p (lcp q r) = lcp q (lcp p r) := by
  rw [← lcp_assoc, lcp_comm p q, lcp_assoc]

theorem lcp_cycle (p q r : Path) : lcp p (lcp q r) = lcp r (lcp p q) := by
  rw [← lcp_assoc,lcp_comm]

theorem dup_comm (p q : Path) : dup p q = dup q p := by
  unfold dup; rw [lcp_comm p q]; simp [or_comm]

theorem local_comm (d l : ℝ) (p q : Path) : «local» d l p q = «local» d l q p := by
  unfold «local» loss
  rw [dup_comm p q, lcp_comm p q]
  ring

theorem dup_bounds (p q : Path) : 0 ≤ dup p q ∧ dup p q ≤ 1 := by
  unfold dup; split_ifs <;> norm_num

theorem local_ancestor (d l : ℝ) {p q : Path} (h : p <+: q) :
    «local» d l p q = d + l * ((q.length : ℝ) - p.length) := by
  have he : dup p q = 1 := by simp [dup,lcp_of_prefix h]
  unfold «local» loss
  rw [he,lcp_of_prefix h]
  ring

theorem local_bounds (d l : ℝ) (hd : 0 ≤ d) (hl : 0 ≤ l)
    (p q : Path) (H : ℕ) (hp : p.length ≤ H) (hq : q.length ≤ H) :
    0 ≤ «local» d l p q ∧ «local» d l p q ≤ d + 2*l*H := by
  have hpl := prefix_length (lcp_prefix_left p q)
  have hql := prefix_length (lcp_prefix_right p q)
  have hlen : (0 : ℝ) ≤ (lcp p q).length := by positivity
  by_cases h : lcp p q = p ∨ lcp p q = q
  · have he : dup p q = 1 := by simp [dup,h]
    have hp' : ((lcp p q).length : ℝ) ≤ p.length := by exact_mod_cast hpl
    have hq' : ((lcp p q).length : ℝ) ≤ q.length := by exact_mod_cast hql
    have hpH : (p.length : ℝ) ≤ H := by exact_mod_cast hp
    have hqH : (q.length : ℝ) ≤ H := by exact_mod_cast hq
    have hlo : 0 ≤ (p.length : ℝ)+q.length-2*(lcp p q).length := by linarith
    have hhi : (p.length : ℝ)+q.length-2*(lcp p q).length ≤ 2*H := by linarith
    have hmul₀ := mul_nonneg hl hlo
    have hmul₁ := mul_le_mul_of_nonneg_left hhi hl
    unfold «local» loss; rw [he]
    constructor <;> nlinarith
  · have he : dup p q = 0 := by simp [dup,h]
    have hpne : lcp p q ≠ p := fun e => h (Or.inl e)
    have hqne : lcp p q ≠ q := fun e => h (Or.inr e)
    have hps : (lcp p q).length + 1 ≤ p.length := by
      have hn : (lcp p q).length ≠ p.length := fun e =>
        hpne (prefix_eq_of_length (lcp_prefix_left p q) e)
      omega
    have hqs : (lcp p q).length + 1 ≤ q.length := by
      have hn : (lcp p q).length ≠ q.length := fun e =>
        hqne (prefix_eq_of_length (lcp_prefix_right p q) e)
      omega
    have hp' : ((lcp p q).length : ℝ) + 1 ≤ p.length := by exact_mod_cast hps
    have hq' : ((lcp p q).length : ℝ) + 1 ≤ q.length := by exact_mod_cast hqs
    have hpH : (p.length : ℝ) ≤ H := by exact_mod_cast hp
    have hqH : (q.length : ℝ) ≤ H := by exact_mod_cast hq
    have hlo : 0 ≤ (p.length : ℝ)+q.length-2*(lcp p q).length-2 := by linarith
    have hhi : (p.length : ℝ)+q.length-2*(lcp p q).length-2 ≤ 2*H := by linarith
    have hmul₀ := mul_nonneg hl hlo
    have hmul₁ := mul_le_mul_of_nonneg_left hhi hl
    unfold «local» loss; rw [he]
    constructor <;> nlinarith

variable {A : Type*}

theorem tips_pos (t : Tree A) : 0 < tips t := by
  induction t with
  | leaf _ => simp [tips]
  | fork a b ha hb => simp only [tips]; omega

theorem height_bound (t : Tree A) : height t + 1 ≤ tips t := by
  induction t with
  | leaf _ => simp [height,tips]
  | fork a b ha hb =>
    have hpa := tips_pos a
    have hpb := tips_pos b
    simp only [height,tips]
    rcases le_total (height a) (height b) with h | h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h]; omega

theorem address_length [DecidableEq A] (s : Tree A) (a : A) :
    (address s a).length ≤ height s := by
  induction s with
  | leaf _ => simp [address,height]
  | fork u v hu hv =>
    simp only [address,height]
    split_ifs
    · have hh := le_max_left (height u) (height v)
      simp only [List.length_cons]; omega
    · have hh := le_max_right (height u) (height v)
      simp only [List.length_cons]; omega

theorem lca_length (addr : A → Path) (H : ℕ)
    (ha : ∀ a, (addr a).length ≤ H) (t : Tree A) : (lca addr t).length ≤ H := by
  induction t with
  | leaf a => exact ha a
  | fork a b h₁ h₂ =>
    exact le_trans (prefix_length (lcp_prefix_left _ _)) h₁

theorem cost_fork_comm (d l : ℝ) (addr : A → Path) (a b : Tree A) :
    cost d l addr (.fork a b) = cost d l addr (.fork b a) := by
  simp only [cost,local_comm d l (lca addr a) (lca addr b)]
  ring

theorem lca_iso (addr : A → Path) {t u : Tree A} (h : TreeIso t u) :
    lca addr t = lca addr u := by
  induction h with
  | leaf _ => rfl
  | fork h₁ h₂ i₁ i₂ => simp only [lca,i₁,i₂]
  | swap h₁ h₂ i₁ i₂ => simp only [lca,i₁,i₂,lcp_comm]

theorem cost_iso (d l : ℝ) (addr : A → Path) {t u : Tree A} (h : TreeIso t u) :
    cost d l addr t = cost d l addr u := by
  induction h with
  | leaf _ => rfl
  | fork h₁ h₂ i₁ i₂ => simp only [cost,i₁,i₂,lca_iso addr h₁,lca_iso addr h₂]
  | swap h₁ h₂ i₁ i₂ =>
    simp only [cost,i₁,i₂,lca_iso addr h₁,lca_iso addr h₂]
    rw [local_comm]; ring

theorem iso_refl (t : Tree A) : TreeIso t t := by
  induction t with
  | leaf a => exact .leaf a
  | fork a b ha hb => exact .fork ha hb

theorem unitLocal_cast (p q : Path) : (unitLocal p q : ℝ) = «local» 1 1 p q := by
  by_cases h : lcp p q = p ∨ lcp p q = q
  · simp [unitLocal,«local»,loss,dup,h] <;> ring
  · simp [unitLocal,«local»,loss,dup,h] <;> ring

theorem unitCost_cast (addr : A → Path) (t : Tree A) :
    (unitCost addr t : ℝ) = cost 1 1 addr t := by
  induction t with
  | leaf _ => simp [unitCost,cost]
  | fork a b ha hb => simp only [unitCost,cost,Int.cast_add,ha,hb,unitLocal_cast]

theorem rootedScore_cast {p : ℕ} (addr : A → Path) (F : Fin p → Tree A) :
    (rootedScore addr F : ℝ) = rootedTotal addr F := by
  simp only [rootedScore,rootedTotal,Int.cast_sum,unitCost_cast]

theorem valid_tips [DecidableEq A] {t : Tree A} (h : Valid t) :
    tips t = (labels t).card := by
  induction t with
  | leaf a => simp [tips,labels]
  | fork a b ha hb =>
    rcases h with ⟨h₁,h₂,hd⟩
    simp only [tips,labels,ha h₁,hb h₂,Finset.card_union_of_disjoint hd]

theorem species_tips [DecidableEq A] [Fintype A] (S : Species A) :
    tips S.tree = Fintype.card A := by
  have hfull : labels S.tree = Finset.univ := by
    ext a
    simp [S.full a]
  rw [valid_tips S.valid,hfull,Finset.card_univ]

end FixedRadiusHardness
