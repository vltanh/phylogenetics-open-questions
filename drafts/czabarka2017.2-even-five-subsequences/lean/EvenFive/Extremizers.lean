import EvenFive.Inequalities

namespace EvenFive
open RTree

def BalancedAboveFour : RTree → Prop
  | .leaf => True
  | .node l r =>
      (8≤leaves l + leaves r → leaves l=leaves r) ∧
      BalancedAboveFour l ∧ BalancedAboveFour r

theorem balanced_small (t : RTree) (h : leaves t < 8) :
    BalancedAboveFour t := by
  induction t with
  | leaf => trivial
  | node l r ihl ihr =>
      have hl := leaves_pos l
      have hr := leaves_pos r
      refine ⟨?_, ihl (by simp only [leaves] at h; omega),
        ihr (by simp only [leaves] at h; omega)⟩
      intro hn
      simp only [leaves] at h
      omega

/-- Exact power-of-two bound, including all equality cases. -/
theorem power_four_bound (h : ℕ) (t : RTree)
    (ht : leaves t=4*2^h) :
    0≤energy t ∧ (energy t=0 ↔ BalancedAboveFour t) := by
  induction h generalizing t with
  | zero =>
      have hn : leaves t=4 := by simpa using ht
      have he := energy_four t hn
      exact ⟨le_of_eq he.symm,
        ⟨fun _ => balanced_small t (by omega), fun _ => he⟩⟩
  | succ h ih =>
      cases t with
      | leaf =>
          have hp : 0<2^h := pow_pos (by decide) h
          simp [leaves, pow_succ] at ht
          omega
      | node l r =>
          have hp : 0<2^h := pow_pos (by decide) h
          have ht' : leaves l + leaves r = 8 * 2^h := by
            calc
              leaves l + leaves r = 4 * 2^(h+1) := ht
              _ = 8 * 2^h := by rw [pow_succ]; ring
          have hb : 8≤leaves l+leaves r := by omega
          by_cases heq : leaves l=leaves r
          · have hl : leaves l=4*2^h := by omega
            have hr : leaves r=4*2^h := by omega
            obtain ⟨hil, hifl⟩ := ih l hl
            obtain ⟨hir, hifr⟩ := ih r hr
            have hsplit : energy (.node l r)=energy l+energy r := by
              rw [energy_split, heq, G_equal, add_zero]
            have hbalanced : BalancedAboveFour (.node l r) ↔
                BalancedAboveFour l ∧ BalancedAboveFour r := by
              simp [BalancedAboveFour, hb, heq]
            rw [hsplit]
            constructor
            · linarith
            · rw [hbalanced]
              constructor
              · intro hz
                have zl : energy l=0 := by linarith
                have zr : energy r=0 := by linarith
                exact ⟨hifl.mp zl,hifr.mp zr⟩
              · rintro ⟨el,er⟩
                rw [hifl.mpr el,hifr.mpr er]
                ring
          · have hg := gap_gt_size (leaves l) (leaves r)
              (leaves_pos l) (leaves_pos r) heq (by omega)
            have hil := energy_lower l
            have hir := energy_lower r
            have hpos : 0<energy (.node l r) := by
              rw [energy_split]
              push_cast at hg ⊢
              linarith
            have hnot : ¬ BalancedAboveFour (.node l r) := by
              intro hs
              exact heq (hs.1 hb)
            exact ⟨le_of_lt hpos,
              ⟨fun hzero => (ne_of_gt hpos hzero).elim,
                fun hbal => (hnot hbal).elim⟩⟩

theorem fourTower_energy (h : ℕ) : energy (fourTower h)=0 := by
  induction h with
  | zero =>
      norm_num [fourTower, fourBase, energy, P, q5, cross, c2, c3]
  | succ h ih =>
      rw [show fourTower (h+1)=.node (fourTower h) (fourTower h) from rfl,
        energy_split, G_equal, add_zero, ih]
      ring

theorem five_maximum_power_of_two (h : ℕ) (t : RTree)
    (ht : leaves t=4*2^h) :
    q5 t≤P (4*2^h) ∧
    (q5 t=P (4*2^h) ↔ BalancedAboveFour t) := by
  obtain ⟨hb,he⟩ := power_four_bound h t ht
  unfold energy at hb he
  rw [ht] at hb he
  constructor
  · linarith
  · constructor
    · intro hh
      apply he.mp
      linarith
    · intro hh
      have hz:=he.mpr hh
      linarith

def threeBaseFlipped : RTree := .node (.node .leaf .leaf) .leaf

inductive ThreeExtremal : RTree → Prop
  | base_left : ThreeExtremal threeBase
  | base_right : ThreeExtremal threeBaseFlipped
  | fork {l r : RTree} (hl : ThreeExtremal l) (hr : ThreeExtremal r)
      (heq : leaves l=leaves r) : ThreeExtremal (.node l r)

private theorem one_is_leaf (t : RTree) (h : leaves t=1) : t=.leaf := by
  cases t with
  | leaf => rfl
  | node l r =>
      have hl:=leaves_pos l
      have hr:=leaves_pos r
      simp only [leaves] at h
      omega

private theorem two_is_cherry (t : RTree) (h : leaves t=2) :
    t=.node .leaf .leaf := by
  cases t with
  | leaf => simp only [leaves] at h; omega
  | node l r =>
      have hl := leaves_pos l
      have hr := leaves_pos r
      have h1 : leaves l=1 := by simp only [leaves] at h; omega
      have h2 : leaves r=1 := by simp only [leaves] at h; omega
      rw [one_is_leaf l h1,one_is_leaf r h2]

private theorem three_shape (t : RTree) (h : leaves t=3) :
    t=threeBase ∨ t=threeBaseFlipped := by
  cases t with
  | leaf => simp only [leaves] at h; omega
  | node l r =>
      have hl:=leaves_pos l
      have hr:=leaves_pos r
      have hc : (leaves l=1 ∧ leaves r=2) ∨
          (leaves l=2 ∧ leaves r=1) := by
        simp only [leaves] at h
        omega
      rcases hc with ⟨ha,hb⟩|⟨ha,hb⟩
      · left; rw [one_is_leaf l ha,two_is_cherry r hb]; rfl
      · right; rw [two_is_cherry l ha,one_is_leaf r hb]; rfl

private theorem gap_pos_of_unequal (a b : ℕ) (ha : 0<a) (hb : 0<b)
    (h4 : 4≤a+b) (hne : a≠b) : 0<G a b := by
  have ha' : (0:ℚ)<a := by exact_mod_cast ha
  have hb' : (0:ℚ)<b := by exact_mod_cast hb
  have hf : (0:ℚ)<7*((a:ℚ)+(b:ℚ))-27 := by
    have hn : 27<7*(a+b) := by omega
    apply sub_pos.mpr
    exact_mod_cast hn
  have hd : ((a:ℚ)-(b:ℚ))≠0 := by
    intro he
    have he' : (a:ℚ)=b := sub_eq_zero.mp he
    exact hne (by exact_mod_cast he')
  have hsq : 0<((a:ℚ)-(b:ℚ))^2 := sq_pos_of_ne_zero hd
  unfold G
  positivity

/-- All global-envelope equality cases, expressed on ordered representatives. -/
theorem energy_equality_iff_three_extremal (t : RTree) :
    energy t=-(leaves t:ℚ)/63 ↔ ThreeExtremal t := by
  induction t with
  | leaf =>
      have hn : ¬ThreeExtremal .leaf := by intro ht; cases ht
      norm_num [energy, P, q5, leaves, hn]
  | node l r ihl ihr =>
      have hp:=leaves_pos l
      have hq:=leaves_pos r
      by_cases hs : leaves (.node l r)≤3
      · have hsmall := energy_small (.node l r) hs
        have hn : 2≤leaves (.node l r) := by simp [leaves]; omega
        by_cases h3 : leaves (.node l r)=3
        · obtain hb|hb := three_shape (.node l r) h3
          · rw [hb]
            constructor
            · intro _; exact ThreeExtremal.base_left
            · intro _; norm_num [energy, P, q5, cross, c2, c3, threeBase]
          · rw [hb]
            constructor
            · intro _; exact ThreeExtremal.base_right
            · intro _; norm_num [energy, P, q5, cross, c2, c3, threeBaseFlipped]
        · have h2 : leaves (.node l r)=2 := by omega
          rw [two_is_cherry (.node l r) h2]
          have hn : ¬ThreeExtremal (.node .leaf .leaf) := by
            intro ht
            cases ht with
            | fork hl _ _ => cases hl
          norm_num [energy, P, q5, cross, c2, c3, leaves, hn]
      · have h4 : 4≤leaves l+leaves r := by
          simp only [leaves] at hs
          omega
        have hg:=gap_nonneg (leaves l) (leaves r) hp hq h4
        have hil:=energy_lower l
        have hir:=energy_lower r
        constructor
        · intro he
          have hgap : G (leaves l) (leaves r)=0 := by
            rw [energy_split] at he
            simp only [leaves] at he
            push_cast at he
            linarith
          have hab : leaves l=leaves r := by
            by_contra hn
            exact (ne_of_gt (gap_pos_of_unequal _ _ hp hq h4 hn)) hgap
          have hle : energy l=-(leaves l:ℚ)/63 := by
            rw [energy_split] at he
            simp only [leaves] at he
            push_cast at he
            linarith
          have hre : energy r=-(leaves r:ℚ)/63 := by
            rw [energy_split] at he
            simp only [leaves] at he
            push_cast at he
            linarith
          exact ThreeExtremal.fork (ihl.mp hle) (ihr.mp hre) hab
        · intro ht
          cases ht with
          | base_left => norm_num [leaves] at h4
          | base_right => norm_num [leaves] at h4
          | fork hl hr hab =>
              rw [energy_split, hab, G_equal]
              have hle:=ihl.mpr hl
              have hre:=ihr.mpr hr
              simp only [leaves]
              push_cast
              linarith

theorem threeTower_energy (h : ℕ) :
    energy (threeTower h)=-(leaves (threeTower h):ℚ)/63 := by
  induction h with
  | zero =>
      norm_num [threeTower, threeBase, energy, P, q5, cross, c2, c3]
  | succ h ih =>
      rw [show threeTower (h+1)=.node (threeTower h) (threeTower h) from rfl,
        energy_split, G_equal, add_zero]
      simp only [leaves]
      push_cast
      linarith

theorem five_global_with_equality (t : RTree) :
    q5 t≤P (leaves t)+(leaves t:ℚ)/63 ∧
    (q5 t=P (leaves t)+(leaves t:ℚ)/63 ↔ ThreeExtremal t) := by
  constructor
  · exact global_five_bound t
  · rw [← energy_equality_iff_three_extremal]
    unfold energy
    constructor <;> intro h <;> linarith

end EvenFive
