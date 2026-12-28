module

public import CalibratedDates.Identifiability

@[expose] public section

open Filter Finset
open scoped BigOperators Classical Topology
noncomputable section

namespace CalibratedDates

open MeasureTheory ProbabilityTheory Real

variable {p q : Gall} {s : ℕ}

private theorem root_moment (h : Allowed p) (s : ℕ) :
    (1+s*p.compression)*moment p .parents s = stamp p.compression p.root^s :=
  meet_transform h.factor ((h.young.trans h.leftAge).trans h.leftRoot).le s

private theorem primary_moment (h : Allowed p) (s : ℕ) :
    (1+s*p.compression)*moment p .first s =
      affineMoment p.compression p.root p.left p.share s :=
  sister_transform h.factor ((h.young.trans h.leftAge).trans h.leftRoot).le
    (h.young.trans h.leftAge).le s

private theorem secondary_moment (h : Allowed p) (s : ℕ) :
    (1+s*p.compression)*moment p .second s =
      affineMoment p.compression p.root p.right (1-p.share) s :=
  sister_transform h.factor ((h.young.trans h.leftAge).trans h.leftRoot).le
    (h.young.trans h.rightAge).le s

private theorem twins (h : Allowed p) :
    (1+p.compression)*moment p .both 1 = 1-delay p.compression p.root p.join p.share :=
  hybrid_transform h.factor ((h.young.trans h.leftAge).trans h.leftRoot).le h.young.le

theorem gall_unique (hp : Allowed p) (hq : Allowed q) (he : agrees p q) : p = q := by
  have h₁ := root_moment hp 1
  have h₂ := root_moment hp 2
  have h₃ := root_moment hq 1
  have h₄ := root_moment hq 2
  rw [he _ 1 (by simp)] at h₁
  rw [he _ 2 (by simp)] at h₂
  simp only [Nat.cast_one, Nat.cast_ofNat, one_mul, pow_one] at h₁ h₂ h₃ h₄
  obtain ⟨hb,hr⟩ := identify_clock hp.factor hq.factor (exp_pos _) h₁ h₃ h₂ h₄
  rw [← hb] at hr
  have hr' : p.root = q.root := mul_left_cancel₀ (neg_ne_zero.mpr hp.factor.ne')
    (exp_injective hr)
  have first (i : ℕ) (hi : i ∈ ({1,2} : Finset ℕ)) :
      affineMoment p.compression p.root p.left p.share i =
      affineMoment p.compression p.root q.left q.share i := by
    rw [← primary_moment hp, he _ i hi, hb, hr',primary_moment hq]
  obtain ⟨hl,hs⟩ := identify_parent hp.factor hp.leftRoot hp.split
    (first 1 (by simp)) (first 2 (by simp))
  have second (i : ℕ) (hi : i ∈ ({1,2} : Finset ℕ)) :
      affineMoment p.compression p.root p.right (1-p.share) i =
      affineMoment p.compression p.root q.right (1-q.share) i := by
    rw [← secondary_moment hp, he _ i hi, hb, hr',secondary_moment hq]
  have hu := (identify_parent hp.factor hp.rightRoot (sub_pos.mpr hp.interior)
    (second 1 (by simp)) (second 2 (by simp))).1
  have hz := twins hp
  rw [he _ 1 (by simp),hb,hr',hs,twins hq] at hz
  have hd : delay q.compression q.root q.join q.share =
      delay q.compression q.root p.join q.share := sub_right_inj.mp hz
  have hjoin : p.join = q.join := by
    rcases lt_trichotomy p.join q.join with h | h | h
    · exact False.elim ((delay_decreases hq.factor hq.split hq.interior h
        (hq.leftAge.trans hq.leftRoot)).ne hd)
    · exact h
    · exact False.elim ((delay_decreases hq.factor hq.split hq.interior h
        ((hp.leftAge.trans hp.leftRoot).trans_eq hr')).ne hd.symm)
  cases p
  cases q
  simp_all

end CalibratedDates
