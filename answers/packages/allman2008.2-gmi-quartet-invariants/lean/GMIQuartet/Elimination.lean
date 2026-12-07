module
public import GMIQuartet.Polynomial

public section

namespace GMIQuartet

theorem auxiliary_elimination (k : ℕ) [NeZero k] (f : ObservedRing k) :
    f ∈ (auxiliaryIdeal k).comap (auxiliaryInclusion k) ↔
      ∃ m : ℕ, delta k ^ m * f ∈ selectedIdeal k := by
  let i := auxiliaryInclusion k
  let J := selectedIdeal k
  let d := delta k
  let z : MvPolynomial (Option (Visible k)) ℂ := MvPolynomial.X none
  let q := Ideal.Quotient.mk J
  let d' := q d
  let L := Localization.Away d'
  let ι : ObservedRing k →+* L := (algebraMap _ L).comp q
  let inv : L := IsLocalization.Away.invSelf d'
  let e := MvPolynomial.eval₂Hom (ι.comp MvPolynomial.C)
    (fun x : Option (Visible k) => x.elim inv (fun j => ι (MvPolynomial.X j)))
  have ei : e.comp i = ι := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [e, i, auxiliaryInclusion]
    · intro j
      simp [e, i, auxiliaryInclusion]
  have eval_i (g : ObservedRing k) : e (i g) = ι g := DFunLike.congr_fun ei g
  have e_rel : e (1 - z * i d) = 0 := by
    rw [map_sub, map_one, map_mul, eval_i]
    have ez : e z = inv := by simp [e, z]
    rw [ez]
    change 1 - inv * algebraMap _ L d' = 0
    rw [mul_comm inv, IsLocalization.Away.mul_invSelf, sub_self]
  have ker_le : auxiliaryIdeal k ≤ RingHom.ker e := by
    refine Ideal.span_le.mpr ?_
    rintro g (⟨p, hp, rfl⟩ | hg)
    · have hq : q p = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hp)
      exact RingHom.mem_ker.mpr (by rw [eval_i]; change algebraMap _ L (q p) = 0; rw [hq, map_zero])
    · obtain rfl := Set.mem_singleton_iff.mp hg
      exact RingHom.mem_ker.mpr e_rel
  constructor
  · intro hf
    have hz : algebraMap _ L (q f) = 0 := by
      change ι f = 0
      rw [← eval_i]
      exact RingHom.mem_ker.mp (ker_le hf)
    obtain ⟨s, hm⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers d') L (q f)).mp hz
    obtain ⟨m, he⟩ := s.property
    refine ⟨m, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
    rw [map_mul, map_pow]
    change d' ^ m * q f = 0
    change d' ^ m = ↑s at he
    rw [he]
    exact hm
  · rintro ⟨m, hm⟩
    let r := Ideal.Quotient.mk (auxiliaryIdeal k)
    have liftJ : J ≤ (auxiliaryIdeal k).comap i := by
      apply Ideal.span_le.mpr
      exact fun p hp => Ideal.subset_span (Or.inl ⟨p, hp, rfl⟩)
    have hmul : r (i (d ^ m * f)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (liftJ hm)
    have hrel : r (1 - z * i d) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inr rfl))
    have hprod : r z * r (i d) = 1 := by
      rw [map_sub, map_one, map_mul, sub_eq_zero] at hrel
      exact hrel.symm
    change i f ∈ auxiliaryIdeal k
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change r (i f) = 0
    calc
      r (i f) = (r z * r (i d)) ^ m * r (i f) := by rw [hprod, one_pow, one_mul]
      _ = r z ^ m * r (i (d ^ m * f)) := by simp only [map_mul, map_pow, mul_pow, mul_assoc]
      _ = 0 := by rw [hmul, mul_zero]

theorem saturation_containment (k : ℕ) [NeZero k] (hk : 2 ≤ k)
    (hd : delta k ∉ projectedIdeal k) :
    (auxiliaryIdeal k).comap (auxiliaryInclusion k) ≤ projectedIdeal k := by
  intro f hf
  obtain ⟨m, hm⟩ := (auxiliary_elimination k f).mp hf
  have hp := projectedIdeal_prime k
  rcases hp.mem_or_mem (generators_vanish k hk hm) with h | h
  · exact (hd (hp.mem_of_pow_mem m h)).elim
  · exact h

end GMIQuartet
