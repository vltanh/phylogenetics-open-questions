module
public import CanonicalBinet.Defs
@[expose] public section

namespace CanonicalBinet

private theorem fixes_children_of_odd_power {n : ℕ} {M : Net n} {f : Equiv.Perm (Fin M.size)}
    (hf : RootSymmetry M f) {q : ℕ} (hq : Odd q) (hpow : f ^ q = 1)
    {u v : Fin M.size} (hu : f u = u) (hv : M.edge u v) (hdeg : deg (M.edge u) ≤ 2) :
    f v = v := by
  classical
  by_contra hne
  have step {w : Fin M.size} (hw : M.edge u w) : M.edge u (f w) := by
    rw [← hu]; exact (hf.2 u w).mp hw
  have square : f (f v) = v := by
    by_contra hsq
    have hthird : f (f v) ≠ f v := fun h => hne (f.injective h)
    have hsubset : ({v, f v, f (f v)} : Finset (Fin M.size)) ⊆ Finset.univ.filter (M.edge u) := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · simp [hv]
      · simp [step hv]
      · simp [step (step hv)]
    have hcard := Finset.card_le_card hsubset
    rw [Finset.card_insert_of_notMem (by simp [Ne.symm hne, Ne.symm hsq]),
      Finset.card_insert_of_notMem (by simp [Ne.symm hthird]), Finset.card_singleton] at hcard
    change 1 + 1 + 1 ≤ deg (M.edge u) at hcard
    omega
  have evenFix (k : ℕ) : ((f ^ 2) ^ k) v = v := by
    induction k with
    | zero => rfl
    | succ k hk =>
      rw [pow_succ']
      change (f ^ 2) (((f ^ 2) ^ k) v) = v
      rw [hk]
      simpa [pow_two] using square
  obtain ⟨k, rfl⟩ := hq
  rw [pow_succ', pow_mul] at hpow
  have atv := congrArg (fun g : Equiv.Perm (Fin M.size) => g v) hpow
  change f (((f ^ 2) ^ k) v) = v at atv
  exact hne (by simpa only [evenFix] using atv)

/-- Every root-preserving automorphism of a reachable outdegree-two graph belongs to a finite 2-group. -/
theorem rootAut_isPGroup {n : ℕ} (M : Net n) (reach : ∀ v, Reach M.edge M.root v)
    (degree : ∀ v, deg (M.edge v) ≤ 2) : IsPGroup 2 (rootAut M) := by
  classical
  rw [isPGroup_iff_primeFactors_card_subset (by decide : (2 : ℕ) ≠ 0)]
  intro q hq
  have hprime := Nat.prime_of_mem_primeFactors hq
  by_cases heq : q = 2
  · subst q; exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_rfl, by decide⟩
  let : Fact q.Prime := ⟨hprime⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := rootAut M) q (Nat.dvd_of_mem_primeFactors hq)
  have hgpow : g ^ q = 1 := by rw [← hg, pow_orderOf_eq_one]
  let f : Equiv.Perm (Fin M.size) := g
  have hf : RootSymmetry M f := g.property
  have hfpow : f ^ q = 1 := congrArg (fun x : rootAut M => (x : Equiv.Perm (Fin M.size))) hgpow
  have fixed (v : Fin M.size) : f v = v := by
    induction reach v with
    | refl => exact hf.1
    | tail _ hv ih => exact fixes_children_of_odd_power hf (hprime.odd_of_ne_two heq) hfpow ih hv (degree _)
  have hone : g = 1 := Subtype.ext (Equiv.ext fixed)
  rw [hone, orderOf_one] at hg
  exact (hprime.ne_one hg.symm).elim


/-- A binary display cannot preserve a subgroup whose order has an odd prime divisor. -/
theorem binary_symmetries_necessary {n : ℕ} (M : Net n) (binary : M.Binary)
    (H : Subgroup (Equiv.Perm (Fin n))) (lifts : ∀ p ∈ H, Lift M M p) :
    ∃ a : ℕ, Nat.card H = 2 ^ a := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have graphGroup := rootAut_isPGroup M (fun v => (binary.1.2.1 v).1) binary.2
  have pairsGroup : IsPGroup 2 (liftPairs M) := by
    apply graphGroup.of_injective ((MonoidHom.fst _ _).comp (liftPairs M).subtype)
    intro u v h
    have hfirst : u.val.1 = v.val.1 := h
    refine Subtype.ext (Prod.ext hfirst (Equiv.ext (fun x => ?_)))
    apply binary.1.1
    rw [← u.property x, ← v.property x, hfirst]
  have labelGroup : IsPGroup 2 (labelAut M) := pairsGroup.map _
  have subgroup : H ≤ labelAut M := fun p hp => (mem_labelAut_iff_lift M p).mpr (lifts p hp)
  exact (labelGroup.to_le subgroup).exists_card_eq


/-- No binary network on three leaves lifts every permutation of the leaves. -/
theorem three_taxon_obstruction (M : Net 3) (binary : M.Binary) :
    ¬ ∀ p : Equiv.Perm (Fin 3), Lift M M p := by
  intro h
  obtain ⟨a, ha⟩ := binary_symmetries_necessary M binary ⊤ (fun p _ => h p)
  rw [Subgroup.card_top, Nat.card_perm, Nat.card_fin] at ha
  have impossible : (6 : ℕ) ≠ 2 ^ a := by
    intro eq
    have hd : 3 ∣ 2 ^ a := eq ▸ (by decide : 3 ∣ (6 : ℕ))
    exact (by decide : ¬3 ∣ (2 : ℕ)) (Nat.Prime.dvd_of_dvd_pow Nat.prime_three hd)
  exact impossible ha

private theorem groupSize_eq_card {n : ℕ} (B : Data n) : groupSize B = Nat.card (profileAut B) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

private theorem orbitSize_eq_index {n : ℕ} (B : Data n) (M : Net n) :
    orbitSize B M = (displayStabilizer B M).index := by
  classical
  rw [Subgroup.index_eq_card_div, ← groupSize_eq_card]
  unfold orbitSize
  congr 1
  let e : {p : Equiv.Perm (Fin n) // preserves B p ∧ Lift M M p} ≃ displayStabilizer B M :=
    ⟨fun p => ⟨⟨p, p.property.1⟩, (mem_labelAut_iff_lift M p).mpr p.property.2⟩,
      fun p => ⟨p.val, p.val.property, (mem_labelAut_iff_lift M p.val).mp p.property⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]

private theorem displayStabilizer_isPGroup {n : ℕ} (B : Data n) (M : Net n)
    (binary : M.Binary) : IsPGroup 2 (displayStabilizer B M) := by
  let S := displayStabilizer B M
  let f := (profileAut B).subtype.comp S.subtype
  obtain ⟨a, ha⟩ := binary_symmetries_necessary M binary (S.map (profileAut B).subtype) (by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact (mem_labelAut_iff_lift M q).mp hq)
  have hf : Function.Injective f := Subtype.val_injective.comp Subtype.val_injective
  let incl : S →* S.map (profileAut B).subtype :=
    f.codRestrict _ (fun p => ⟨p.val, p.property, rfl⟩)
  exact (IsPGroup.of_card ha).of_injective incl (fun _ _ h => hf (congrArg (fun z : S.map (profileAut B).subtype =>
    (z : Equiv.Perm (Fin n))) h))

/-- The odd part of the input symmetry group order divides the orbit size of every binary display. -/
theorem odd_part_divides_orbits {n : ℕ} (B : Data n) :
    ∃ d a : ℕ, Odd d ∧ groupSize B = d * 2 ^ a ∧
      ∀ M, M.Binary → d ∣ orbitSize B M := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 2 (profileAut B) := Classical.choice inferInstance
  refine ⟨P.index, (Nat.card (profileAut B)).factorization 2,
    Nat.odd_iff.mpr (by have := P.not_dvd_index; omega), ?_, ?_⟩
  · rw [groupSize_eq_card, ← P.card_eq_multiplicity, Subgroup.index_mul_card]
  · intro M binary
    obtain ⟨Q, hQ⟩ := (displayStabilizer_isPGroup B M binary).exists_le_sylow
    have hIndex : P.index = Q.index := by
      rw [Subgroup.index_eq_card_div, Subgroup.index_eq_card_div, P.card_eq_multiplicity,
        Q.card_eq_multiplicity]
    rw [orbitSize_eq_index, hIndex]
    exact Subgroup.index_dvd_of_le hQ

/-- A binary level-one display realizing a Sylow subgroup attains the odd part of the group order. -/
theorem least_orbit_of_sylow_display {n : ℕ} (B : Data n)
    (P : Sylow 2 (profileAut B)) (M : Net n) (binary : BinaryDisplay B M)
    (lifts : ∀ p ∈ (P : Subgroup (profileAut B)), Lift M M p) :
    Odd (orbitSize B M) ∧
      groupSize B = orbitSize B M * 2 ^ (Nat.card (profileAut B)).factorization 2 ∧
      ∀ N, BinaryDisplay B N → orbitSize B M ∣ orbitSize B N := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hle : (P : Subgroup (profileAut B)) ≤ displayStabilizer B M :=
    fun p hp => (mem_labelAut_iff_lift M p).mpr (lifts p hp)
  have heq : displayStabilizer B M = P :=
    P.maximal_isPGroup.eq_of_ge (displayStabilizer_isPGroup B M binary.1) hle
  rw [orbitSize_eq_index, heq]
  refine ⟨Nat.odd_iff.mpr (by have := P.not_dvd_index; omega), ?_, ?_⟩
  · rw [groupSize_eq_card, ← P.card_eq_multiplicity, Subgroup.index_mul_card]
  · intro N hN
    obtain ⟨Q, hQ⟩ := (displayStabilizer_isPGroup B N hN.1).exists_le_sylow
    have hIndex : P.index = Q.index := by
      rw [Subgroup.index_eq_card_div, Subgroup.index_eq_card_div, P.card_eq_multiplicity,
        Q.card_eq_multiplicity]
    rw [orbitSize_eq_index, hIndex]
    exact Subgroup.index_dvd_of_le hQ

end CanonicalBinet
