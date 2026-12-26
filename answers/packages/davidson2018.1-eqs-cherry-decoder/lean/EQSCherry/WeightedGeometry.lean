module

public import EQSCherry.Recovery

@[expose] public section

namespace EQSCherry
open Finset
open scoped BigOperators
variable {α β ι : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq ι]

theorem weightedMass_mono {I : Finset ι} {w : ι → ℝ} {P R : ι → Prop}
    (hw : ∀ i ∈ I, 0 ≤ w i) (h : ∀ i ∈ I, P i → R i) :
    weightedMass I w P ≤ weightedMass I w R := by
  classical
  unfold weightedMass
  apply sum_le_sum
  intro i hi
  by_cases hp : P i
  · simp [hp,h i hi hp]
  · by_cases hr : R i
    · simpa [hp,hr] using hw i hi
    · simp [hp,hr]

theorem weightedMass_congr {I : Finset ι} {w : ι → ℝ} {P R : ι → Prop}
    (h : ∀ i ∈ I, P i ↔ R i) : weightedMass I w P = weightedMass I w R := by
  classical
  unfold weightedMass
  apply sum_congr rfl
  intro i hi
  rw [h i hi]

theorem weightedMass_subset {I J : Finset ι} {w : ι → ℝ} {P : ι → Prop}
    (hw : ∀ i ∈ I, 0 ≤ w i) (sub : J ⊆ I) :
    weightedMass J w P ≤ weightedMass I w P := by
  classical
  unfold weightedMass
  apply sum_le_sum_of_subset_of_nonneg sub
  intro i hi _
  split_ifs
  · exact hw i hi
  · exact le_rfl

theorem weightedMass_filter (I : Finset ι) (w : ι → ℝ) (P R : ι → Prop)
    [DecidablePred P] :
    weightedMass (I.filter P) w R = weightedMass I w (fun i => P i ∧ R i) := by
  classical
  unfold weightedMass
  rw [sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases hp : P i <;> by_cases hr : R i <;> simp [hp,hr]

theorem weightedMass_partition {I J : Finset ι} (w : ι → ℝ) (P : ι → Prop)
    (sub : J ⊆ I) :
    weightedMass (I \ J) w P + weightedMass J w P = weightedMass I w P := by
  classical
  exact sum_sdiff sub

/-- A true cherry has a literal vertex with its two singleton ports. -/
theorem cherry_tripod {U : Finset α} {S : Finset (Finset α)}
    (hS : BinarySystem U S) {x y : α} (hx : x ∈ U) (hy : y ∈ U)
    (ch : Cherry S x y) :
    ∃ V, Tripod U S V ∧ {x} ∈ V ∧ {y} ∈ V := by
  let C := U \ {x,y}
  have cS : C ∈ S := hS.complement _ ch.2
  have xc : x ∉ C := by simp [C]
  have yc : y ∉ C := by simp [C]
  have xy : ({x} : Finset α) ≠ {y} := by simpa using ch.1
  have cx : C ≠ {x} := fun eq => xc (eq.symm ▸ mem_singleton_self x)
  have cy : C ≠ {y} := fun eq => yc (eq.symm ▸ mem_singleton_self y)
  refine ⟨{{x},{y},C},⟨?_,?_,?_,?_⟩,by simp,by simp⟩
  · intro A hm
    simp only [mem_insert,mem_singleton] at hm
    rcases hm with rfl|rfl|rfl
    · exact hS.singleton x hx
    · exact hS.singleton y hy
    · exact cS
  · simp [xy,cx,cy,Ne.symm cx,Ne.symm cy]
  · intro A hA B hB ne
    simp only [mem_insert,mem_singleton] at hA hB
    rcases hA with rfl|rfl|rfl <;> rcases hB with rfl|rfl|rfl
    all_goals first | exact (ne rfl).elim |
      simpa [disjoint_singleton_left,disjoint_singleton_right] using ch.1 |
      simpa [disjoint_singleton_left,disjoint_singleton_right] using ch.1.symm |
      simpa [disjoint_singleton_left,disjoint_singleton_right] using xc |
      simpa [disjoint_singleton_left,disjoint_singleton_right] using yc
  · simp only [biUnion_insert,singleton_biUnion,id_eq]
    ext z
    by_cases zx : z=x <;> by_cases zy : z=y <;> simp_all [C]

/-- If two singleton ports contain a,b, all other distinct leaves occur in the
third branch. This is an actual tripod-membership lemma, not an error assumption. -/
theorem singleton_ports_at {U : Finset α} {S V : Finset (Finset α)}
    (hV : Tripod U S V) {a b c d : α} (ha : {a} ∈ V) (hb : {b} ∈ V)
    (ab : a ≠ b) (cu : c ∈ U) (du : d ∈ U)
    (ca : c ≠ a) (cb : c ≠ b) (da : d ≠ a) (db : d ≠ b) :
    At V a b c d := by
  have sn : ({a} : Finset α) ≠ {b} := by simpa using ab
  have notsub : ¬V ⊆ {{a},{b}} := by
    intro sub
    have le := card_le_card sub
    have two : ({{a},{b}} : Finset (Finset α)).card=2 := by simp [sn]
    rw [hV.three,two] at le
    omega
  obtain ⟨C,hC,notpair⟩ := not_subset.mp notsub
  have ca' : C ≠ {a} := fun eq => notpair (by simp [eq])
  have cb' : C ≠ {b} := fun eq => notpair (by simp [eq])
  have veq := tripod_eq_three hV ha hb hC sn ca'.symm cb'.symm
  have cov := hV.cover
  simp only [veq,biUnion_insert,singleton_biUnion,id_eq] at cov
  have cc : c ∈ C := by
    have h : c ∈ ({a} : Finset α) ∪ ({b} ∪ C) := cov.symm ▸ cu
    simpa [ca,cb] using h
  have dc : d ∈ C := by
    have h : d ∈ ({a} : Finset α) ∪ ({b} ∪ C) := cov.symm ▸ du
    simpa [da,db] using h
  exact ⟨{a},ha,{b},hb,C,hC,sn,ca'.symm,cb'.symm,
    mem_singleton_self a,mem_singleton_self b,cc,dc⟩

/-- A separating record at a true cherry contributes to pollution at its vertex. -/
theorem separated_badAt {U : Finset α} {S V : Finset (Finset α)}
    (hV : Tripod U S V) {q : Quartet α} (hd : q.Distinct) (hu : q.In U)
    {x y : α} (hx : {x} ∈ V) (hy : {y} ∈ V) (sep : Separated q x y) :
    BadAt V q := by
  rcases hd with ⟨ab,ac,ad,bc,bd,cd⟩
  rcases hu with ⟨au,bu,cu,du⟩
  rcases sep with ⟨h1,h2⟩|⟨h1,h2⟩
  all_goals rcases h1 with rfl|rfl <;> rcases h2 with rfl|rfl
  all_goals unfold BadAt
  all_goals first
    | exact Or.inl (singleton_ports_at hV hx hy ac bu du ab.symm bc ad.symm cd.symm)
    | exact Or.inr (Or.inl (singleton_ports_at hV hx hy ad bu cu ab.symm bd ac.symm cd))
    | exact Or.inr (Or.inr (Or.inl (singleton_ports_at hV hx hy bc au du ab ac bd.symm cd.symm)))
    | exact Or.inr (Or.inr (Or.inr (singleton_ports_at hV hx hy bd au cu ab ad bc.symm cd)))
    | exact Or.inl (singleton_ports_at hV hy hx ac bu du ab.symm bc ad.symm cd.symm)
    | exact Or.inr (Or.inl (singleton_ports_at hV hy hx ad bu cu ab.symm bd ac.symm cd))
    | exact Or.inr (Or.inr (Or.inl (singleton_ports_at hV hy hx bc au du ab ac bd.symm cd.symm)))
    | exact Or.inr (Or.inr (Or.inr (singleton_ports_at hV hy hx bd au cu ab ad bc.symm cd)))

/-- A displayed resolution cannot be wrong across any true vertex. -/
theorem displayed_not_badAt {U : Finset α} {S V : Finset (Finset α)}
    (hS : BinarySystem U S) (hV : Tripod U S V) {q : Quartet α}
    (hq : Displayed U S q) : ¬BadAt V q := by
  obtain ⟨_,qin,A,aS,qa,qb,qc,qd⟩ := hq
  have crossImpossible : ∀ a b c d : α,
      a ∈ A → b ∈ A → c ∉ A → d ∉ A →
      a ∈ U → b ∈ U → c ∈ U → d ∈ U → ¬At V a c b d := by
    intro a b c d aA bA cA dA au bu cu du endpoint
    obtain ⟨B,bV,C,cV,D,dV,bc,bd,cd,aB,cC,bD,dD⟩ := endpoint
    have aD : a ∉ D := fun h => disjoint_left.mp (hV.disjoint _ bV _ dV bd) aB h
    have cD : c ∉ D := fun h => disjoint_left.mp (hV.disjoint _ cV _ dV cd) cC h
    exact no_four_quadrants (hS.compatible _ aS _ (hV.sides _ dV))
      bu au du cu bA aA dA cA bD aD dD cD
  intro bad
  rcases bad with h|h|h|h
  · exact crossImpossible q.a q.b q.c q.d qa qb qc qd qin.1 qin.2.1 qin.2.2.1 qin.2.2.2 h
  · exact crossImpossible q.a q.b q.d q.c qa qb qd qc qin.1 qin.2.1 qin.2.2.2 qin.2.2.1 h
  · exact crossImpossible q.b q.a q.c q.d qb qa qc qd qin.2.1 qin.1 qin.2.2.1 qin.2.2.2 h
  · exact crossImpossible q.b q.a q.d q.c qb qa qd qc qin.2.1 qin.1 qin.2.2.2 qin.2.2.1 h

/-- A quartet placement at a quotient vertex pulls back to exactly the same
placement at its original vertex. -/
theorem pullback_at {U : Finset α} {S : Finset (Finset α)} (f : α → β)
    {V : Finset (Finset β)} (hV : Tripod (U.image f) (quotientSides U f S) V)
    {a b c d : α} (au : a ∈ U) (bu : b ∈ U) (cu : c ∈ U) (du : d ∈ U)
    (endpoint : At V (f a) (f b) (f c) (f d)) : At (V.image (pull U f)) a b c d := by
  obtain ⟨A,aV,B,bV,C,cV,ab,ac,bc,aA,bB,cC,dC⟩ := endpoint
  have bound : ∀ D ∈ V, D ⊆ U.image f :=
    fun D hD => (mem_quotientSides.mp (hV.sides D hD)).1
  refine ⟨pull U f A,mem_image_of_mem _ aV,pull U f B,mem_image_of_mem _ bV,
    pull U f C,mem_image_of_mem _ cV,?_,?_,?_,
    mem_pull.mpr ⟨au,aA⟩,mem_pull.mpr ⟨bu,bB⟩,
    mem_pull.mpr ⟨cu,cC⟩,mem_pull.mpr ⟨du,dC⟩⟩
  · intro eq; exact ab (pull_injective (bound A aV) (bound B bV) eq)
  · intro eq; exact ac (pull_injective (bound A aV) (bound C cV) eq)
  · intro eq; exact bc (pull_injective (bound B bV) (bound C cV) eq)

theorem badAt_pullback {U : Finset α} {S : Finset (Finset α)} (f : α → β)
    {V : Finset (Finset β)} (hV : Tripod (U.image f) (quotientSides U f S) V)
    {q : Quartet α} (qin : q.In U) (bad : BadAt V (q.map f)) :
    BadAt (V.image (pull U f)) q := by
  rcases bad with h|h|h|h
  · exact Or.inl (pullback_at f hV qin.1 qin.2.2.1 qin.2.1 qin.2.2.2 h)
  · exact Or.inr (Or.inl (pullback_at f hV qin.1 qin.2.2.2 qin.2.1 qin.2.2.1 h))
  · exact Or.inr (Or.inr (Or.inl (pullback_at f hV qin.2.1 qin.2.2.1 qin.1 qin.2.2.2 h)))
  · exact Or.inr (Or.inr (Or.inr (pullback_at f hV qin.2.1 qin.2.2.2 qin.1 qin.2.2.1 h)))

/-- Correct path mass cannot decrease under a pendant quotient: every original
witness between the lifted vertices has four distinct image labels and survives. -/
theorem weightedCover_quotient {U : Finset α} {S : Finset (Finset α)}
    (f : α → β) {I : Finset ι} {w : ι → ℝ} {q : ι → Quartet α} {coverage : ℝ}
    (hw : ∀ i ∈ I, 0 ≤ w i) (cover : WeightedCover U S I w q coverage) :
    WeightedCover (U.image f) (quotientSides U f S) (weightedLive I f q) w
      (fun i => (q i).map f) coverage := by
  intro V hV W hW ne
  have lower := cover _ (lift_tripod f hV) _ (lift_tripod f hW)
    (lifted_vertices_distinct f hV hW ne)
  apply lower.trans
  change _ ≤ weightedMass (I.filter _) w _
  rw [weightedMass_filter]
  apply weightedMass_mono hw
  intro i _ conn
  have mapped : Connects V W ((q i).map f) := by
    rcases conn with h|h
    · exact Or.inl ⟨map_at f h.1,map_at f h.2⟩
    · exact Or.inr ⟨map_at f h.1,map_at f h.2⟩
  have hd : ((q i).map f).Distinct := by
    rcases mapped with h|h
    · exact witness_distinct hV hW h
    · exact witness_distinct hW hV h
  exact ⟨hd,mapped⟩

/-- The local error budget is inherited by the corresponding surviving vertex. -/
theorem weightedPollution_quotient {U : Finset α} {S : Finset (Finset α)}
    (f : α → β) {I : Finset ι} {w : ι → ℝ} {q : ι → Quartet α}
    (hw : ∀ i ∈ I, 0 ≤ w i) (valid : WeightedValid U I q)
    {V : Finset (Finset β)} (hV : Tripod (U.image f) (quotientSides U f S) V) :
    weightedMass (weightedLive I f q) w (fun i => BadAt V ((q i).map f)) ≤
      weightedMass I w (fun i => BadAt (V.image (pull U f)) (q i)) := by
  change weightedMass (I.filter _) w _ ≤ _
  rw [weightedMass_filter]
  apply weightedMass_mono hw
  intro i hi h
  exact badAt_pullback f hV (valid i hi).2 h.2

/-- Both sides of the geometric margin survive every pendant-subtree quotient. -/
theorem weightedMargin_quotient {U : Finset α} {S : Finset (Finset α)}
    (f : α → β) {I : Finset ι} {w : ι → ℝ} {q : ι → Quartet α}
    {coverage pollution : ℝ} (h : WeightedMargin U S I w q coverage pollution) :
    WeightedMargin (U.image f) (quotientSides U f S) (weightedLive I f q) w
      (fun i => (q i).map f) coverage pollution := by
  refine ⟨?_,?_,weightedCover_quotient f h.nonnegative h.paths,?_⟩
  · intro i hi
    exact h.nonnegative i (mem_filter.mp hi).1
  · intro i hi
    obtain ⟨old,distinct⟩ := mem_filter.mp hi
    have hu := (h.valid i old).2
    exact ⟨distinct,mem_image_of_mem f hu.1,mem_image_of_mem f hu.2.1,
      mem_image_of_mem f hu.2.2.1,mem_image_of_mem f hu.2.2.2⟩
  · intro V hV
    exact (weightedPollution_quotient f h.nonnegative h.valid hV).trans
      (h.noise _ (lift_tripod f hV))

end EQSCherry
