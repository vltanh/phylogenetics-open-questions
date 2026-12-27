module

public import OutgroupRestriction.PinDefs
set_option autoImplicit false

@[expose] public section

namespace OutgroupRestrictionProof
open OutgroupRestriction Finset

/-- `lem:sides`. Encode a permutation by binary choices for all but
the last image in the reverse topological list. -/
theorem parent_bound (m : ℕ) (P : Finset (ChoiceMap m)) (bit : ChoiceMap m → Fin m → Bool)
    (parents : BinaryParents m P bit) :
    P.card ≤ 2 ^ (m - 1) := by
  let code (f : ChoiceMap m) := (range (m - 1)).filter fun i =>
    if h : i < m then bit f ⟨i,h⟩ else false
  have inj : Set.InjOn code P := by
    intro f hf g hg eq
    have prior (i : Fin m) (lt : i.val < m - 1) : f i = g i := by
      induction i using WellFounded.induction (measure Fin.val).wf with
      | h i ih =>
        apply parents f hf g hg i lt (fun j ji => ih j ji (by omega))
        have iff := congrArg (fun t : Finset ℕ => i.val ∈ t) eq
        simpa [code,mem_range,lt,i.isLt] using iff
    apply Equiv.ext
    intro i
    by_cases lt : i.val < m - 1
    · exact prior i lt
    obtain ⟨j,hj⟩ := g.surjective (f i)
    by_cases jl : j.val < m - 1
    · have h := f.injective ((prior j jl).trans hj)
      exact (jl.not_ge (by omega)).elim
    have h : j = i := Fin.ext (by omega)
    exact (h ▸ hj : g i = f i).symm
  calc
    _ ≤ ((range (m - 1)).powerset).card := card_le_card_of_injOn code
      (fun f _ => mem_powerset.mpr (filter_subset _ _)) inj
    _ = _ := by rw [card_powerset,card_range]

private lemma halve {M L : Type*} (P : Finset (M ≃ M)) (ok : (M ≃ M) → L → Prop)
    (move : Transports P ok) (x : L) (g h : M ≃ M) (hg : g ∈ P) (hh : h ∈ P)
    (yes : ok g x) (no : ¬ ok h x) [DecidablePred fun f => ok f x] :
    2 * (P.filter fun f => ok f x).card ≤ P.card := by
  let shift := fun f : M ≃ M => (f.trans g.symm).trans h
  have inj : Set.InjOn shift ↑(P.filter fun f => ok f x) := by
    intro f _ f' _ he
    apply Equiv.ext
    intro z
    apply g.symm.injective
    apply h.injective
    exact congrArg (fun t : M ≃ M => t z) he
  have le : (P.filter fun f => ok f x).card ≤ (P.filter fun f => ¬ ok f x).card := by
    apply card_le_card_of_injOn shift _ inj
    intro f hf
    obtain ⟨mem,sat⟩ := mem_filter.mp hf
    obtain ⟨t,a⟩ := move f mem g hg h hh
    exact mem_filter.mpr ⟨t,fun hf' => no ((a x sat yes).mp hf')⟩
  have add := card_filter_add_card_filter_not (s:=P) (fun f => ok f x)
  omega

/-- `lem:pin`. A common choice for all orbit conditions follows from
bounded subfamilies under the transport law. -/
theorem pin_orbits {M L : Type*} [DecidableEq L] (P : Finset (M ≃ M))
    (S : Finset L) (ok : (M ≃ M) → L → Prop) (b : ℕ)
    (move : Transports P ok) (size : P.card ≤ 2 ^ b)
    (sample : ∀ T ⊆ S, T.card ≤ b + 1 → ∃ f ∈ P, ∀ x ∈ T, ok f x) :
    ∃ f ∈ P, ∀ x ∈ S, ok f x := by
  classical
  induction b generalizing P with
  | zero =>
    obtain ⟨g,hg,_⟩ := sample ∅ (empty_subset _) (by simp)
    refine ⟨g,hg,?_⟩
    intro x hx
    obtain ⟨f,hf,y⟩ := sample {x} (singleton_subset_iff.mpr hx) (by simp)
    rw [pow_zero] at size
    rw [card_le_one.mp size g hg f hf]
    exact y x (mem_singleton_self x)
  | succ b ih =>
    obtain ⟨h,hh,_⟩ := sample ∅ (empty_subset _) (by simp)
    by_cases done : ∀ x ∈ S, ok h x
    · exact ⟨h,hh,done⟩
    push Not at done
    obtain ⟨x,hx,no⟩ := done
    obtain ⟨g,hg,yes⟩ := sample {x} (singleton_subset_iff.mpr hx) (by simp)
    let Q := P.filter fun f => ok f x
    have small : Q.card ≤ 2 ^ b := by
      have bound := halve P ok move x g h hg hh (yes x (mem_singleton_self _)) no
      rw [pow_succ] at size
      unfold Q
      omega
    have stable : Transports Q ok := by
      intro a ha d hd e he
      obtain ⟨ap,ax⟩ := mem_filter.mp ha
      obtain ⟨dp,dx⟩ := mem_filter.mp hd
      obtain ⟨ep,ex⟩ := mem_filter.mp he
      obtain ⟨m,w⟩ := move a ap d dp e ep
      exact ⟨mem_filter.mpr ⟨m,(w x ax dx).mpr ex⟩,w⟩
    have next (T : Finset L) (ts : T ⊆ S) (ct : T.card ≤ b + 1) :
        ∃ f ∈ Q, ∀ z ∈ T, ok f z := by
      have := card_insert_le x T
      obtain ⟨f,hf,good⟩ := sample (insert x T) (insert_subset hx ts) (by omega)
      exact ⟨f,mem_filter.mpr ⟨hf,good x (mem_insert_self _ _)⟩,
        fun z hz => good z (mem_insert_of_mem hz)⟩
    obtain ⟨f,fq,all⟩ := ih Q stable small next
    exact ⟨f,(mem_filter.mp fq).1,all⟩

/-- `lem:sides`. Independent choices of mirrored arms cohere once the
reticulation permutation matches all side orbits. -/
theorem align_sides {L J : Type*} [DecidableEq L] (S : Finset L) (m : ℕ)
    (A : Placement L J m) (sameSource sameTarget : L → L → Prop)
    (law : PlacementLaws S A sameSource sameTarget)
    (pairs : ∀ x ∈ S, ∀ y ∈ S, ∀ j, A.region x = some j → A.region y = some j →
      (sameSource x y ↔ sameTarget x y)) :
    Fitted S A := by
  classical
  obtain ⟨coding,moves,queries,rigid,copies⟩ := law
  have small := parent_bound m A.maps A.bit coding
  obtain ⟨f,hf,fit⟩ := pin_orbits A.maps S A.ok (m - 1) moves small queries
  let flip (j : J) := decide (∃ x ∈ S, A.region x = some j ∧ A.wrong f x = true)
  refine ⟨f, hf, flip, ?_⟩
  intro x hx
  refine ⟨fit x hx,?_⟩
  cases he : A.region x with
  | none => exact rigid _ hf x hx (fit x hx) he
  | some j =>
    change A.wrong f x = flip j
    by_cases a : A.wrong f x = true
    · have t : ∃ z ∈ S, A.region z = some j ∧ A.wrong f z = true := ⟨x,hx,he,a⟩
      simp [flip,t,a]
    have t : ¬ ∃ z ∈ S, A.region z = some j ∧ A.wrong f z = true := by
      rintro ⟨z,hz,reg,wrong⟩
      have h := (copies f hf x hx z hz (fit x hx) (fit z hz) j he reg).mpr
        (pairs x hx z hz j he reg)
      exact a (h.trans wrong)
    simp [flip,t,a]

end OutgroupRestrictionProof
