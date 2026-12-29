module

public import AnchoredHybrids.ConflictDefs
public import AnchoredHybrids.Realization

set_option autoImplicit false

@[expose] public section

namespace AnchoredHybridsDraft.Proof
open Finset Relation
open scoped Classical

namespace Conflict

variable {I X : Type*} [DecidableEq I] {A : Prescription I X}
    {m : X → Finset I} {x y : X} {i j : I} {b : Bool} {k : ℕ}

lemma zone_row (hi : i ∈ m x) :
    Zone m b x = {j | b = false ∨ ReflTransGen (Overlap m) i j} := by
  ext j
  refine or_congr Iff.rfl ⟨?_,fun h => ⟨_,hi,h⟩⟩
  rintro ⟨r,hr,t⟩
  exact .head ⟨x,hi,hr⟩ t

lemma zone_join (hi : i ∈ m x) (hj : j ∈ m y)
    (p : b = false ∨ ReflTransGen (Overlap m) i j) : Zone m b x = Zone m b y := by
  rw [zone_row hi, zone_row hj]
  rcases p with rfl|p
  · simp
  ext t
  exact or_congr Iff.rfl ⟨fun h => (overlap_rev p).trans h, fun h => p.trans h⟩

noncomputable def code (s : Finset (Finset I)) (a : Finset I) :=
  if h : a ∈ s then (Fintype.equivFin (↥s) ⟨a,h⟩).val else 0

lemma code_bound {s : Finset (Finset I)} {a : Finset I} (h : a ∈ s) : code s a < s.card := by
  rw [code,dite_eq_left h]
  exact (Fintype.equivFin (↥s) ⟨a,h⟩).isLt.trans_eq (Fintype.card_coe s)

lemma code_inj {s t : Finset (Finset I)} {a d : Finset I}
    (e : s = t) (h : a ∈ s) (l : d ∈ t) (he : code s a = code t d) : a = d := by
  subst t
  rw [code,code,dite_eq_left h,dite_eq_left l] at he
  exact congrArg Subtype.val ((Fintype.equivFin (↥s)).injective (Fin.ext he))

variable [Fintype I]

omit [DecidableEq I] in
lemma need : i ∈ RequiredRows A x ↔ A.yes i x := by simp [RequiredRows]

omit [DecidableEq I] in
lemma seed (hx : ForcedMix A x) : (RequiredRows A x).Nonempty :=
  card_pos.mp (Nat.lt_of_lt_of_le (by decide : 0 < 2) hx)

lemma grows (hc : Completes A m) (hx : ForcedMix A x) (hy : ForcedMix A y)
    (e : Zone (RequiredRows A) b x = Zone (RequiredRows A) b y) :
    Zone m b x = Zone m b y := by
  have sub : ∀ u, RequiredRows A u ⊆ m u := fun u i h => (hc i u).1 (need.mp h)
  obtain ⟨i,hi⟩ := seed hx
  obtain ⟨j,hj⟩ := seed hy
  have h : j ∈ Zone (RequiredRows A) b x := e.symm ▸ Or.inr ⟨j,hj,.refl⟩
  rw [zone_row hi] at h
  apply zone_join (sub _ hi) (sub _ hj)
  refine Or.imp_right (fun t => ReflTransGen.mono ?_ _ _ t) h
  rintro u v ⟨w,hu,hv⟩
  exact ⟨w,sub _ hu,sub _ hv⟩

noncomputable def classUnion (A : Prescription I X) (b : Bool) (f : X → ℕ)
    (U : Set I) (c : ℕ) : Finset I :=
  univ.filter fun i => ∃ y, ForcedMix A y ∧ Zone (RequiredRows A) b y = U ∧
    f y = c ∧ A.yes i y

lemma in_union {U : Set I} {c : ℕ} {f : X → ℕ} :
    i ∈ classUnion A b f U c ↔
    ∃ y, ForcedMix A y ∧ Zone (RequiredRows A) b y = U ∧ f y = c ∧ A.yes i y := by
  simp [classUnion]

noncomputable def build (A : Prescription I X) (b : Bool) (f : X → ℕ) (x : X) :=
  if ForcedMix A x then classUnion A b f (Zone (RequiredRows A) b x) (f x)
  else RequiredRows A x

variable {f : X → ℕ}

def component (A : Prescription I X) (b : Bool) (i : I) : Set I :=
  {j | b = false ∨ ReflTransGen (Overlap (RequiredRows A)) i j}

lemma same_component (hi : i ∈ build A b f x) :
    Zone (RequiredRows A) b x = component A b i := by
  rw [build] at hi
  split at hi
  · obtain ⟨y,_,e,_,h⟩ := (mem_filter.mp hi).2
    exact e.symm.trans (zone_row (need.mpr h))
  exact zone_row hi

lemma along (p : ReflTransGen (Overlap (build A b f)) i j) :
    component A b i = component A b j := by
  induction p with
  | refl => rfl
  | tail _ e ih =>
    obtain ⟨x,l,r⟩ := e
    exact ih.trans ((same_component l).symm.trans (same_component r))

variable [PartialOrder I] [DecidableLE I] [Fintype X]

noncomputable def palette (m : X → Finset I) (U : Set I) :=
  (MixedSignatures m).filter fun s => ∀ i ∈ s, i ∈ U

lemma mixed_site (ha : AllIncomparable I) : m x ∈ MixedSignatures m ↔ 2 ≤ (m x).card := by
  have eq (i : I) : Principal i = {i} := by
    ext t
    rw [in_principal,mem_singleton]
    exact ⟨fun h => (ha _ _ h).symm,fun e => e ▸ le_rfl⟩
  constructor
  · intro h
    obtain ⟨_,ne,h⟩ := mem_filter.mp h
    by_contra! lt
    obtain ⟨i,hi⟩ := card_eq_one.mp (show (m x).card = 1 from by
      have := card_pos.mpr ne
      omega)
    exact h i (hi.trans (eq i).symm)
  intro h
  refine mem_filter.mpr ⟨mem_image.mpr ⟨x,mem_univ _,rfl⟩,card_pos.mp (by omega),?_⟩
  intro i e
  rw [e,eq,card_singleton] at h
  omega

lemma from_completion (ha : AllIncomparable I) (hc : Completes A m)
    (bound : (if b then BlockBudget m else (MixedSignatures m).card) ≤ k) :
    ConflictBound A b k := by
  have member (x) (hx : ForcedMix A x) : m x ∈ palette m (Zone m b x) := by
    have sub : RequiredRows A x ⊆ m x := fun i h => (hc i x).1 (need.mp h)
    exact mem_filter.mpr ⟨(mixed_site ha).mpr (le_trans hx (card_le_card sub)),
      fun i hi => Or.inr ⟨i,hi,.refl⟩⟩
  refine ⟨fun i x h n => (hc i x).2 n ((hc i x).1 h),
    fun x => code (palette m (Zone m b x)) (m x),?_,?_⟩
  · intro x hx
    refine (code_bound (member x hx)).trans_le (le_trans ?_ bound)
    cases b
    · exact card_le_card (filter_subset _ _)
    obtain ⟨i,hi⟩ := seed hx
    rw [zone_row ((hc i x).1 (need.mp hi))]
    simp only [palette,Set.mem_ofPred_eq,Bool.true_eq_false,false_or,ite_true]
    exact Finset.le_sup_of_le (mem_univ i) le_rfl
  rintro x y hx hy e ⟨i,hi,hn⟩ he
  have eq := code_inj (congrArg (palette m) (grows hc hx hy e)) (member x hx) (member y hy) he
  exact (hc i y).2 hn (eq ▸ (hc i x).1 hi)

lemma cost_bound (ha : AllIncomparable I)
    (hc : ∀ x, ForcedMix A x → f x < k) :
    (if b then BlockBudget (build A b f) else (MixedSignatures (build A b f)).card) ≤ k := by
  have decomp (s) (hs : s ∈ MixedSignatures (build A b f)) :
      ∃ x, ForcedMix A x ∧ build A b f x = s := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp (mem_filter.mp hs).1
    refine ⟨x,?_,rfl⟩
    by_contra hn
    have h := (mixed_site ha).mp hs
    rw [build,ite_eq_right hn] at h
    exact hn h
  have budget (U : Set I) (S : Finset (Finset I))
      (h : ∀ s ∈ S, ∃ x, ForcedMix A x ∧ build A b f x = s ∧ Zone (RequiredRows A) b x = U) :
      S.card ≤ k := by
    apply le_trans _ (card_range k).le
    apply card_le_card_of_surjOn (classUnion A b f U)
    intro s hs
    obtain ⟨x,hx,rfl,e⟩ := h s hs
    exact ⟨f x,mem_range.mpr (hc x hx),by rw [build,ite_eq_left hx,e]⟩
  cases b
  · refine budget Set.univ _ ?_
    intro s hs
    obtain ⟨x,hx,e⟩ := decomp _ hs
    exact ⟨x,hx,e,by ext; simp [Zone]⟩
  apply Finset.sup_le
  intro i _
  apply budget (component A true i)
  intro s hs
  obtain ⟨hm,hp⟩ := mem_filter.mp hs
  obtain ⟨x,hx,rfl⟩ := decomp s hm
  obtain ⟨j,hj⟩ := (mem_filter.mp hm).2.1
  exact ⟨x,hx,rfl,(same_component hj).trans (along (hp j hj)).symm⟩

lemma to_completion (ha : AllIncomparable I) (hb : ConflictBound A b k) :
    ∃ m, Completes A m ∧
      (if b then BlockBudget m else (MixedSignatures m).card) ≤ k := by
  obtain ⟨ok,f,hf,hc⟩ := hb
  refine ⟨build A b f,?_,cost_bound ha hf⟩
  intro i x
  by_cases hx : ForcedMix A x
  · rw [build,ite_eq_left hx]
    constructor
    · intro hi
      exact in_union.mpr ⟨x,hx,rfl,rfl,hi⟩
    intro no hu
    obtain ⟨y,hy,e,k,yes⟩ := in_union.mp hu
    exact hc y x hy hx e ⟨i,yes,no⟩ k
  rw [build,ite_eq_right hx]
  exact ⟨fun hi => need.mpr hi,fun no h => ok i x (need.mp h) no⟩

end Conflict

variable {I X : Type*} [Fintype I] [Fintype X] [DecidableEq I]
  [PartialOrder I] [DecidableLE I]

/-- `thm:conflict` -/
theorem conflict_criterion (A : Prescription I X) (ha : AllIncomparable I)
    (hne : Nonempty (LeafLabel I X)) (network perBlock : Bool) (k : ℕ) :
    Budget (Demands A) (fun _ _ => False) network perBlock k ↔
      ConflictBound A perBlock k := by
  constructor
  · rintro ⟨n,g,leaf,_,h,hk⟩
    obtain ⟨m,hc,total,level⟩ := completion_lower A ha g leaf h.1
    exact Conflict.from_completion ha hc ((show
      (if perBlock then BlockBudget m else (MixedSignatures m).card) ≤
        (if perBlock then Level g else HybridCount g) by split <;> assumption).trans hk)
  intro h
  obtain ⟨m,hc,hk⟩ := Conflict.to_completion ha h
  obtain ⟨n,g,leaf,hr,hg,ht,hl⟩ := completion_upper A ha m hc hne
  exact ⟨n,g,leaf,fun _ => hr,⟨hg,fun _ _ h => h.elim⟩,by rwa [ht,hl]⟩

end AnchoredHybridsDraft.Proof
