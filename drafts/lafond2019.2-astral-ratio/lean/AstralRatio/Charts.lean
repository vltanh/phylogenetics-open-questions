module

public import AstralRatio.SmallCharts

@[expose] public section

namespace AstralHierarchy

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Relabelling acts on the literal vertices of a binary tree. -/
def mapTree (f : α → β) : Tree α → Tree β
  | .leaf a => .leaf (f a)
  | .fork l r => .fork (mapTree f l) (mapTree f r)

def mapOpt (f : α → β) : Option (Tree α) → Option (Tree β)
  | none => none
  | some t => some (mapTree f t)

theorem leaves_mapTree (f : α → β) (t : Tree α) :
    leaves (mapTree f t) = (leaves t).image f := by
  induction t with
  | leaf a => simp [mapTree, leaves]
  | fork l r ihl ihr => simp [mapTree, leaves, ihl, ihr, Finset.image_union]

theorem clusters_mapTree (f : α → β) (t : Tree α) :
    clusters (mapTree f t) = (clusters t).image (fun A => A.image f) := by
  induction t with
  | leaf a => simp [mapTree, clusters]
  | fork l r ihl ihr =>
    simp [mapTree, clusters, leaves_mapTree, ihl, ihr, Finset.image_union]

theorem optClusters_mapOpt (f : α → β) (t : Option (Tree α)) :
    optClusters (mapOpt f t) = (optClusters t).image (fun A => A.image f) := by
  cases t <;> simp [mapOpt, optClusters, clusters_mapTree]

theorem mem_image_injective (f : α → β) (hf : Function.Injective f)
    (A : Finset α) (a : α) : f a ∈ A.image f ↔ a ∈ A := by
  constructor
  · intro h
    obtain ⟨b, hb, he⟩ := Finset.mem_image.mp h
    exact (hf he) ▸ hb
  · exact Finset.mem_image_of_mem f

theorem separates_image (f : α → β) (hf : Function.Injective f)
    (A : Finset α) (a b c d : α) :
    Separates (A.image f) (f a) (f b) (f c) (f d) ↔ Separates A a b c d := by
  simp only [Separates, mem_image_injective f hf]

theorem optDisplays_mapOpt (f : α → β) (hf : Function.Injective f)
    (t : Option (Tree α)) (a b c d : α) :
    OptDisplays (mapOpt f t) (f a) (f b) (f c) (f d) ↔ OptDisplays t a b c d := by
  unfold OptDisplays
  rw [optClusters_mapOpt]
  constructor
  · rintro ⟨B, hB, hs⟩
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hB
    exact ⟨A, hA, by simpa only [separates_image f hf] using hs⟩
  · rintro ⟨A, hA, hs⟩
    exact ⟨A.image f, Finset.mem_image_of_mem _ hA,
      by simpa only [separates_image f hf] using hs⟩

theorem mapOpt_join (f : α → β) (l r : Option (Tree α)) :
    mapOpt f (join l r) = join (mapOpt f l) (mapOpt f r) := by
  cases l <;> cases r <;> rfl

theorem mapOpt_prependOpt (f : α → β) (xs : List α) (t : Option (Tree α)) :
    mapOpt f (prependOpt xs t) = prependOpt (xs.map f) (mapOpt f t) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [prependOpt, mapOpt_join, ih, List.map_cons, prependOpt]
    rfl

/-- Ordinary pruning, extended to an already empty component. -/
def prune : Option (Tree α) → Finset α → Option (Tree α)
  | none, _ => none
  | some t, S => restrict t S

theorem join_none_right (t : Option (Tree α)) : join t none = t := by
  cases t <;> rfl

theorem prune_join (l r : Option (Tree α)) (S : Finset α) :
    prune (join l r) S = join (prune l S) (prune r S) := by
  cases l <;> cases r <;> first | rfl | exact (join_none_right _).symm

theorem prune_prependOpt (xs : List α) (t : Option (Tree α)) (S : Finset α) :
    prune (prependOpt xs t) S =
      prependOpt (xs.filter (fun a => a ∈ S)) (prune t S) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [prependOpt, prune_join, ih]
    change join (if a ∈ S then some (.leaf a) else none) _ = _
    by_cases ha : a ∈ S <;> simp [ha, prependOpt] <;> rfl

theorem optDisplays_prune (t : Option (Tree α)) (S : Finset α)
    (a b c d : α) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) :
    OptDisplays (prune t S) a b c d ↔ OptDisplays t a b c d := by
  cases t with
  | none => simp [prune, OptDisplays, optClusters]
  | some t => exact displays_restrict t S a b c d ha hb hc hd

end AstralHierarchy

namespace AstralRatio

open AstralHierarchy

variable {α : Type*} [DecidableEq α]

/-- A comb on a complete ordered list; the empty list gives no component. -/
def optComb (xs : List α) : Option (AstralHierarchy.Tree α) := prependOpt xs none

theorem optComb_cons (a : α) (xs : List α) :
    optComb (a :: xs) = join (some (.leaf a)) (optComb xs) := rfl

theorem optLeaves_prependOpt (xs : List α) (t : Option (AstralHierarchy.Tree α)) :
    optLeaves (prependOpt xs t) = xs.toFinset ∪ optLeaves t := by
  induction xs with
  | nil => simp [prependOpt]
  | cons a xs ih =>
    rw [prependOpt, optLeaves_join, ih]
    change ({a} : Finset α) ∪ (xs.toFinset ∪ optLeaves t) = _
    simp [Finset.singleton_union]

theorem optComb_leaves (xs : List α) : optLeaves (optComb xs) = xs.toFinset := by
  rw [optComb, optLeaves_prependOpt]
  simp [optLeaves]

theorem optComb_some (xs : List α) (hne : xs ≠ []) :
    ∃ t : AstralHierarchy.Tree α, optComb xs = some t := by
  cases xs with
  | nil => exact False.elim (hne rfl)
  | cons a xs =>
    cases he : optComb xs with
    | none => exact ⟨.leaf a, by rw [optComb_cons, he]; rfl⟩
    | some t => exact ⟨.fork (.leaf a) t, by rw [optComb_cons, he]; rfl⟩

theorem optComb_valid (xs : List α) (hn : xs.Nodup) (t : AstralHierarchy.Tree α)
    (ht : optComb xs = some t) : Valid t := by
  induction xs generalizing t with
  | nil => simp [optComb, prependOpt] at ht
  | cons a xs ih =>
    have hnd : a ∉ xs ∧ xs.Nodup := List.nodup_cons.mp hn
    cases he : optComb xs with
    | none =>
      have ht' : AstralHierarchy.Tree.leaf a = t := by
        apply Option.some.inj
        simpa only [optComb_cons, he, join] using ht
      subst t
      trivial
    | some u =>
      have ht' : AstralHierarchy.Tree.fork (.leaf a) u = t := by
        apply Option.some.inj
        simpa only [optComb_cons, he, join] using ht
      subst t
      have hu : leaves u = xs.toFinset := by
        simpa only [he, optLeaves] using optComb_leaves xs
      refine ⟨True.intro, ih hnd.2 u he, ?_⟩
      simpa [leaves, hu] using hnd.1

theorem prependOpt_append (xs ys : List α) (t : Option (AstralHierarchy.Tree α)) :
    prependOpt (xs ++ ys) t = prependOpt xs (prependOpt ys t) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [prependOpt, ih]

theorem optComb_append_singleton (xs : List α) (last : α) :
    optComb (xs ++ [last]) = some (comb xs last) := by
  simp [optComb, prependOpt_append, prependOpt, join, comb, prependOpt_some]

theorem mapOpt_optComb {β : Type*} [DecidableEq β] (f : α → β) (xs : List α) :
    mapOpt f (optComb xs) = optComb (xs.map f) := by
  rw [optComb, mapOpt_prependOpt]
  rfl

theorem prune_optComb (xs : List α) (S : Finset α) :
    prune (optComb xs) S = optComb (xs.filter (fun a => a ∈ S)) := by
  rw [optComb, prune_prependOpt]
  rfl

/-- Literal optional trees before pruning. D is the ordered tail after removing
    the designated outgroup; A contains all movable leaves before stationary leaves. -/
def optCentral (A C D : List α) : Option (AstralHierarchy.Tree α) :=
  prependOpt D (join (optComb A) (optComb C))

def optRelocated (A C D : List α) (y : α) : Option (AstralHierarchy.Tree α) :=
  prependOpt D (join (optComb (A.filter (fun z => z ≠ y)))
    (join (some (.leaf y)) (optComb C)))

theorem optRelocated_eq_central (A C D : List α) (y : α) :
    optRelocated A C D y = optCentral (A.filter (fun z => z ≠ y)) (y :: C) D := rfl

theorem optCentral_some (A C D : List α) (hA : A ≠ []) (hC : C ≠ []) :
    ∃ t : AstralHierarchy.Tree α, optCentral A C D = some t := by
  obtain ⟨a, ha⟩ := optComb_some A hA
  obtain ⟨c, hc⟩ := optComb_some C hC
  exact ⟨prepend D (.fork a c), by simp [optCentral, ha, hc, join, prependOpt_some]⟩

/-- The optional constructors give ordinary valid binary trees whenever their
    nonempty ordered blocks have distinct, disjoint labels. -/
theorem optCentral_valid (A C D : List α) (hA : A ≠ []) (hC : C ≠ [])
    (hnA : A.Nodup) (hnC : C.Nodup) (hnD : D.Nodup)
    (hdAC : Disjoint A.toFinset C.toFinset)
    (hdD : Disjoint D.toFinset (A.toFinset ∪ C.toFinset))
    (t : AstralHierarchy.Tree α) (ht : optCentral A C D = some t) : Valid t := by
  obtain ⟨a, ha⟩ := optComb_some A hA
  obtain ⟨c, hc⟩ := optComb_some C hC
  have hla : leaves a = A.toFinset := by
    simpa only [ha, optLeaves] using optComb_leaves A
  have hlc : leaves c = C.toFinset := by
    simpa only [hc, optLeaves] using optComb_leaves C
  have he : prepend D (.fork a c) = t := by
    apply Option.some.inj
    simpa [optCentral, ha, hc, join, prependOpt_some] using ht
  subst t
  refine valid_prepend D (.fork a c) ?_ hnD ?_
  · exact ⟨optComb_valid A hnA a ha, optComb_valid C hnC c hc,
      by simpa only [hla, hlc] using hdAC⟩
  · simpa only [leaves, hla, hlc] using hdD

def fourSet (f : Fin 4 → α) : Finset α := Finset.univ.image f

theorem mem_fourSet (f : Fin 4 → α) (i : Fin 4) : f i ∈ fourSet f := by
  exact Finset.mem_image_of_mem f (Finset.mem_univ i)

theorem four_neZero : NeZero 4 := Nat.instNeZeroSucc

/-- Resolution of four actual named taxa, with 3 denoting an unresolved support. -/
noncomputable def stateOn (t : Option (AstralHierarchy.Tree α)) (f : Fin 4 → α) : Fin 4 := by
  classical
  let slot := fun i : ℕ => @OfNat.ofNat (Fin 4) i (@Fin.instOfNat 4 four_neZero i)
  exact if OptDisplays t (f (slot 0)) (f (slot 1)) (f (slot 2)) (f (slot 3)) then slot 0 else
    if OptDisplays t (f (slot 0)) (f (slot 2)) (f (slot 1)) (f (slot 3)) then slot 1 else
    if OptDisplays t (f (slot 0)) (f (slot 3)) (f (slot 1)) (f (slot 2)) then slot 2 else slot 3

theorem stateOn_mapOpt (f : Fin 4 → α) (hf : Function.Injective f)
    (t : Option (AstralHierarchy.Tree (Fin 4))) : stateOn (mapOpt f t) f = rawState t := by
  classical
  simp only [stateOn, rawState, optDisplays_mapOpt f hf]

theorem stateOn_prune (t : Option (AstralHierarchy.Tree α)) (f : Fin 4 → α) :
    stateOn (prune t (fourSet f)) f = stateOn t f := by
  classical
  simp only [stateOn,
    optDisplays_prune t (fourSet f) (f 0) (f 1) (f 2) (f 3)
      (mem_fourSet f 0) (mem_fourSet f 1) (mem_fourSet f 2) (mem_fourSet f 3),
    optDisplays_prune t (fourSet f) (f 0) (f 2) (f 1) (f 3)
      (mem_fourSet f 0) (mem_fourSet f 2) (mem_fourSet f 1) (mem_fourSet f 3),
    optDisplays_prune t (fourSet f) (f 0) (f 3) (f 1) (f 2)
      (mem_fourSet f 0) (mem_fourSet f 3) (mem_fourSet f 1) (mem_fourSet f 2)]

theorem filter_ne_filter (xs : List α) (y : α) (S : Finset α) :
    (xs.filter (fun z => z ≠ y)).filter (fun z => z ∈ S) =
      (xs.filter (fun z => z ∈ S)).filter (fun z => z ≠ y) := by
  simp only [List.filter_filter, Bool.and_comm]

theorem filter_map_ne {β : Type*} [DecidableEq β] (f : β → α)
    (hf : Function.Injective f) (xs : List β) (y : β) :
    (xs.map f).filter (fun z => z ≠ f y) = (xs.filter (fun z => z ≠ y)).map f := by
  rw [List.filter_map]
  congr 1
  apply congrArg (fun predicate : β → Bool => xs.filter predicate)
  funext z
  simp [Function.comp_apply, hf.eq_iff]

theorem filter_ne_filter_absent (xs : List α) (y : α) (S : Finset α)
    (hy : y ∉ S) :
    (xs.filter (fun z => z ≠ y)).filter (fun z => z ∈ S) =
      xs.filter (fun z => z ∈ S) := by
  rw [List.filter_filter]
  apply congrArg (fun predicate : α → Bool => xs.filter predicate)
  funext z
  by_cases hz : z ∈ S
  · have hne : z ≠ y := fun he => hy (he ▸ hz)
    simp [hz, hne]
  · simp [hz]

/-- Exact structural pruning identity, using only the enumerated block lists. -/
theorem prune_central_chart (A C D : List α) (a c : Fin 5) (r : Bool)
    (f : Fin 4 → α)
    (hA : A.filter (fun z => z ∈ fourSet f) = (aLabels a).map f)
    (hC : C.filter (fun z => z ∈ fourSet f) = (cLabels a c).map f)
    (hD : D.filter (fun z => z ∈ fourSet f) = (dLabels a c r).map f) :
    prune (optCentral A C D) (fourSet f) = mapOpt f (smallCentral a c r) := by
  change prune (prependOpt D (join (optComb A) (optComb C))) (fourSet f) =
    mapOpt f (prependOpt (dLabels a c r)
      (join (optComb (aLabels a)) (optComb (cLabels a c))))
  simp only [prune_prependOpt, prune_join, prune_optComb, hA, hC, hD,
    mapOpt_prependOpt, mapOpt_join, mapOpt_optComb]

/-- The selected mover is removed from its original comb and placed at the C stem.
    Injectivity is used only to commute deletion with relabelling. -/
theorem prune_relocated_chart (A C D : List α) (a c : Fin 5) (r : Bool)
    (f : Fin 4 → α) (hf : Function.Injective f)
    (hA : A.filter (fun z => z ∈ fourSet f) = (aLabels a).map f)
    (hC : C.filter (fun z => z ∈ fourSet f) = (cLabels a c).map f)
    (hD : D.filter (fun z => z ∈ fourSet f) = (dLabels a c r).map f)
    (x : Fin 4) :
    prune (optRelocated A C D (f x)) (fourSet f) =
      mapOpt f (smallMoved a c r x) := by
  have hdel : (A.filter (fun z => z ≠ f x)).filter (fun z => z ∈ fourSet f) =
      ((aLabels a).filter (fun z => z ≠ x)).map f := by
    rw [filter_ne_filter, hA, filter_map_ne f hf]
  change prune (prependOpt D (join (optComb (A.filter (fun z => z ≠ f x)))
    (join (some (.leaf (f x))) (optComb C)))) (fourSet f) =
    mapOpt f (prependOpt (dLabels a c r)
      (join (optComb ((aLabels a).filter (fun z => z ≠ x)))
        (join (some (.leaf x)) (optComb (cLabels a c)))))
  have hprune : prune (some (.leaf (f x))) (fourSet f) = some (.leaf (f x)) := by
    simp [prune, restrict, mem_fourSet]
  have hmap : mapOpt f (some (.leaf x)) = some (.leaf (f x)) := rfl
  simp only [prune_prependOpt, prune_join, prune_optComb, hdel, hC, hD,
    hprune, mapOpt_prependOpt, mapOpt_join, mapOpt_optComb, hmap]

/-- If the mover is not selected, pruning undoes its relocation exactly. -/
theorem prune_unselected (A C D : List α) (y : α) (S : Finset α) (hy : y ∉ S) :
    prune (optRelocated A C D y) S = prune (optCentral A C D) S := by
  have hprune : prune (some (.leaf y)) S = none := by
    simp [prune, restrict, hy]
  unfold optRelocated optCentral
  simp only [prune_prependOpt, prune_join, prune_optComb, hprune,
    filter_ne_filter_absent A y S hy]
  rfl

theorem central_state_chart (A C D : List α) (a c : Fin 5) (r : Bool)
    (f : Fin 4 → α) (hf : Function.Injective f)
    (hA : A.filter (fun z => z ∈ fourSet f) = (aLabels a).map f)
    (hC : C.filter (fun z => z ∈ fourSet f) = (cLabels a c).map f)
    (hD : D.filter (fun z => z ∈ fourSet f) = (dLabels a c r).map f) :
    stateOn (optCentral A C D) f = rawState (smallCentral a c r) := by
  rw [← stateOn_prune (optCentral A C D) f,
    prune_central_chart A C D a c r f hA hC hD, stateOn_mapOpt f hf]

theorem relocated_state_chart (A C D : List α) (a c : Fin 5) (r : Bool)
    (f : Fin 4 → α) (hf : Function.Injective f)
    (hA : A.filter (fun z => z ∈ fourSet f) = (aLabels a).map f)
    (hC : C.filter (fun z => z ∈ fourSet f) = (cLabels a c).map f)
    (hD : D.filter (fun z => z ∈ fourSet f) = (dLabels a c r).map f)
    (x : Fin 4) :
    stateOn (optRelocated A C D (f x)) f = rawState (smallMoved a c r x) := by
  rw [← stateOn_prune (optRelocated A C D (f x)) f,
    prune_relocated_chart A C D a c r f hf hA hC hD x, stateOn_mapOpt f hf]

theorem unselected_state (A C D : List α) (y : α) (f : Fin 4 → α)
    (hy : y ∉ fourSet f) :
    stateOn (optRelocated A C D y) f = stateOn (optCentral A C D) f := by
  rw [← stateOn_prune (optRelocated A C D y) f,
    prune_unselected A C D y (fourSet f) hy, stateOn_prune]

end AstralRatio
