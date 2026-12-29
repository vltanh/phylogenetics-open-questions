module

public import TripletPareto.Counts
public import TripletPareto.ScoreData

set_option autoImplicit false

@[expose] public section

namespace TripletPareto
noncomputable section
open scoped Classical

variable {X Y : Type} {r : Nat}

theorem injective_map {xs : List X} (n : xs.Nodup) (f : X → Y)
    (h : ∀ x y, f x = f y → x = y) : (xs.map f).Nodup :=
  List.Pairwise.map f (fun a b d e => d (h a b e)) n

theorem tagged_flat {xs : List X} (n : xs.Nodup) (f : X → List Y)
    (m : ∀ x, (f x).Nodup)
    (h : ∀ x y z, z ∈ f x → z ∈ f y → x = y) : (xs.flatMap f).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.flatMap_cons,List.nodup_append]
    obtain ⟨na,ns⟩ := List.nodup_cons.mp n
    refine ⟨m _,ih ns,?_⟩
    rintro u hu v hv rfl
    obtain ⟨y,t,k⟩ := List.mem_flatMap.mp hv
    exact na ((h a y _ hu k).symm ▸ t)

theorem labels_nodup (r : Nat) : (labels r).Nodup := by
  unfold labels
  rw [List.nodup_append]
  refine ⟨injective_map (List.nodup_finRange _) _ (by simp),
    injective_map (List.nodup_finRange _) _ (by simp),?_⟩
  simp

theorem requests_nodup (r : Nat) : (allRequests r).Nodup := by
  apply List.Pairwise.filter
  apply tagged_flat (labels_nodup r)
  · intro a
    apply tagged_flat (labels_nodup r)
    · exact fun b => injective_map (labels_nodup _) _ (by simp)
    rintro b c q u v
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp u
    simp at v
    exact v.2.symm
  intro x y z u v
  obtain ⟨_,_,m⟩ := List.mem_flatMap.mp u
  obtain ⟨_,_,n⟩ := List.mem_flatMap.mp v
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
  obtain ⟨_,_,e⟩ := List.mem_map.mp n
  exact congrArg Prod.fst e.symm

theorem requests_iff (q : Request r) : q ∈ allRequests r ↔ Canonical q := by
  rw [allRequests,List.mem_filter,decide_eq_true_eq]
  exact and_iff_right_of_imp fun _ =>
    List.mem_flatMap.mpr ⟨_,labels_complete q.1,List.mem_flatMap.mpr
      ⟨_,labels_complete q.2.1,List.mem_map.mpr ⟨_,labels_complete q.2.2,rfl⟩⟩⟩

theorem collapse_assign (i : Fin r) (q : Triple) : collapse (assign i q) = q := by
  simp [collapse,assign,forget_section]

theorem block_nodup (i : Fin r) (p : Triple → Bool) : (copyBlock i p).Nodup := by
  have n : validTriples.Nodup := by decide +kernel
  apply injective_map (List.Pairwise.filter p n)
  intro x y h
  exact (collapse_assign i x).symm.trans ((congrArg collapse h).trans (collapse_assign i y))

theorem block_iff (i : Fin r) (p : Triple → Bool) (q : Request r) :
    q ∈ copyBlock i p ↔
      collapse q ∈ validTriples ∧ p (collapse q) = true ∧ assign i (collapse q) = q := by
  constructor
  · intro h
    obtain ⟨x,t,rfl⟩ := List.mem_map.mp h
    rw [collapse_assign]
    exact ⟨(List.mem_filter.mp t).1,(List.mem_filter.mp t).2,rfl⟩
  rintro ⟨a,b,c⟩
  exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨a,b⟩,c⟩

theorem distinguish (i j : Fin r) (q : Triple)
    (e : assign i q = assign j q) (a : anchored q = true) : i = j := by
  simp only [anchored,Bool.or_eq_true,beq_iff_eq] at a
  simp only [assign,Prod.mk.injEq] at e
  have c : ∀ x, x = 5 → sectionAt i x = sectionAt j x → i = j := by
    rintro _ rfl b
    exact Sum.inr.inj (show (Sum.inr i : Label r) = .inr j from b)
  rcases a with (h|h)|h
  · exact c _ h e.1
  · exact c _ h e.2.1
  exact c _ h e.2.2

theorem many_nodup (r : Nat) :
    ((List.finRange r).flatMap (fun i => copyBlock i anchored)).Nodup := by
  apply tagged_flat (List.nodup_finRange r) _ (fun i => block_nodup i _)
  intro i j q u v
  obtain ⟨_,e,p⟩ := (block_iff _ _ _).mp u
  exact distinguish _ _ _ (p.trans ((block_iff _ _ _).mp v).2.2.symm) e

theorem extra_nodup (r : Nat) : (extra r).Nodup := by
  unfold extra
  apply tagged_flat (List.nodup_finRange r)
  · intro i
    apply tagged_flat (List.Pairwise.filter _ (List.nodup_finRange r))
    · intro j
      rw [List.nodup_append]
      refine ⟨injective_map (List.nodup_finRange _) _ (by simp),
        injective_map (List.Pairwise.filter _ (List.nodup_finRange _)) _ (by simp),?_⟩
      simp
    intro j k z u v
    simp only [List.mem_append,List.mem_map] at u v
    rcases u with ⟨_,_,rfl⟩|⟨_,_,rfl⟩ <;>
      rcases v with ⟨_,_,e⟩|⟨_,_,e⟩ <;> simp at e <;> exact e.1.symm
  intro i j z u v
  simp only [List.mem_flatMap,List.mem_append,List.mem_map] at u v
  obtain ⟨_,_,⟨_,_,rfl⟩|⟨_,_,rfl⟩⟩ := u <;>
    obtain ⟨_,_,⟨_,_,e⟩|⟨_,_,e⟩⟩ := v <;> simp at e <;> exact e.1.symm

theorem repeated_copies (q : Request r) (e : q ∈ extra r) : collapse q ∉ validTriples := by
  intro h
  have d := (distinct_rows _ h).1
  simp only [extra,List.mem_flatMap,List.mem_append,List.mem_map] at e
  obtain ⟨_,_,_,_,⟨_,_,rfl⟩|⟨_,_,rfl⟩⟩ := e <;> exact d rfl

/-- `lem:list` No scored request is listed twice. -/
theorem listed_nodup (i : Fin r) : (listed i).Nodup := by
  rw [listed,List.nodup_append,List.nodup_append]
  refine ⟨⟨block_nodup _ _,many_nodup r,?_⟩,extra_nodup r,?_⟩
  · rintro x u y v rfl
    obtain ⟨j,_,w⟩ := List.mem_flatMap.mp v
    have e := ((block_iff _ _ _).mp u).2.1
    simp [((block_iff _ _ _).mp w).2.1] at e
  rintro x u y v rfl
  apply repeated_copies _ v
  rcases List.mem_append.mp u with m|m
  · exact ((block_iff _ _ _).mp m).1
  obtain ⟨j,_,w⟩ := List.mem_flatMap.mp m
  exact ((block_iff _ _ _).mp w).1

end
end TripletPareto
