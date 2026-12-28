module

public import LinkedPattern.Table
public import LinkedPattern.Strips

set_option autoImplicit false

@[expose] public section

namespace LinkedPattern

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

variable {X A : Type*} [DecidableEq X] [DecidableEq A] [Fintype A] [Nonempty A]
  {T : Finset X} {C : List (X → A)} {p : List Bool} {N : Network X}
  {U R : Tree X} {a b l r B : Tree (X ⊕ Bool)} {α : ℚ}


omit [DecidableEq X] in
theorem flags_eq (b : Tree (X ⊕ Bool)) : flags blueMark b = tagSummary b := by
  induction b with
  | tip z => cases z <;> rfl
  | fork l r ih jh => rw [flags,tagSummary,ih,jh]

omit [Nonempty A] in
theorem rejoin_valid (h : (Network.mk U (.fork l r)).admissible T)
    (x : Preferred redProbe C (fun _ => .absent) R U)
    (y : Preferred (blueProbe R) C blueMark a l)
    (z : Preferred (blueProbe R) C blueMark b r) :
    (Network.mk R (.fork a b)).admissible T := by
  have w := (y.join z).1
  have nd := w.1.nodup_iff.mpr h.1
  have both : Both (.fork a b) := fun k => w.1.mem_iff.mpr (h.tags k)
  have off : offTagPath (.fork a b) := by
    rcases h.2.2.2.1 with hl|hr
    · exact Or.inl (fun v m => hl v (y.1.1.mem_iff.mp m))
    exact Or.inr (fun v m => hr v (z.1.1.mem_iff.mp m))
  have g : tagSummary (.fork a b) = tagSummary (.fork l r) := by
    rw [←flags_eq,←flags_eq,w.2.1]
  have e := (tag_facts h.1 h.tags).1
  rw [ite_eq_left h.2.2.2.2.1] at e
  rw [e,(tag_facts nd both).1] at g
  have len : 4 ≤ tagDistance (.fork a b) := by split at g <;> first | assumption | contradiction
  have pm : (tips R ++ backboneTips (.fork a b)).Perm (tips U ++ backboneTips (.fork l r)) :=
    x.1.1.append (w.1.filterMap _)
  exact ⟨nd,both _,both _,off,len,enough nd both off len,
    pm.nodup_iff.mpr h.2.2.2.2.2.2.1,(permFin pm).trans h.2.2.2.2.2.2.2⟩

theorem sum_paid (h : N.admissible T) (len : p.length = C.length) :
    (C.zipWith (displayCost N) p).sum =
      mass redProbe C N.recombinant + paid (blueProbe N.recombinant) C p N.backbone := by
  induction C generalizing p with
  | nil => rfl
  | cons col C ih =>
    cases p with
    | nil => simp at len
    | cons k p =>
      have u := ih (p := p) (by simpa using len)
      simp only [paid,mass,List.zipWith_cons_cons,List.map_cons,List.sum_cons] at u ⊢
      rw [valid_site h,taggedSite]
      simp only [blueProbe,root_minimum (augmented_ok col N.recombinant k _)]
      simp only [blueProbe] at u
      rw [u,show redProbe col none = fun x => {col x} by rfl]
      omega

omit [DecidableEq X] [Nonempty A] in
theorem red_agree (h : Preferred redProbe C (fun _ => .absent) R U)
    (B : Tree (X ⊕ Bool)) (p : List Bool) :
    paid (blueProbe R) C p B = paid (blueProbe U) C p B := by
  apply zip_eq
  intro col m k
  simp only [blueProbe]
  have e := (h.1.2.2 col m none).1
  rw [show redProbe col none = fun x => {col x} by rfl] at e
  rw [e]

theorem profile_candidate (h : N.admissible T) (C : List (X → A)) :
    ∃ M : Network X, M.admissible T ∧ finalist C M ∧
      ∀ (α : ℚ) (p : List Bool), p.length = C.length → networkScore α C M p ≤ networkScore α C N p := by
  rcases N with ⟨U,t⟩
  cases t with
  | tip z => exact (no_pair z h.tags).elim
  | fork l r =>
    obtain ⟨R,s,x⟩ := selected_rep redProbe C (fun _ => .absent) U
    obtain ⟨a,t,y⟩ := selected_rep (blueProbe R) C blueMark l
    obtain ⟨b,u,z⟩ := selected_rep (blueProbe R) C blueMark r
    have k := rejoin_valid h x y z
    refine ⟨⟨R,.fork a b⟩,k,⟨s,a,b,rfl,t,u⟩,fun α p len => ?_⟩
    rw [networkScore,networkScore,sum_paid k len,sum_paid h len]
    have le := paid_le (y.join z) p len
    rw [red_agree x (.fork l r) p] at le
    exact add_le_add_left (Nat.cast_le.mpr (Nat.add_le_add x.2 le)) _

theorem table_min (T : Finset X) (C : List (X → A)) (hα : 0 ≤ α) (hn : 4 ≤ T.card) :
    ∃ v, IsLeast (feasibleScores T C α) v ∧ IsLeast (selectedScores T C α) v := by
  obtain ⟨v,z⟩ := feasible_min T C hα hn
  have sub : selectedScores T C α ⊆ feasibleScores T C α := by
    rintro _ ⟨N,p,h,_,len,rfl⟩
    exact ⟨N,p,h,len,rfl⟩
  obtain ⟨N,p,h,len,rfl⟩ := z.1
  obtain ⟨M,u,w,le⟩ := profile_candidate h C
  refine ⟨_,z,⟨M,p,u,w,len,?_⟩,fun _ q => z.2 (sub q)⟩
  exact le_antisymm (z.2 ⟨M,p,u,len,rfl⟩) (le α p len)

theorem masks_at_edge (h : N.admissible T) (k : Bool)
    (A : Type*) [Fintype A] [Nonempty A] [DecidableEq A] :
    ∃ B : Tree (X ⊕ Bool), (tips N.backbone).Perm (.inr k :: tips B) ∧
      ∀ col : X → A,
        delta N col k = if
          ((fitch (fun x => {col x}) N.recombinant).1 ∩ (fitch (freeTag col) B).1).Nonempty
        then 0 else 1 := by
  have m := (tags_perm h.1 h.tags).length_eq
  simp only [allNames,List.length_cons,List.length_map] at m
  obtain ⟨w,g⟩ := root_at_tip A (h.tags k) (by omega)
  have d := g.1.nodup_iff.mp h.1
  have n : Sum.inr k ∉ tips w := by simpa [tips] using (fork_nd d).2.2 _ List.mem_cons_self
  refine ⟨w,g.1,fun col => ?_⟩
  let f := augmentedStates col (fitch (fun x => {col x}) N.recombinant).1 k
  have z : fitch f w = fitch (freeTag col) w := by
    apply fitch_congr
    rintro (x|b) hx
    · rfl
    have ne : b ≠ k := by rintro rfl;contradiction
    simp [f,augmentedStates,freeTag,ne]
  let V := Tree.fork (.tip (Sum.inr k)) w
  have ok (x : X ⊕ Bool) : (f x).Nonempty :=
    augmented_ok col N.recombinant k (.tip x) x (by simp [tips])
  have all (x : X ⊕ Bool) : (freeTag col x).Nonempty := by
    cases x <;> simp [freeTag]
  have E : f (.inr k) = _ := show f (.inr k) =
    (fitch (fun x => {col x}) N.recombinant).1 by simp [f,augmentedStates]
  have good : (fitch (freeTag col) w).1.Nonempty := masks (fun x _ => all x)
  have r : rootValue (freeTag col) V = (fitch (freeTag col) w).2 := by
    rw [root_minimum (show Allowed _ V from fun x _ => all x)]
    simp [V,fitch,freeTag,good]
  have u : rootValue f V = (fitch (freeTag col) w).2 +
      if ((fitch (fun x => {col x}) N.recombinant).1 ∩ (fitch (freeTag col) w).1).Nonempty
      then 0 else 1 := by
    rw [root_minimum (show Allowed _ V from fun x _ => ok x)]
    unfold V
    rw [combine_score]
    simp only [increment,z,fitch,E,zero_add]
  unfold delta taggedSite baseline
  dsimp only
  rw [g.2 f ok,g.2 (freeTag col) all,r,u]
  omega

omit [DecidableEq X] [Nonempty A] [Fintype A] in
theorem rename_masks (s : Equiv.Perm A) (col : X → A) (t : Tree X) :
    fitch (fun x => {s (col x)}) t =
      ((fitch (fun x => {col x}) t).1.image s,(fitch (fun x => {col x}) t).2) := by
  induction t with
  | tip => simp [fitch]
  | fork l r ih jh =>
    simp only [fitch,ih,jh,←image_inter _ _ s.injective,image_nonempty,←image_union]
    split <;> rfl

omit [DecidableEq X] in
theorem rename_site (N : Network X) (s : Equiv.Perm A) (col : X → A) (k : Bool) :
    displayCost N (s ∘ col) k = displayCost N col k := by
  unfold displayCost
  cases display N.recombinant k N.backbone with
  | none => rfl
  | some t =>
    simp only [root_minimum (singleton_ok _ _),Function.comp_apply,rename_masks]

omit [DecidableEq X] in
theorem uniform (N : Network X) (a : A) (k : Bool) :
    displayCost N (fun _ => a) k = 0 := by
  have val (t : Tree X) : fitch (fun _ => {a}) t = ({a},0) := by
    induction t with
    | tip => rfl
    | fork l r ih jh => simp [fitch,ih,jh]
  unfold displayCost
  cases display N.recombinant k N.backbone with
  | none => rfl
  | some t => simp only [root_minimum (singleton_ok _ _),val]

omit [DecidableEq X] in
theorem free_bounds (R : Tree X) (nd : (tips B).Nodup) (col : X → A) (k : Bool) :
    let f := blueProbe R col (some k)
    let g := freeTag col
    ∀ a, edgeValue g B a ≤ edgeValue f B a ∧ edgeValue f B a ≤ edgeValue g B a + 1 := by
  let f := blueProbe R col (some k)
  let g := freeTag col
  have z : ∀ y ∈ tips B, y ≠ Sum.inr k → f y = g y := by
    rintro (a|b) _ u
    · rfl
    simp only [ne_eq,Sum.inr.injEq] at u
    simp [f,g,freeTag,blueProbe,augmentedStates,u]
  have le := (bounded nd (.inr k) 0 (fun y m n => (z y m n).symm)
    (by intro p;simp [g,freeTag])).2
  have hi := (bounded nd (.inr k) 1 z (by intro p;split_ifs <;> omega)).2
  exact fun a => ⟨le a,hi a⟩

omit [DecidableEq X] in
theorem offsets (R : Tree X) (nd : (tips B).Nodup) (col : X → A) (i j : Bool) :
    let P := fun k => fitch (blueProbe R col (some k)) B
    (P j).2 ≤ (P i).2 + 1 ∧ ((P i).2 < (P j).2 → (P i).1 ⊆ (P j).1) := by
  let P := fun k => fitch (blueProbe R col (some k)) B
  have bound (a : A) : (P j).2 + (if a ∈ (P j).1 then 0 else 1) ≤
      (P i).2 + (if a ∈ (P i).1 then 0 else 1) + 1 := by
    have down := (free_bounds R nd col i a).1
    have up := (free_bounds R nd col j a).2
    have le := up.trans (Nat.add_le_add_right down 1)
    have e (k) : Allowed (blueProbe R col (some k)) B := augmented_ok col R k B
    rw [message (e j) a,message (e i) a] at le
    exact le
  constructor
  · obtain ⟨a,m⟩ := masks (show Allowed (blueProbe R col (some i)) B from augmented_ok col R i B)
    have u := bound a
    rw [ite_eq_left (show a ∈ (P i).1 from m)] at u
    exact (Nat.le_add_right _ _).trans u
  change (P i).2 < (P j).2 → (P i).1 ⊆ (P j).1
  intro h a m
  have u := bound a
  by_contra n
  rw [ite_eq_right n,ite_eq_left m] at u
  omega

end
end LinkedPattern
