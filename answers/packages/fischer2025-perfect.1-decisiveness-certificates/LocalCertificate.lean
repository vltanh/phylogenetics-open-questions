module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic

/-! Bounded-width quartet implications, in the complementary representation:
    D consists of the four-sets whose rainbow status is still possible. -/
@[expose] public section

namespace LocalCertificate

open Finset
variable {α : Type*} [DecidableEq α]

def Rainbow (c : α → Fin 4) (S : Finset α) : Prop := ∀ i, ∃ x ∈ S, c x = i

def Allows (D : Finset (Finset α)) (W : Finset α) (c : α → Fin 4) : Prop :=
  ∀ G ∈ W.powersetCard 4, Rainbow c G → G ∈ D

def FourWay (U : Finset α) (D : Finset (Finset α)) : Prop :=
  ¬ ∃ c, Rainbow c U ∧ Allows D U c

def Survives (w : ℕ) (U : Finset α) (D : Finset (Finset α)) (F : Finset α) : Prop :=
  ∀ W ⊆ U, F ⊆ W → W.card ≤ w → ∃ c, Rainbow c F ∧ Allows D W c

noncomputable def pass (w : ℕ) (U : Finset α) (D : Finset (Finset α)) : Finset (Finset α) := by
  classical
  exact D.filter (Survives w U D)

omit [DecidableEq α] in
@[simp] theorem mem_pass {w : ℕ} {U F : Finset α} {D : Finset (Finset α)} :
    F ∈ pass w U D ↔ F ∈ D ∧ Survives w U D F := by classical simp [pass]

omit [DecidableEq α] in
theorem pass_subset (w : ℕ) (U : Finset α) (D : Finset (Finset α)) : pass w U D ⊆ D :=
  fun _ h => (mem_pass.mp h).1

omit [DecidableEq α] in
theorem pass_mono {w v : ℕ} {U : Finset α} {D E : Finset (Finset α)}
    (width : w ≤ v) (sub : D ⊆ E) : pass v U D ⊆ pass w U E := by
  intro F h
  obtain ⟨hF, surv⟩ := mem_pass.mp h
  refine mem_pass.mpr ⟨sub hF, ?_⟩
  intro W hW hFW hw
  obtain ⟨c,r,ok⟩ := surv W hW hFW (hw.trans width)
  exact ⟨c,r,fun G hG h => sub (ok G hG h)⟩

omit [DecidableEq α] in
theorem global_coloring_preserved {w : ℕ} {U : Finset α} {D : Finset (Finset α)}
    {c : α → Fin 4} : Allows (pass w U D) U c ↔ Allows D U c := by
  constructor
  · exact fun h G hG r => pass_subset _ _ _ (h G hG r)
  · intro h G hG r
    refine mem_pass.mpr ⟨h G hG r, ?_⟩
    intro W hW _ _
    exact ⟨c,r,fun T hT rt => h T (mem_powersetCard.mpr
      ⟨(mem_powersetCard.mp hT).1.trans hW,(mem_powersetCard.mp hT).2⟩) rt⟩

noncomputable def rounds (w : ℕ) (U : Finset α) : ℕ → Finset (Finset α) → Finset (Finset α)
  | 0, D => D
  | r+1, D => rounds w U r (pass w U D)

noncomputable def terminal (w : ℕ) (U : Finset α) (D : Finset (Finset α)) :=
  rounds w U (U.powersetCard 4).card D

def Certifies (w : ℕ) (U : Finset α) (D : Finset (Finset α)) : Prop :=
  terminal w U D = ∅

omit [DecidableEq α] in
theorem rounds_mono {w v : ℕ} {U : Finset α} (r : ℕ) (width : w ≤ v)
    (D E : Finset (Finset α)) (sub : D ⊆ E) : rounds v U r D ⊆ rounds w U r E := by
  induction r generalizing D E with
  | zero => exact sub
  | succ _ ih => exact ih _ _ (pass_mono width sub)

omit [DecidableEq α] in
theorem certifies_mono {w v : ℕ} {U : Finset α} {D : Finset (Finset α)} (width : w ≤ v)
    (h : Certifies w U D) : Certifies v U D := by
  have sub := rounds_mono (U := U) (U.powersetCard 4).card width D D Subset.rfl
  exact subset_empty.mp (h ▸ (show terminal v U D ⊆ terminal w U D from sub))

omit [DecidableEq α] in
theorem rounds_coloring {w : ℕ} {U : Finset α} {c : α → Fin 4}
    (r : ℕ) (D : Finset (Finset α)) : Allows (rounds w U r D) U c ↔ Allows D U c := by
  induction r generalizing D with
  | zero => rfl
  | succ _ ih => exact (ih _).trans global_coloring_preserved

omit [DecidableEq α] in
theorem rounds_fixed {w : ℕ} {U : Finset α} {D : Finset (Finset α)}
    (h : pass w U D = D) (r : ℕ) : rounds w U r D = D := by
  induction r with
  | zero => rfl
  | succ _ ih => simpa only [rounds,h] using ih

theorem terminal_fixed {w : ℕ} {U : Finset α} {D : Finset (Finset α)}
    (uniform : D ⊆ U.powersetCard 4) : pass w U (terminal w U D) = terminal w U D := by
  suffices enough : ∀ r E, E.card ≤ r → pass w U (rounds w U r E) = rounds w U r E by
    exact enough _ _ (card_le_card uniform)
  intro r
  induction r with
  | zero =>
    intro E h
    have e : E = ∅ := card_eq_zero.mp (by omega)
    simpa [e,rounds] using pass_subset w U ∅
  | succ r ih =>
    intro E h
    by_cases e : pass w U E = E
    · simpa only [rounds_fixed e] using e
    · have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨pass_subset w U E,e⟩)
      exact ih _ (by omega)

omit [DecidableEq α] in
theorem rainbow_mono {c : α → Fin 4} {F W : Finset α} (h : F ⊆ W) (r : Rainbow c F) :
    Rainbow c W := by
  intro i
  obtain ⟨x,hx,hc⟩ := r i
  exact ⟨x,h hx,hc⟩

theorem rainbow_has_quartet {c : α → Fin 4} {U : Finset α} (h : Rainbow c U) :
    ∃ F ∈ U.powersetCard 4, Rainbow c F := by
  classical
  choose pick inside color using h
  have inj : Function.Injective pick := fun i j eq => by simpa [color] using congrArg c eq
  let F := univ.image pick
  refine ⟨F,mem_powersetCard.mpr ⟨?_,?_⟩,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact inside i
  · simp [F,card_image_of_injective _ inj]
  · intro i
    exact ⟨pick i,mem_image.mpr ⟨i,mem_univ _,rfl⟩,color i⟩

theorem certifies_fourWay {w : ℕ} {U : Finset α} {D : Finset (Finset α)}
    (h : Certifies w U D) : FourWay U D := by
  rintro ⟨c,r,ok⟩
  obtain ⟨F,hF,rF⟩ := rainbow_has_quartet r
  have out : F ∈ terminal w U D := ((rounds_coloring _ D).mpr ok) F hF rF
  exact notMem_empty F (h ▸ out)

omit [DecidableEq α] in
theorem full_width_pass_empty {w : ℕ} {U : Finset α} {D : Finset (Finset α)}
    (width : U.card ≤ w) (uniform : D ⊆ U.powersetCard 4) (h : FourWay U D) :
    pass w U D = ∅ := by
  apply subset_empty.mp
  intro F hF
  obtain ⟨hD,surv⟩ := mem_pass.mp hF
  have sub := (mem_powersetCard.mp (uniform hD)).1
  obtain ⟨c,r,ok⟩ := surv U Subset.rfl sub width
  exact (h ⟨c,rainbow_mono sub r,ok⟩).elim

theorem full_width_iff {w : ℕ} {U : Finset α} {D : Finset (Finset α)}
    (width : U.card ≤ w) (uniform : D ⊆ U.powersetCard 4) :
    Certifies w U D ↔ FourWay U D := by
  refine ⟨certifies_fourWay,fun h => ?_⟩
  change rounds w U (U.powersetCard 4).card D = ∅
  have step := full_width_pass_empty width uniform h
  cases eq : (U.powersetCard 4).card with
  | zero =>
    have e := card_eq_zero.mp eq
    exact subset_empty.mp (e ▸ uniform)
  | succ r =>
    rw [rounds,step]
    exact rounds_fixed (subset_empty.mp (pass_subset w U ∅)) _

/-- Label the four members of F distinctly, assigning every outside taxon the color of x. -/
private theorem anchored_coloring {F : Finset α} (size : F.card = 4) {x : α} (hx : x ∈ F) :
    ∃ c : α → Fin 4, Rainbow c F ∧
      ∀ y ∈ F, y ≠ x → ∀ z, c z = c y → z = y := by
  classical
  let e : F ≃ Fin 4 := Fintype.equivFinOfCardEq (by simpa using size)
  let c := fun z => if hz : z ∈ F then e ⟨z,hz⟩ else e ⟨x,hx⟩
  refine ⟨c,?_,?_⟩
  · intro i
    refine ⟨(e.symm i).val,(e.symm i).property,?_⟩
    simp [c]
  · intro y hy different z eq
    by_cases hz : z ∈ F
    · simpa [c,hz,hy] using eq
    · have bad : x = y := by simpa [c,hz,hy] using eq
      exact (different bad.symm).elim

theorem width_five_survival {F U : Finset α} {D : Finset (Finset α)}
    (size : F.card = 4) (ground : F ⊆ U) (missing : F ∈ D) :
    Survives 5 U D F ↔ ∀ v ∈ U, v ∉ F → ∃ x ∈ F, insert v (F.erase x) ∈ D := by
  classical
  constructor
  · intro surv v hv out
    obtain ⟨c,rf,ok⟩ := surv (insert v F) (insert_subset hv ground) (subset_insert ..)
      (by simp [card_insert_of_notMem out,size])
    obtain ⟨x,hx,same⟩ := rf (c v)
    refine ⟨x,hx,ok _ (mem_powersetCard.mpr ⟨insert_subset_insert _ (erase_subset ..),?_⟩) ?_⟩
    · have hv' : v ∉ F.erase x := fun h => out (mem_of_mem_erase h)
      simp [card_insert_of_notMem hv',card_erase_of_mem hx,size]
    · intro i
      obtain ⟨z,hz,col⟩ := rf i
      by_cases eq : z = x
      · exact ⟨v,mem_insert_self ..,same.symm.trans (eq ▸ col)⟩
      · exact ⟨z,mem_insert_of_mem (mem_erase.mpr ⟨eq,hz⟩),col⟩
  · intro st W inside contains width
    by_cases eq : W = F
    · subst W
      have pos : 0 < F.card := by omega
      obtain ⟨x,hx⟩ := card_pos.mp pos
      obtain ⟨c,rf,_⟩ := anchored_coloring size hx
      refine ⟨c,rf,fun G hG _ => ?_⟩
      obtain ⟨sub,cg⟩ := mem_powersetCard.mp hG
      exact (eq_of_subset_of_card_le sub (by omega)) ▸ missing
    · obtain ⟨v,hv,out⟩ := not_subset.mp (fun h => eq (Subset.antisymm h contains))
      have ins : insert v F = W := eq_of_subset_of_card_le (insert_subset hv contains)
        (by simp [card_insert_of_notMem out,size]; omega)
      obtain ⟨x,hx,swap⟩ := st v (inside hv) out
      obtain ⟨c,rf,singles⟩ := anchored_coloring size hx
      refine ⟨c,rf,fun G hG rg => ?_⟩
      obtain ⟨sub,cg⟩ := mem_powersetCard.mp hG
      by_cases full : F ⊆ G
      · exact (eq_of_subset_of_card_le full (by omega)) ▸ missing
      · obtain ⟨y,hy,absent⟩ := not_subset.mp full
        have yx : y = x := by
          by_contra diff
          obtain ⟨z,hz,cz⟩ := rg (c y)
          exact absent (singles y hy diff z cz ▸ hz)
        subst y
        have small : G ⊆ insert v (F.erase x) := by
          intro z hz
          obtain rfl | inn := mem_insert.mp (ins ▸ sub hz)
          · exact mem_insert_self ..
          · exact mem_insert_of_mem (mem_erase.mpr ⟨fun e => absent (e ▸ hz),inn⟩)
        have hv' : v ∉ F.erase x := fun h => out (mem_of_mem_erase h)
        have sz : (insert v (F.erase x)).card = 4 := by
          simp [card_insert_of_notMem hv',card_erase_of_mem hx,size]
        exact (eq_of_subset_of_card_le small (by omega)) ▸ swap

section Cloning
variable {β : Type*} [DecidableEq β]

/-- Pull back a deficit by a map of taxa. A quartet with repeated image is always covered
    if the initial deficit is four-uniform. -/
def liftDeficit (p : β → α) (V : Finset β) (D : Finset (Finset α)) :=
  (V.powersetCard 4).filter (fun F => F.image p ∈ D)

omit [DecidableEq β] in
private theorem rainbow_image {p : β → α} {G : Finset β} {c : α → Fin 4} :
    Rainbow (c ∘ p) G ↔ Rainbow c (G.image p) := by
  constructor
  · intro r i
    obtain ⟨x,hx,col⟩ := r i
    exact ⟨p x,mem_image_of_mem _ hx,col⟩
  · intro r i
    obtain ⟨y,hy,col⟩ := r i
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact ⟨x,hx,col⟩

omit [DecidableEq β] in
private theorem card_rainbow_image {p : β → α} {G : Finset β} {c : α → Fin 4}
    (size : G.card = 4) (r : Rainbow c (G.image p)) : (G.image p).card = 4 := by
  obtain ⟨T,hT,_⟩ := rainbow_has_quartet r
  obtain ⟨sub,ct⟩ := mem_powersetCard.mp hT
  have low := card_le_card sub
  have hi := card_image_le (s := G) (f := p)
  omega

/-- A section of a surjection on the ground sets can be chosen to represent a prescribed
    quartet, provided its projection has the same size. -/
private theorem adapted_section (p : β → α) {V F : Finset β} (sub : F ⊆ V)
    (size : (F.image p).card = F.card) (ne : F.Nonempty) :
    ∃ j : α → β, (∀ x ∈ V.image p, j x ∈ V ∧ p (j x) = x) ∧ (F.image p).image j = F := by
  classical
  let arbitrary := ne.choose
  let j := fun x => if hf : x ∈ F.image p then (mem_image.mp hf).choose
    else if hv : x ∈ V.image p then (mem_image.mp hv).choose else arbitrary
  have inF : ∀ x ∈ F.image p, j x ∈ F ∧ p (j x) = x := by
    intro x hx
    simpa only [j,dite_eq_left hx] using (mem_image.mp hx).choose_spec
  refine ⟨j,?_,?_⟩
  · intro x hx
    by_cases hf : x ∈ F.image p
    · exact ⟨sub (inF x hf).1,(inF x hf).2⟩
    · simpa only [j,dite_eq_right hf,dite_eq_left hx] using (mem_image.mp hx).choose_spec
  · apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact (inF x hx).1
    · rw [card_image_of_injOn,size]
      intro x hx y hy e
      simpa [(inF x hx).2,(inF y hy).2] using congrArg p e

theorem pass_lift (p : β → α) (V : Finset β) (w : ℕ) {D : Finset (Finset α)}
    (uniform : D ⊆ (V.image p).powersetCard 4) :
    pass w V (liftDeficit p V D) = liftDeficit p V (pass w (V.image p) D) := by
  classical
  ext F
  constructor
  · intro h
    obtain ⟨hF,surv⟩ := mem_pass.mp h
    obtain ⟨quartet,missing⟩ := mem_filter.mp hF
    obtain ⟨ground,size⟩ := mem_powersetCard.mp quartet
    have ps := (mem_powersetCard.mp (uniform missing)).2
    refine mem_filter.mpr ⟨quartet,mem_pass.mpr ⟨missing,?_⟩⟩
    obtain ⟨j,sec,liftF⟩ := adapted_section p ground (ps.trans size.symm)
      (card_pos.mp (by omega))
    intro W inside contains width
    have wind : W.image j ⊆ V := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact (sec x (inside hx)).1
    obtain ⟨c,r,ok⟩ := surv (W.image j) wind (liftF ▸ image_subset_image contains)
      (card_image_le.trans width)
    refine ⟨c ∘ j,rainbow_image.mpr (by rw [liftF]; exact r),?_⟩
    intro G hG rg
    obtain ⟨gs,cg⟩ := mem_powersetCard.mp hG
    have rr := rainbow_image.mp rg
    have hD := (mem_filter.mp (ok (G.image j) (mem_powersetCard.mpr
      ⟨image_subset_image gs,card_rainbow_image cg rr⟩) rr)).2
    have cancel : (G.image j).image p = G := by
      ext x
      constructor
      · intro hx
        obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
        obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
        simpa [(sec y (inside (gs hy))).2] using hy
      · intro hx
        exact mem_image.mpr ⟨j x,mem_image_of_mem _ hx,(sec x (inside (gs hx))).2⟩
    exact cancel ▸ hD
  · intro h
    obtain ⟨quartet,old⟩ := mem_filter.mp h
    obtain ⟨missing,surv⟩ := mem_pass.mp old
    refine mem_pass.mpr ⟨mem_filter.mpr ⟨quartet,missing⟩,?_⟩
    intro W inside contains width
    obtain ⟨c,r,ok⟩ := surv (W.image p) (image_subset_image inside)
      (image_subset_image contains) (card_image_le.trans width)
    refine ⟨c ∘ p,rainbow_image.mpr r,?_⟩
    intro G hG rg
    obtain ⟨gs,cg⟩ := mem_powersetCard.mp hG
    have rr := rainbow_image.mp rg
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨gs.trans inside,cg⟩,
      ok _ (mem_powersetCard.mpr ⟨image_subset_image gs,card_rainbow_image cg rr⟩) rr⟩

theorem rounds_lift (p : β → α) (V : Finset β) (w r : ℕ) (D : Finset (Finset α))
    (uniform : D ⊆ (V.image p).powersetCard 4) :
    rounds w V r (liftDeficit p V D) = liftDeficit p V (rounds w (V.image p) r D) := by
  induction r generalizing D with
  | zero => rfl
  | succ r ih =>
    simp only [rounds,pass_lift p V w uniform]
    exact ih _ ((pass_subset ..).trans uniform)

private theorem lift_empty_iff (p : β → α) (V : Finset β) (D : Finset (Finset α))
    (uniform : D ⊆ (V.image p).powersetCard 4) : liftDeficit p V D = ∅ ↔ D = ∅ := by
  classical
  constructor
  · intro empty
    apply subset_empty.mp
    intro F hF
    obtain ⟨sub,size⟩ := mem_powersetCard.mp (uniform hF)
    choose j inside section_eq using fun x : F => mem_image.mp (sub x.property)
    let H := F.attach.image j
    have inj : Function.Injective j := by
      intro x y eq
      apply Subtype.ext
      simpa [section_eq] using congrArg p eq
    have quart : H ∈ V.powersetCard 4 := by
      refine mem_powersetCard.mpr ⟨?_,?_⟩
      · intro y hy
        obtain ⟨x,_,rfl⟩ := mem_image.mp hy
        exact inside x
      · simpa [H,card_image_of_injective _ inj] using size
    have project : H.image p = F := by
      ext x
      constructor
      · intro hx
        obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
        obtain ⟨z,_,rfl⟩ := mem_image.mp hy
        simp [section_eq]
      · intro hx
        let z : F := ⟨x,hx⟩
        exact mem_image.mpr ⟨j z,mem_image_of_mem _ (mem_attach _ z),section_eq z⟩
    have bad : H ∈ liftDeficit p V D := mem_filter.mpr ⟨quart,project ▸ hF⟩
    exact (notMem_empty H (empty ▸ bad)).elim
  · rintro rfl
    simp [liftDeficit]

omit [DecidableEq α] in
private theorem rounds_add (U : Finset α) (w r s : ℕ) (D : Finset (Finset α)) :
    rounds w U (r + s) D = rounds w U s (rounds w U r D) := by
  induction r generalizing D with
  | zero => simp [rounds]
  | succ r ih => simp only [Nat.succ_add,rounds,ih]

omit [DecidableEq α] in
private theorem rounds_subset (U : Finset α) (w r : ℕ) (D : Finset (Finset α)) :
    rounds w U r D ⊆ D := by
  induction r generalizing D with
  | zero => exact Subset.rfl
  | succ r ih => exact (ih _).trans (pass_subset ..)

theorem certifies_iff_some_round {w : ℕ} {U : Finset α} {D : Finset (Finset α)}
    (uniform : D ⊆ U.powersetCard 4) : Certifies w U D ↔ ∃ r, rounds w U r D = ∅ := by
  refine ⟨fun h => ⟨_,h⟩,?_⟩
  rintro ⟨r,empty⟩
  let m := (U.powersetCard 4).card
  have fix := rounds_fixed (terminal_fixed (w := w) uniform) r
  change rounds w U r (rounds w U m D) = rounds w U m D at fix
  rw [← rounds_add,Nat.add_comm,rounds_add,empty,rounds_fixed (subset_empty.mp
    (pass_subset w U ∅))] at fix
  exact fix.symm

theorem certifies_lift_iff (p : β → α) (V : Finset β) (w : ℕ) (D : Finset (Finset α))
    (uniform : D ⊆ (V.image p).powersetCard 4) :
    Certifies w V (liftDeficit p V D) ↔ Certifies w (V.image p) D := by
  have lifted : liftDeficit p V D ⊆ V.powersetCard 4 := filter_subset ..
  rw [certifies_iff_some_round lifted,certifies_iff_some_round uniform]
  apply exists_congr
  intro r
  rw [rounds_lift p V w r D uniform]
  exact lift_empty_iff _ _ _ ((rounds_subset ..).trans uniform)

theorem terminal_lift (p : β → α) (V : Finset β) (w : ℕ) (D : Finset (Finset α))
    (uniform : D ⊆ (V.image p).powersetCard 4) :
    terminal w V (liftDeficit p V D) = liftDeficit p V (terminal w (V.image p) D) := by
  let m := (V.powersetCard 4).card
  let n := ((V.image p).powersetCard 4).card
  have lifted : liftDeficit p V D ⊆ V.powersetCard 4 := filter_subset ..
  calc
    _ = rounds w V (m+n) (liftDeficit p V D) := by
      rw [rounds_add]
      exact (rounds_fixed (terminal_fixed lifted) n).symm
    _ = liftDeficit p V (rounds w (V.image p) (m+n) D) := rounds_lift p V w (m+n) D uniform
    _ = _ := by
      rw [Nat.add_comm,rounds_add]
      exact congrArg _ (rounds_fixed (terminal_fixed uniform) m)

end Cloning

def uncovered (U : Finset α) (loci : Finset (Finset α)) :=
  (U.powersetCard 4).filter (fun F => ∀ L ∈ loci, ¬F ⊆ L)

theorem fourWay_loci (U : Finset α) (loci : Finset (Finset α)) :
    FourWay U (uncovered U loci) ↔
      ∀ c, Rainbow c U → ∃ L ∈ loci, ∃ F ∈ U.powersetCard 4, F ⊆ L ∧ Rainbow c F := by
  classical
  constructor
  · intro four c surj
    by_contra no
    apply four ⟨c,surj,?_⟩
    intro F hF r
    exact mem_filter.mpr ⟨hF,fun L hL sub => no ⟨L,hL,F,hF,sub,r⟩⟩
  · rintro four ⟨c,surj,allowed⟩
    obtain ⟨L,hL,F,hF,sub,r⟩ := four c surj
    exact (mem_filter.mp (allowed F hF r)).2 L hL sub

end LocalCertificate
