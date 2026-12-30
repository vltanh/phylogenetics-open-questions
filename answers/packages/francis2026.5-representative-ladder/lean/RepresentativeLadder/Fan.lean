module

public import RepresentativeLadder.Anchors
import all RepresentativeLadder.Network

namespace RepresentativeLadder

variable {n : ℕ} {X : Type} (lab : X ≃ Taxa n)

private theorem armPred (b : Bool) (i : Fin (n+1)) :
    single (fun u => arcs n u (.arm b i)) := by
  cases i using Fin.cases with
  | zero =>
    refine ⟨.root,?_⟩
    rintro (_|⟨c,j⟩|k|k) <;> simp [arcs]
  | succ i =>
    refine ⟨.arm b i.castSucc,?_⟩
    rintro (_|⟨c,j⟩|k|k) <;> simp [arcs, Fin.ext_iff]

private theorem armOut (b : Bool) (i : Fin n) :
    ∀ w, arcs n (.arm b i.castSucc) w ↔ w = .arm b i.succ ∨ w = .join i := by
  rintro (_|⟨c,j⟩|k|k) <;> simp [arcs, Fin.ext_iff, eq_comm]

private theorem tipOnly (i : Fin n) : ∀ w, arcs n w (.tip i) ↔ w = .join i := by
  rintro (_|⟨c,j⟩|k|k) <;> simp [arcs]

private theorem armLast (b : Bool) : ∀ w, ¬arcs n (.arm b (Fin.last n)) w := by
  rintro (_|⟨c,j⟩|k|k) <;> simp [arcs] <;> omega

private theorem armPair (i : Fin n) :
    ∀ w, arcs n w (.join i) ↔ w = .arm false i.castSucc ∨ w = .arm true i.castSucc := by
  rintro (_|⟨c,j⟩|k|k) <;> simp [arcs, Fin.ext_iff]
  cases c <;> simp

private theorem armSeparated (b c : Bool) (i j : Fin (n+1))
    (h : below (arcs n) (.arm b i) (.arm c j)) : b = c := by
  let p : Fork n → Prop
    | .root => False
    | .arm x _ => x = b
    | _ => True
  have aux {w} (a : below (arcs n) (.arm b i) w) : p w := by
    induction a with
    | refl => exact rfl
    | @tail x y _ e ih =>
      cases x <;> cases y <;> simp_all [p,arcs]
  exact (aux h).symm

private theorem noShortcuts (x y z : Fork n) (a : arcs n x z) (b : arcs n y z)
    (hne : x ≠ y) : ¬ below (arcs n) x y := by
  cases z with
  | root => cases x <;> contradiction
  | arm d i =>
    obtain ⟨p,h⟩ := armPred d i
    exact False.elim (hne (((h _).mp a).trans ((h _).mp b).symm))
  | tip i =>
    exact False.elim (hne (((tipOnly i x).mp a).trans ((tipOnly i y).mp b).symm))
  | join i =>
    rcases (armPair i x).mp a with rfl|rfl <;> rcases (armPair i y).mp b with rfl|rfl
    all_goals intro e
    all_goals have := armSeparated _ _ _ _ e
    all_goals simp_all

private theorem fanSinks (v : Fork n) :
    (∀ w, ¬arcs n v w) ↔ ∃ a, taxon (lab a) = v := by
  constructor
  · intro h
    cases v with
    | root => exact False.elim (h (.arm false 0) rfl)
    | arm b i =>
      cases i using Fin.lastCases with
      | last => exact ⟨lab.symm (.inl b),by rw [lab.apply_symm_apply]; rfl⟩
      | cast i => exact False.elim (h (.join i) rfl)
    | join i => exact False.elim (h (.tip i) rfl)
    | tip i => exact ⟨lab.symm (.inr i),by rw [lab.apply_symm_apply]; rfl⟩
  · rintro ⟨a,rfl⟩
    cases lab a with
    | inl b => exact armLast b
    | inr i => intro w; cases w <;> simp [arcs,taxon]

public theorem fan_normal {n : ℕ} {X : Type} (lab : X ≃ Taxa n) : Normal (fan lab) := by
  refine ⟨?_,?_,?_,?_,fanSinks lab,?_,?_,noShortcuts⟩
  · intro x y
    cases x <;> cases y <;> simp [fan,arcs,heightOf] <;> intros <;> omega
  · intro x; cases x <;> simp [fan,arcs]
  · refine ⟨.arm false 0, .arm true 0, by simp, ?_⟩
    rintro (_|⟨b,i⟩|k|k) <;> simp [fan,arcs]
    cases b <;> simp
  · have inj : Function.Injective (@taxon n) := by
      rintro (a|i) (b|j) <;> simp [taxon]
    exact inj.comp lab.injective
  · rintro (_|⟨b,i⟩|k|k) h
    · exact False.elim (h rfl)
    · refine .inl ⟨armPred b i, ?_⟩
      cases i using Fin.lastCases with
      | last => exact .inl (armLast b)
      | cast i => exact .inr ⟨.arm b i.succ,.join i, by simp,armOut b i⟩
    · refine .inr ⟨⟨.arm false k.castSucc, .arm true k.castSucc, by simp,armPair k⟩, .tip k, ?_⟩
      rintro (_|⟨d,i⟩|j|j) <;> simp [fan,arcs,eq_comm]
    · exact .inl ⟨⟨_,tipOnly k⟩,.inl (by intro w;cases w <;> simp [fan,arcs])⟩
  · rintro (_|⟨b,i⟩|k|k) w h
    · refine ⟨.arm false 0, ?_⟩
      rintro (_|⟨d,i⟩|j|j) <;> simp [fan,arcs]
    · cases i using Fin.lastCases with
      | last => exact False.elim (armLast b _ h)
      | cast i =>
        refine ⟨.arm b i.succ, ?_⟩
        rintro (_|⟨d,j⟩|a|a) <;> simp [fan,arcs,Fin.ext_iff]
    · exact ⟨.tip k,tipOnly k⟩
    · cases w <;> contradiction

public theorem fan_switch {n : ℕ} {X : Type} (lab : X ≃ Taxa n) (f : Fin n → Bool) :
    Switching (fan lab) (switched f) := by
  refine ⟨fun _ _ h => h.1, ?_⟩
  rintro (_|⟨b,i⟩|k|k) h
  · exact False.elim (h rfl)
  · simpa only [switched, reduceCtorEq, forall_const, false_implies, implies_true, and_true]
      using armPred b i
  · refine ⟨.arm (f k) k.castSucc, ?_⟩
    rintro (_|⟨d,j⟩|a|a) <;> simp [switched, arcs]
    grind [Fin.ext_iff]
  · exact ⟨.join k, by simp [switched,tipOnly]⟩

private theorem within (f : Fin n → Bool) (b : Bool) (i : Fin (n+1)) :
    below (switched f) (.arm b 0) (.arm b i) := by
  induction i using Fin.induction with
  | zero => exact .refl
  | succ i ih => exact .tail ih (by simp [switched,arcs])

public theorem zone_iff {n : ℕ} (f : Fin n → Bool) (b : Bool) (x : Taxa n) :
    below (switched f) (.arm b 0) (taxon x) ↔ b = bank f x := by
  have stay {y : Fork n} (h : below (switched f) (.arm b 0) y) : zone f b y := by
    induction h with
    | refl => exact rfl
    | @tail u v _ e ih =>
      cases u <;> cases v <;> simp_all [switched,arcs,zone]
  constructor
  · intro h
    have z := stay h
    cases x <;> exact z
  · intro e
    subst b
    cases x with
    | inl d => exact within f d (Fin.last n)
    | inr i =>
      have edge : switched f (.arm (f i) i.castSucc) (.join i) := by simp [switched,arcs]
      exact .tail (.tail (within f _ _) edge) (by simp [taxon,switched,arcs])

private theorem assigned (x y z : Taxa n) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (ok : ¬ samePair (.inl false) (.inl true) x y) :
    ∃ f : Fin n → Bool, bank f x = bank f y ∧ bank f x ≠ bank f z := by
  classical
  let b := decide (x = .inl true ∨ y = .inl true ∨ z = .inl false)
  let f := fun i : Fin n => if z = .inr i then !b else b
  refine ⟨f, ?_⟩
  rcases x with ((_|_)|i) <;> rcases y with ((_|_)|j) <;> rcases z with ((_|_)|k) <;>
    simp_all [bank, samePair, f, b] <;> grind

public theorem fan_shows {n : ℕ} {X : Type} (lab : X ≃ Taxa n) (a b c : X)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ok : ¬ samePair (lab.symm (.inl false)) (lab.symm (.inl true)) a b) :
    shows (fan lab) a b c := by
  have allowed : ¬samePair (.inl false) (.inl true) (lab a) (lab b) := by
    simpa [samePair, Equiv.eq_symm_apply] using ok
  obtain ⟨f,p,q⟩ := assigned _ _ _ (lab.injective.ne hab) (lab.injective.ne hac)
    (lab.injective.ne hbc) allowed
  exact ⟨_,fan_switch lab f,.arm (bank f (lab a)) 0,(zone_iff _ _ _).mpr rfl,
    (zone_iff _ _ _).mpr p,fun r => q ((zone_iff _ _ _).mp r)⟩

public theorem choose_ports {n : ℕ} (a b : Fin (n+2)) (ne : a ≠ b) :
    ∃ lab : Fin (n+2) ≃ Taxa n, lab.symm (.inl false) = a ∧ lab.symm (.inl true) = b := by
  let e : Taxa n ≃ Fin (n+2) := Fintype.equivOfCardEq (by simp [Taxa,add_comm])
  let g := e.trans (Equiv.swap (e (.inl false)) a)
  have hg : g (.inl false) = a := by simp [g]
  have ht : g (.inl true) ≠ a := hg ▸ g.injective.ne (by simp)
  refine ⟨(g.trans (Equiv.swap (g (.inl true)) b)).symm,?_,?_⟩
  · simp [hg,Equiv.swap_apply_of_ne_of_ne ht.symm ne]
  · simp

private theorem above_arm {p q : Fork n} (h : below (arcs n) p q) :
    ∀ (b : Bool) (i : Fin (n+1)), q = .arm b i → p = .root ∨ ∃ j, p = .arm b j := by
  induction h with
  | refl =>
    rintro b i rfl
    exact .inr ⟨i,rfl⟩
  | @tail u v h e ih =>
    rintro b i rfl
    cases u with
    | root =>
      left
      cases h with
      | refl => rfl
      | @tail y _ _ a => cases y <;> contradiction
    | arm d j =>
      have eq : d = b := e.1
      exact ih _ j (by rw [eq])
    | join | tip => contradiction

private theorem fan_missing {e : Fork n → Fork n → Prop} (h : Switching (fan lab) e)
    (z : Fork n) (d : Bool)
    (hx : below e z (taxon (.inl d))) (hy : below e z (taxon (.inl (!d)))) :
    z = .root := by
  have lift' {x y : Fork n} (p : below e x y) : below (arcs n) x y := by
    induction p with
    | refl => exact .refl
    | tail _ a ih => exact .tail ih (h.1 _ _ a)
  rcases above_arm (lift' hx) d (Fin.last n) rfl with h|⟨i,rfl⟩
  · exact h
  · have bad := above_arm (lift' hy) (!d) (Fin.last n) rfl
    cases d <;> simp at bad

public theorem fan_exact {n : ℕ} {X : Type} (lab : X ≃ Taxa n) (a b c : X)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    shows (fan lab) a b c ↔ ¬ samePair (lab.symm (.inl false)) (lab.symm (.inl true)) a b := by
  refine ⟨?_,fan_shows lab a b c hab hac hbc⟩
  rintro ⟨e,h,z,hx,hy,no⟩ hp
  have hz : z = .root := by
    rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp only [fan,Function.comp_apply,lab.apply_symm_apply] at hx hy
    · exact fan_missing lab h z false hx hy
    · exact fan_missing lab h z true hx hy
  apply no
  rw [hz]
  have g := fan_normal lab
  have path (u : Fork n) : below e .root u := by
    induction u using (measure (fan lab).rank).wf.induction with
    | h u ih =>
      by_cases hu : u = (fan lab).root
      · rw [hu]; exact .refl
      obtain ⟨p,hp⟩ := h.2 u hu
      have edge := (hp p).mpr rfl
      exact .tail (ih p (g.increasing _ _ (h.1 _ _ edge))) edge
  exact path _

end RepresentativeLadder
