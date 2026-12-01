import QuadraticConsensus.Order

namespace QuadraticConsensus
variable {n m : ℕ}

/-- Complete loop invariant for the literal one-taxon pointer updates. -/
theorem lastSeen_spec (d : Data n m) (x : Fin n) (v : Fin m) (k : ℕ) (hk : k ≤ m) :
    lastSeen d x k = some v ↔ v.val < k ∧ x ∈ d.S v ∧
      ∀ w : Fin m, w.val < k → x ∈ d.S w → w.val ≤ v.val := by
  revert hk
  induction k with
  | zero => intro hk; simp [lastSeen]
  | succ k ih =>
      intro hk
      have hkm : k < m := by omega
      simp only [lastSeen,dif_pos hkm]
      by_cases hx : x ∈ d.S ⟨k,hkm⟩
      · rw [if_pos hx]
        constructor
        · intro he
          have hv : (⟨k,hkm⟩ : Fin m) = v := Option.some.inj he
          subst v
          refine ⟨Nat.lt_succ_self k,hx,?_⟩
          intro w hw _
          exact Nat.le_of_lt_succ hw
        · rintro ⟨hv,hm,hmax⟩
          have hkv : k ≤ v.val := hmax ⟨k,hkm⟩ (Nat.lt_succ_self k) hx
          have he : v = ⟨k,hkm⟩ := Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hv) hkv)
          rw [he]
      · rw [if_neg hx,ih (by omega)]
        constructor
        · rintro ⟨hv,hm,hmax⟩
          refine ⟨by omega,hm,?_⟩
          intro w hw hwm
          have hwk : w.val < k := by
            by_contra hh
            have he : w = ⟨k,hkm⟩ := Fin.ext (show w.val = k by omega)
            exact hx (by simpa only [he] using hwm)
          exact hmax w hwk hwm
        · rintro ⟨hv,hm,hmax⟩
          have hvk : v.val < k := by
            by_contra hh
            have he : v = ⟨k,hkm⟩ := Fin.ext (show v.val = k by omega)
            exact hx (by simpa only [he] using hm)
          refine ⟨hvk,hm,?_⟩
          intro w hw hwm
          exact hmax w (by omega) hwm

theorem representative_mem (d : Data n m) (hd : Valid d) (v : Fin m) :
    representative d hd v ∈ d.S v := Finset.min'_mem _ _

/-- The actual pointer result is exactly the nearest strict-set ancestor. -/
theorem parent_iff_next (d : Data n m) (hd : Valid d) (hs : Sorted d) (u v : Fin m) :
    parent d hd u = some v ↔ next d u v := by
  rw [parent,lastSeen_spec d _ v u.val (Nat.le_of_lt u.isLt)]
  have hu := representative_mem d hd u
  constructor
  · rintro ⟨hvu,hv,hmax⟩
    refine ⟨shared_index_strict d hd hs hu hv hvu,?_⟩
    intro w huw hwv
    have hwu := strict_index d hd hs huw
    have hvw := strict_index d hd hs hwv
    have hwm := huw.2 hu
    have hle := hmax w hwu hwm
    omega
  · intro h
    have hvu := strict_index d hd hs h.1
    refine ⟨hvu,h.1.2 hu,?_⟩
    intro w hwu hwm
    by_contra hh
    have hvw : v.val < w.val := by omega
    have huw := shared_index_strict d hd hs hu hwm hwu
    have hwv := shared_index_strict d hd hs hwm (h.1.2 hu) hvw
    exact h.2 w huw hwv

/-- Any strict taxon at a vertex gives exactly the same pointer value. -/
theorem representative_independent (d : Data n m) (hd : Valid d) (hs : Sorted d)
    (u : Fin m) (x : Fin n) (hx : x ∈ d.S u) :
    lastSeen d x u.val = parent d hd u := by
  have he : ∀ v, lastSeen d x u.val = some v ↔ parent d hd u = some v := by
    intro v
    rw [lastSeen_spec d x v u.val (Nat.le_of_lt u.isLt),parent_iff_next d hd hs]
    constructor
    · rintro ⟨hvu,hv,hmax⟩
      refine ⟨shared_index_strict d hd hs hx hv hvu,?_⟩
      intro w huw hwv
      have hwu := strict_index d hd hs huw
      have hvw := strict_index d hd hs hwv
      have hle := hmax w hwu (huw.2 hx)
      omega
    · intro h
      refine ⟨strict_index d hd hs h.1,h.1.2 hx,?_⟩
      intro w hwu hwm
      by_contra hh
      have hvw : v.val < w.val := by omega
      exact h.2 w (shared_index_strict d hd hs hx hwm hwu)
        (shared_index_strict d hd hs hwm (h.1.2 hx) hvw)
  cases hl : lastSeen d x u.val with
  | none =>
      cases hp : parent d hd u with
      | none => rfl
      | some v =>
          have hbad := (he v).2 hp
          rw [hl] at hbad
          cases hbad
  | some v => exact ((he v).1 hl).symm

theorem marked_iff_nonminimal (d : Data n m) (hd : Valid d) (hs : Sorted d)
    (q : Fin m) (hq : (d.H q).Nonempty) :
    marked d hd q ↔ ∃ p, d.H p = d.H q ∧ strictBelow d p q := by
  classical
  constructor
  · rintro ⟨p,hp,hh,hpar⟩
    exact ⟨p,hh,((parent_iff_next d hd hs p q).1 hpar).1⟩
  · intro he
    let choices : Finset (Fin m) := Finset.univ.filter fun p =>
      d.H p = d.H q ∧ strictBelow d p q
    have hn : choices.Nonempty := by
      obtain ⟨p,hp⟩ := he
      exact ⟨p,by simp only [choices,Finset.mem_filter,Finset.mem_univ,true_and]; exact hp⟩
    let p := choices.min' hn
    have hpM : p ∈ choices := Finset.min'_mem _ _
    have hp : d.H p = d.H q ∧ strictBelow d p q := (Finset.mem_filter.1 hpM).2
    refine ⟨p,by simpa only [hp.1] using hq,hp.1,?_⟩
    apply (parent_iff_next d hd hs p q).2
    refine ⟨hp.2,?_⟩
    intro r hpr hrq
    have hrH : d.H r = d.H q :=
      fibre_interval d hd hp.1 (by simpa only [hp.1] using hq) hpr.1 hrq.1
    have hrM : r ∈ choices := by
      simp only [choices,Finset.mem_filter,Finset.mem_univ,true_and]
      exact ⟨hrH,hrq⟩
    have hle : p ≤ r := Finset.min'_le choices r hrM
    have hidx := strict_index d hd hs hpr
    have hval : p.val ≤ r.val := hle
    omega

theorem unmarked_iff_minimal (d : Data n m) (hd : Valid d) (hs : Sorted d)
    (q : Fin m) (hq : (d.H q).Nonempty) :
    ¬ marked d hd q ↔ fibreMinimal d q := by
  rw [marked_iff_nonminimal d hd hs q hq]
  simp only [fibreMinimal,not_exists,not_and]
  constructor
  · intro h; exact ⟨hq,h⟩
  · intro h; exact h.2

theorem minima_spec (d : Data n m) (hd : Valid d) (hs : Sorted d) (h p : Fin m) :
    p ∈ minima d hd h ↔ d.H h = ∅ ∧ d.H p = d.S h ∧ fibreMinimal d p := by
  classical
  simp only [minima,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨hh,hp,hn,hm⟩
    exact ⟨hh,hp,(unmarked_iff_minimal d hd hs p hn).1 hm⟩
  · rintro ⟨hh,hp,hm⟩
    exact ⟨hh,hp,hm.1,(unmarked_iff_minimal d hd hs p hm.1).2 hm⟩

theorem head_iff_minima_nonempty (d : Data n m) (hd : Valid d) (hs : Sorted d)
    (h : Fin m) : isHead d h ↔ (minima d hd h).Nonempty := by
  classical
  constructor
  · rintro ⟨hh,⟨p,hp⟩⟩
    let fibre : Finset (Fin m) := Finset.univ.filter fun q => d.H q = d.S h
    have hn : fibre.Nonempty := ⟨p,by simp [fibre,hp]⟩
    let q := fibre.max' hn
    have hqM : q ∈ fibre := Finset.max'_mem _ _
    have hq : d.H q = d.S h := (Finset.mem_filter.1 hqM).2
    refine ⟨q,(minima_spec d hd hs h q).2 ⟨hh,hq,?_,?_⟩⟩
    · simpa only [hq] using hd.nonempty h
    · intro r hrH hrq
      have hrM : r ∈ fibre := by simp [fibre,hrH,hq]
      have hle : r ≤ q := Finset.le_max' fibre r hrM
      have hidx := strict_index d hd hs hrq
      have hval : r.val ≤ q.val := hle
      omega
  · rintro ⟨p,hp⟩
    obtain ⟨hh,hp,_⟩ := (minima_spec d hd hs h p).1 hp
    exact ⟨hh,p,hp⟩

theorem minima_disjoint (d : Data n m) (hd : Valid d) (hs : Sorted d)
    {h p q : Fin m} (hp : p ∈ minima d hd h) (hq : q ∈ minima d hd h) (hne : p ≠ q) :
    Disjoint (d.S p) (d.S q) := by
  obtain ⟨hh,hpH,hpmin⟩ := (minima_spec d hd hs h p).1 hp
  obtain ⟨_,hqH,hqmin⟩ := (minima_spec d hd hs h q).1 hq
  have hH : d.H p = d.H q := hpH.trans hqH.symm
  rcases pair_cases d hd hne with hpq | hqp | hdj | hdj
  · have hS := below_sameH_strict d hd hpq hH hpmin.1
    exact False.elim (hqmin.2 p hH ⟨hpq,hS.1⟩)
  · have hS := below_sameH_strict d hd hqp hH.symm hqmin.1
    exact False.elim (hpmin.2 q hH.symm ⟨hqp,hS.1⟩)
  · exact Finset.disjoint_left.2 (fun x hx hy =>
      Finset.disjoint_left.1 hdj (S_subset_cluster d p hx) (S_subset_cluster d q hy))
  · exact hdj.1

theorem minima_at_most_two (d : Data n m) (hd : Valid d) (hs : Sorted d) (h : Fin m) :
    (minima d hd h).card ≤ 2 := by
  classical
  by_contra hc
  have hlt : 2 < (minima d hd h).card := by omega
  obtain ⟨p,q,r,hp,hq,hr,hpq,hpr,hqr⟩ := Finset.two_lt_card_iff.1 hlt
  obtain ⟨_,hpH,hpmin⟩ := (minima_spec d hd hs h p).1 hp
  obtain ⟨_,hqH,_⟩ := (minima_spec d hd hs h q).1 hq
  obtain ⟨_,hrH,_⟩ := (minima_spec d hd hs h r).1 hr
  have hpqd := minima_disjoint d hd hs hp hq hpq
  have hprd := minima_disjoint d hd hs hp hr hpr
  have hqrd := minima_disjoint d hd hs hq hr hqr
  apply hd.nc5 p q r hpmin.1 (hpH.trans hqH.symm) (hqH.trans hrH.symm) hpqd
  right
  exact Finset.disjoint_union_left.2 ⟨hprd,hqrd⟩

end QuadraticConsensus
