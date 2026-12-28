import QuintetWords

namespace QuartetSoundness.Cyclic
open Finset
set_option autoImplicit false

def cyclic {n : ℕ} (q : Four n) : Fin 3 :=
  if q.a.val/3 < q.b.val/3 ∧ q.b.val/3 = q.c.val/3 ∧ q.c.val/3 < q.d.val/3 ∧
    q.b.val%3 = 0 ∧ q.c.val%3 = 2 then 1 else 0

def central {n : ℕ} (z : Five n) : Prop :=
  z.a.val/3 < z.b.val/3 ∧ z.b.val/3 = z.c.val/3 ∧ z.c.val/3 = z.d.val/3 ∧ z.d.val/3 < z.e.val/3

/-- A bad quintet consists of a complete three-taxon block and one taxon on
each side. The proof examines the five possible adjacent comparisons. -/
theorem cyclic_bad_iff {n : ℕ} (z : Five n) :
    restriction cyclic z ∉ words ↔ central z := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩,⟨d,hd⟩,⟨e,he⟩,ab,bc,cd,de⟩ := z
  change a < b at ab
  change b < c at bc
  change c < d at cd
  change d < e at de
  simp only [restriction, cyclic, d0,d1,d2,d3,d4, central]
  split_ifs <;> first | (exfalso; omega) | (norm_num [words]; omega)

theorem cycle_forbidden (x y : Fin 3) : (x,0,1,0,y) ∉ words := by
  fin_cases x <;> fin_cases y <;> decide


@[ext] structure Triple (t : ℕ) where
  i : Fin t
  j : Fin t
  k : Fin t
  ij : i < j
  jk : j < k
  deriving DecidableEq, Fintype

abbrev Gadget (t : ℕ) := Triple t × Fin 3 × Fin 3

def taxon {t : ℕ} (i : Fin t) (r : Fin 3) : Fin (3*t) :=
  ⟨3*i.val + r.val,by have := i.isLt; have := r.isLt; omega⟩
def block {t : ℕ} (x : Fin (3*t)) : Fin t := ⟨x.val/3,by have := x.isLt; omega⟩
def pos {t : ℕ} (x : Fin (3*t)) : Fin 3 := ⟨x.val%3,Nat.mod_lt _ (by decide)⟩
@[simp] theorem block_taxon {t : ℕ} (i : Fin t) (r : Fin 3) : block (taxon i r) = i := by
  apply Fin.ext; change (3*i.val+r.val)/3 = i.val; have := r.isLt; omega
@[simp] theorem pos_taxon {t : ℕ} (i : Fin t) (r : Fin 3) : pos (taxon i r) = r := by
  apply Fin.ext; change (3*i.val+r.val)%3 = r.val; have := r.isLt; omega
@[simp] theorem taxon_block_pos {t : ℕ} (x : Fin (3*t)) : taxon (block x) (pos x) = x := by
  apply Fin.ext; change 3*(x.val/3)+x.val%3 = x.val; omega

theorem taxon_lt {t : ℕ} {i j : Fin t} (r s : Fin 3) (h : i<j) : taxon i r < taxon j s := by
  change i.val < j.val at h; change 3*i.val+r.val < 3*j.val+s.val
  have := r.isLt; omega
theorem taxon_within_lt {t : ℕ} (i : Fin t) {r s : Fin 3} (h : r<s) : taxon i r < taxon i s := by
  change 3*i.val+r.val < 3*i.val+s.val; exact Nat.add_lt_add_left h _

def gadgetFour {t : ℕ} (g : Gadget t) (r s : Fin 3) (h : r<s) : Four (3*t) :=
  ⟨taxon g.1.i g.2.1, taxon g.1.j r, taxon g.1.j s, taxon g.1.k g.2.2,
    taxon_lt _ _ g.1.ij, taxon_within_lt _ h, taxon_lt _ _ g.1.jk⟩
def gadgetFive {t : ℕ} (g : Gadget t) : Five (3*t) :=
  ⟨taxon g.1.i g.2.1, taxon g.1.j 0, taxon g.1.j 1, taxon g.1.j 2, taxon g.1.k g.2.2,
    taxon_lt _ _ g.1.ij, taxon_within_lt _ (by decide),taxon_within_lt _ (by decide),taxon_lt _ _ g.1.jk⟩

theorem gadgetFour_color {t : ℕ} (g : Gadget t) (r s : Fin 3) (h : r<s) :
    cyclic (gadgetFour g r s h) = if r=0 ∧ s=2 then 1 else 0 := by
  change (if (block (taxon _ _)).val < (block (taxon _ _)).val ∧
      (block (taxon _ _)).val = (block (taxon _ _)).val ∧
      (block (taxon _ _)).val < (block (taxon _ _)).val ∧
      (pos (taxon _ _)).val = 0 ∧ (pos (taxon _ _)).val = 2 then _ else _) = _
  simp only [block_taxon,pos_taxon, show g.1.i.val < g.1.j.val from g.1.ij,
    show g.1.j.val < g.1.k.val from g.1.jk, true_and]
  fin_cases r <;> fin_cases s <;> decide

theorem gadgetFive_central {t : ℕ} (g : Gadget t) : central (gadgetFive g) := by
  change (block (taxon _ _)).val < (block (taxon _ _)).val ∧
    (block (taxon _ _)).val = (block (taxon _ _)).val ∧
    (block (taxon _ _)).val = (block (taxon _ _)).val ∧
    (block (taxon _ _)).val < (block (taxon _ _)).val
  simp only [block_taxon, true_and]
  exact ⟨g.1.ij,g.1.jk⟩

/-- The two anchor leaves and the middle block uniquely identify the witness. -/
def owner {t : ℕ} (a b d : Fin (3*t)) (h : block a < block b ∧ block b < block d) : Gadget t :=
  (⟨block a, block b, block d, h.1,h.2⟩,pos a,pos d)

theorem owner_gadget {t : ℕ} (g : Gadget t) (r : Fin 3) (h) :
    owner (taxon g.1.i g.2.1) (taxon g.1.j r) (taxon g.1.k g.2.2) h = g := by
  rcases g with ⟨⟨i,j,k,ij,jk⟩,l,s⟩
  simp [owner]

def AnchorPair {t : ℕ} (g : Gadget t) (q : Four (3*t)) : Prop :=
  q.a = taxon g.1.i g.2.1 ∧ block q.b = g.1.j ∧ q.d = taxon g.1.k g.2.2

theorem anchor_gadgetFour {t : ℕ} (g : Gadget t) (r s : Fin 3) (h : r<s) :
    AnchorPair g (gadgetFour g r s h) := by simp [AnchorPair,gadgetFour]

theorem anchor_unique {t : ℕ} {g g' : Gadget t} {q : Four (3*t)}
    (h : AnchorPair g q) (h' : AnchorPair g' q) : g = g' := by
  rcases g with ⟨⟨i,j,k,ij,jk⟩,l,r⟩
  rcases g' with ⟨⟨i',j',k',ij',jk'⟩,l',r'⟩
  obtain ⟨a,b,d⟩ := h
  obtain ⟨a',b',d'⟩ := h'
  have hi := congrArg block (a.symm.trans a')
  have hk := congrArg block (d.symm.trans d')
  have hl := congrArg pos (a.symm.trans a')
  have hr := congrArg pos (d.symm.trans d')
  simp only [block_taxon,pos_taxon] at hi hk hl hr
  have hj := b.symm.trans b'
  congr

abbrev Errors {n : ℕ} (Q R : System n) := {q : Four n // Q q ≠ R q}
abbrev Bad {n : ℕ} (Q : System n) := {z : Five n // restriction Q z ∉ words}

theorem differing_pair {t : ℕ} (g : Gadget t) (R : System (3*t)) (hR : TreeLike R) :
    ∃ q : Errors cyclic R, AnchorPair g q.val := by
  by_contra! hn
  have eqn (r s : Fin 3) (h : r<s) : cyclic (gadgetFour g r s h) = R (gadgetFour g r s h) := by
    by_contra hh
    exact hn ⟨_,hh⟩ (anchor_gadgetFour g r s h)
  have h12 := (eqn 1 2 (by decide)).symm
  have h02 := (eqn 0 2 (by decide)).symm
  have h01 := (eqn 0 1 (by decide)).symm
  simp [gadgetFour_color] at h12 h02 h01
  have hz := hR (gadgetFive g)
  change (R _,R (gadgetFour g 1 2 (by decide)),R (gadgetFour g 0 2 (by decide)),
    R (gadgetFour g 0 1 (by decide)),R _) ∈ words at hz
  rw [h12,h02,h01] at hz
  exact cycle_forbidden _ _ hz

theorem gadget_distance_lower {t : ℕ} (R : System (3*t)) (hR : TreeLike R) :
    Nat.card (Gadget t) ≤ Nat.card (Errors cyclic R) := by
  classical
  choose f hf using fun (g : Gadget t) => differing_pair g R hR
  apply Nat.card_le_card_of_injective f
  intro g g' he
  exact anchor_unique (q := (f g').val) (he ▸ hf g) (hf g')


def gadgetError {t : ℕ} (g : Gadget t) : Errors cyclic (ordered (3*t)) :=
  ⟨gadgetFour g 0 2 (by decide), by simp [ordered,gadgetFour_color]⟩

theorem errors_exact (t : ℕ) : Nat.card (Errors cyclic (ordered (3*t))) = Nat.card (Gadget t) := by
  apply (Nat.card_congr (Equiv.ofBijective gadgetError ⟨?_,?_⟩)).symm
  · intro g g' he
    exact anchor_unique (q := (gadgetError g').val)
      (he ▸ anchor_gadgetFour g 0 2 (by decide)) (anchor_gadgetFour g' 0 2 (by decide))
  · rintro ⟨q,hq⟩
    have hc : block q.a < block q.b ∧ block q.b = block q.c ∧ block q.c < block q.d ∧
        pos q.b = 0 ∧ pos q.c = 2 := by
      simp only [ordered,cyclic,ne_eq,ite_eq_right_iff,one_ne_zero,imp_false,not_not] at hq
      exact ⟨hq.1, Fin.ext hq.2.1,hq.2.2.1, Fin.ext hq.2.2.2.1,Fin.ext hq.2.2.2.2⟩
    obtain ⟨hab,hbc,hcd,h0,h2⟩ := hc
    refine ⟨owner q.a q.b q.d ⟨hab,hbc ▸ hcd⟩,Subtype.ext ?_⟩
    apply Four.ext
    · exact taxon_block_pos _
    · change taxon (block q.b) 0 = q.b
      rw [← h0,taxon_block_pos]
    · change taxon (block q.b) 2 = q.c
      rw [hbc,← h2,taxon_block_pos]
    · exact taxon_block_pos _

def gadgetBad {t : ℕ} (g : Gadget t) : Bad (cyclic (n := 3*t)) :=
  ⟨gadgetFive g, (cyclic_bad_iff _).mpr (gadgetFive_central g)⟩

theorem bad_exact (t : ℕ) : Nat.card (Bad (cyclic (n := 3*t))) = Nat.card (Gadget t) := by
  apply (Nat.card_congr (Equiv.ofBijective gadgetBad ⟨?_,?_⟩)).symm
  · intro g g' he
    have hh : gadgetFour g 0 2 (by decide) = gadgetFour g' 0 2 (by decide) :=
      congrArg (fun z : Bad (cyclic (n := 3*t)) => d2 z.val) he
    exact anchor_unique (q := gadgetFour g' 0 2 (by decide))
      (hh ▸ anchor_gadgetFour g 0 2 (by decide)) (anchor_gadgetFour g' 0 2 (by decide))
  · rintro ⟨z,hz⟩
    obtain ⟨ha,hb,hc,hd⟩ := (cyclic_bad_iff z).mp hz
    have ord1 : z.b.val < z.c.val := z.bc
    have ord2 : z.c.val < z.d.val := z.cd
    have hp0 : pos z.b = 0 := Fin.ext (by change z.b.val%3 = 0; omega)
    have hp1 : pos z.c = 1 := Fin.ext (by change z.c.val%3 = 1; omega)
    have hp2 : pos z.d = 2 := Fin.ext (by change z.d.val%3 = 2; omega)
    have hb' : block z.b = block z.c := Fin.ext hb
    have hc' : block z.b = block z.d := Fin.ext (hb.trans hc)
    refine ⟨owner z.a z.b z.e ⟨ha,by change z.b.val/3 < z.e.val/3; omega⟩, Subtype.ext ?_⟩
    apply Five.ext
    · exact taxon_block_pos _
    · change taxon (block z.b) 0 = z.b
      rw [← hp0,taxon_block_pos]
    · change taxon (block z.b) 1 = z.c
      rw [hb',← hp1,taxon_block_pos]
    · change taxon (block z.b) 2 = z.d
      rw [hc',← hp2,taxon_block_pos]
    · exact taxon_block_pos _

def tripleMap {t : ℕ} (x : Triple t) : Fin 3 → Fin t := ![x.i,x.j,x.k]
theorem triple_strict {t : ℕ} (x : Triple t) : StrictMono (tripleMap x) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i
  · exact x.ij
  · exact x.jk

def tripleEquiv (t : ℕ) : Triple t ≃ {s : Finset (Fin t) // s.card=3} where
  toFun x := ⟨univ.image (tripleMap x), by
    rw [Finset.card_image_of_injective _ (triple_strict x).injective]; simp⟩
  invFun s := let e := s.val.orderEmbOfFin s.property
              ⟨e 0,e 1,e 2,e.strictMono (by decide),e.strictMono (by decide)⟩
  left_inv x := by
    have h := Finset.orderEmbOfFin_unique
      (s := univ.image (tripleMap x))
      (show (univ.image (tripleMap x)).card = 3 by
        rw [Finset.card_image_of_injective _ (triple_strict x).injective]; simp)
      (f := tripleMap x) (fun j => mem_image.mpr ⟨j,mem_univ _,rfl⟩) (triple_strict x)
    apply Triple.ext
    · exact congrFun h.symm 0
    · exact congrFun h.symm 1
    · exact congrFun h.symm 2
  right_inv s := by
    apply Subtype.ext
    have hh : tripleMap (⟨s.val.orderEmbOfFin s.property 0, s.val.orderEmbOfFin s.property 1,
       s.val.orderEmbOfFin s.property 2,(s.val.orderEmbOfFin s.property).strictMono (by decide),
       (s.val.orderEmbOfFin s.property).strictMono (by decide)⟩ : Triple t)
       = (s.val.orderEmbOfFin s.property : Fin 3 → Fin t) := by
      funext i; fin_cases i <;> rfl
    change Finset.image (tripleMap _) univ = s.val
    rw [hh]
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨j,-,rfl⟩ := mem_image.mp hx
      exact s.val.orderEmbOfFin_mem s.property j
    · rw [card_image_of_injective _ (s.val.orderEmbOfFin s.property).injective,s.property]
      simp

theorem gadget_card (t : ℕ) : Nat.card (Gadget t) = 9 * t.choose 3 := by
  have H := Fintype.card_congr (tripleEquiv t)
  rw [Fintype.card_finset_len, Fintype.card_fin] at H
  simp [Nat.card_eq_fintype_card,Gadget,H]
  omega

theorem cyclic_family (t : ℕ) :
    Nat.card (Bad (cyclic (n := 3*t))) = 9 * t.choose 3 ∧
    Nat.card (Errors cyclic (ordered (3*t))) = 9 * t.choose 3 ∧
    TreeLike (ordered (3*t)) ∧
    ∀ R : System (3*t), TreeLike R → 9 * t.choose 3 ≤ Nat.card (Errors cyclic R) := by
  refine ⟨(bad_exact t).trans (gadget_card t), (errors_exact t).trans (gadget_card t),
    ordered_treeLike _,fun R hR => ?_⟩
  rw [← gadget_card]
  exact gadget_distance_lower R hR

end QuartetSoundness.Cyclic
