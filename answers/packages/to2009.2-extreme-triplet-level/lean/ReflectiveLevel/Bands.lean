module

public import ReflectiveLevel.Probes

set_option autoImplicit false

@[expose] public section

namespace ReflectiveLevel

open Finset Relation

variable {X : Type} {T : Profile X} {i j l x y z a b c u v : X} {k : ℕ}
variable {V : Type} {E S : V → V → Prop} {L p : X → V} {ρ : V} {s : ℕ} {N : Network X s}

noncomputable def front (T : Profile X) (A : Finset X) (i : X) : Finset (X × X) := by
  classical
  exact (A ×ˢ A).filter (fun q => T i q.1 q.2)

noncomputable def back (T : Profile X) (A : Finset X) (i : X) : Finset (X × X) := by
  classical
  exact (A ×ˢ A).filter (fun q => ¬ T q.1 q.2 i)

noncomputable def score (T : Profile X) (A : Finset X) (i : X) :=
  (front T A i).card + (back T A i).card

lemma score_bound (T : Profile X) (A : Finset X) (i : X) : score T A i ≤ 2 * A.card ^ 2 := by
  classical
  have p : (front T A i).card ≤ (A ×ˢ A).card := card_filter_le _ _
  have q : (back T A i).card ≤ (A ×ˢ A).card := card_filter_le _ _
  rw [card_product] at p q
  rw [pow_two]
  unfold score
  omega

lemma score_mono {A : Finset X} (h : Reflective T) (ij : Above T i j) (ni : i ∉ A) (nj : j ∉ A) :
    score T A i ≤ score T A j ∧ (score T A i = score T A j →
      ∀ a ∈ A, ∀ b ∈ A, SameMask T i j a b) := by
  classical
  have p : front T A i ⊆ front T A j := by
    intro t e
    obtain ⟨z,d⟩ := mem_filter.mp e
    obtain ⟨a,b⟩ := mem_product.mp z
    exact mem_filter.mpr ⟨z,Above.monotone h ij (fun u => nj (u ▸ a)) (fun u => nj (u ▸ b)) d⟩
  have q : back T A i ⊆ back T A j := by
    intro t e
    obtain ⟨z,d⟩ := mem_filter.mp e
    obtain ⟨a,b⟩ := mem_product.mp z
    exact mem_filter.mpr ⟨z,fun m =>
      d (Above.reverse h ij (fun u => ni (u ▸ a)) (fun u => ni (u ▸ b)) m)⟩
  have f := card_le_card p
  have g := card_le_card q
  refine ⟨Nat.add_le_add f g,?_⟩
  intro eq a aA b bA
  unfold score at eq
  have front_eq := eq_of_subset_of_card_le p (by omega)
  have back_eq := eq_of_subset_of_card_le q (by omega)
  have x := congrArg (fun U => (a,b) ∈ U) front_eq
  have y := congrArg (fun U => (b,a) ∈ U) front_eq
  have z := congrArg (fun U => (a,b) ∈ U) back_eq
  simp only [front,back,mem_filter,mem_product,aA,bA,true_and,eq_iff_iff,not_iff_not] at x y z
  exact ⟨x,y,z⟩

namespace Stems
variable [Fintype V] [Fintype X] (g : Stems E ρ L p)
include g

noncomputable def band (T : Profile X) (i : X) : ℕ := by
  classical
  exact if i = g.last i then 0 else score T (g.probes i) i + 1

lemma band_bound (T : Profile X) (i : X) (small : (region (First E p)).card ≤ sides k) :
    g.band T i < 2 * sides k ^ 2 + 2 := by
  have q := (score_bound T (g.probes i) i).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left ((g.probe_count i).trans small) _))
  unfold band
  split <;> omega

lemma equal_score (e : Chain E p i j) (ne : i ≠ j) (same : g.band T i = g.band T j) :
    i ∉ g.probes i ∧ j ∉ g.probes i ∧ score T (g.probes i) i = score T (g.probes i) j := by
  have n : i ≠ g.last i := by
    intro h
    have f : Chain E p (g.last i) j := h ▸ e
    exact ne (h.trans (g.last_end _ _ f).symm)
  unfold band at same
  rw [ite_eq_right n,← g.probes_same (g.base_eq e)] at same
  by_cases d : j = g.last j
  · rw [ite_eq_left d] at same
    omega
  rw [ite_eq_right d] at same
  exact ⟨g.probes_avoid n,(g.probes_same (g.base_eq e)).symm ▸ g.probes_avoid d,
    Nat.succ.inj same⟩

lemma band_link (h : Reflective T) (sub : Contains T (Shown E L))
    (e : Chain E p i j) (same : g.band T i = g.band T j) : Path (Link T) i j := by
  have lead {x y} (t : Chain E p x y) : Above T x y := fun _ d => g.ordered t _ (sub _ _ _ d)
  induction e with
  | refl => exact .refl
  | @tail x y q t ih =>
    have path : Chain E p i y := .tail q t
    have ne : i ≠ y := fun m => dag_edge g.dag t.1 (m ▸ chain_path q)
    have xy : Chain E p x y := .single t
    obtain ⟨ni,ny,s⟩ := g.equal_score path ne same
    have bx := g.probes_same (g.base_eq q)
    have nx : x ∉ g.probes i := bx.symm ▸ g.probes_avoid (g.before_last t)
    have left := (score_mono h (lead q) ni nx).1
    obtain ⟨right,eq⟩ := score_mono h (lead xy) nx ny
    have z : score T (g.probes i) x = score T (g.probes i) y := by omega
    refine .tail (ih ?_) ⟨fun d => dag_ne g.dag t.1 (congrArg p d),lead xy,?_⟩
    · have a : i ≠ g.last i := fun d => ne (d.trans (g.last_end _ _
        (show Chain E p (g.last i) y from d ▸ path)).symm)
      unfold band
      rw [ite_eq_right a,ite_eq_right (g.before_last t),← bx]
      omega
    apply probe_test (A:=g.probes x) h _ (g.covers h.data.2.1 sub t)
    · rw [← bx];exact eq z
    rw [← bx]
    exact fun _ m => ⟨fun a => nx (a ▸ m),fun a => ny (a ▸ m)⟩

end Stems

namespace Stems
variable [Fintype V] [Fintype X] (g : Stems E ρ L p)
include g

omit [Fintype X] in
lemma earliest {A : Finset X} (same : ∀ i ∈ A, ∀ j ∈ A, g.base i = g.base j) (ne : A.Nonempty) :
    ∃ i ∈ A, ∀ j ∈ A, Chain E p i j := by
  obtain ⟨i,hi,m⟩ := exists_min_image A (fun x => depth E (p x)) ne
  refine ⟨i,hi,?_⟩
  intro j hj
  rcases g.line (same _ hi _ hj) with q|q
  · exact q
  rcases q.cases_head with eq|⟨z,t,r⟩
  · rw [eq]
  exact ((g.step_strict t).not_ge ((depth_le g.dag (chain_path r)).trans (m _ hj))).elim

lemma long_run (h : Reflective T) (sub : Contains T (Shown E L))
    (small : (region (First E p)).card ≤ sides k) (large : limit k < Fintype.card X) :
    ∃ x, Run T k x := by
  classical
  let A := (region (First E p)) ×ˢ range (2 * sides k ^ 2 + 2)
  let f := fun i => (g.base i,g.band T i)
  have maps (i : X) (_ : i ∈ univ) : f i ∈ A :=
    mem_product.mpr ⟨mem_region.mpr (g.base_first i),mem_range.mpr (g.band_bound T i small)⟩
  have lt : A.card * (sides k + 1) < (univ : Finset X).card := by
    rw [card_univ]
    apply lt_of_le_of_lt _ large
    dsimp only [A,limit]
    rw [card_product,card_range]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ small)
  obtain ⟨B,_,size,eq⟩ := many_to_one maps _ lt
  have same : ∀ i ∈ B, ∀ j ∈ B, g.base i = g.base j :=
    fun _ a _ b => congrArg Prod.fst (eq _ a _ b)
  have walk {i j} (hi : i ∈ B) (hj : j ∈ B) (t : Chain E p i j) : Path (Link T) i j :=
    g.band_link h sub t (congrArg Prod.snd (eq _ hi _ hj))
  obtain ⟨x,hx,min⟩ := g.earliest same (card_pos.mp (by omega))
  have big : sides k < (B.erase x).card := by rw [card_erase_of_mem hx];omega
  obtain ⟨z,hz,m⟩ := g.earliest (A:=B.erase x)
    (fun _ a _ b => same _ (mem_of_mem_erase a) _ (mem_of_mem_erase b))
    (card_pos.mp (by omega))
  have zb := mem_of_mem_erase hz
  rcases (walk hx zb (min _ zb)).cases_head with e|⟨y,s,t⟩
  · exact ((mem_erase.mp hz).1 e.symm).elim
  refine ⟨x,y,s,B.erase x,big,fun _ hi => t.trans (walk zb (mem_of_mem_erase hi) (m _ hi)),?_⟩
  intro i hi j hj
  have a := mem_of_mem_erase hi
  have b := mem_of_mem_erase hj
  exact (g.line (same _ a _ b)).imp (walk a b) (walk b a)

end Stems

theorem large_run {X : Type} [Fintype X] (T : Profile X) (k : ℕ)
    (h : Reflective T) (cf : CherryFree T) (fit : Budget T k)
    (large : limit k < Fintype.card X) : ∃ x, Run T k x := by
  obtain ⟨s,N,b,c,q⟩ := fit
  have many : 2 ≤ Fintype.card X := by
    have low : 2 ≤ limit k := by
      have u : 2 ≤ sides k := by unfold sides;omega
      have p := Nat.mul_le_mul u (show 1 ≤ 2 * sides k ^ 2 + 2 by omega)
      exact (show 2*1*1 ≤ limit k from Nat.mul_le_mul p (by omega))
    omega
  obtain ⟨p,g⟩ := stems b many cf q
  rw [display_eq b] at q
  exact g.long_run h q (side_count b c g) large

end ReflectiveLevel
