module

public import HybridBudget.Modules

set_option autoImplicit false

@[expose] public section

namespace HybridBudget

open Finset Relation

variable {V : Type} {E F R S : V → V → Prop} {a b c x y z u v w ρ : V}
    {L : ℕ → V} {X Y : Finset ℕ} {T : Table} {k r : ℕ} {t : Triplet}
variable {m : ℕ} {A : Fin m → Group} {J I : Finset (Fin m)} {i j l : Fin m}
    {p q s : Fin 3} {M : Network}

lemma equal_on_joins (s : Sel E R) (t : Sel E S)
    (h : ∀ ⦃v⦄, Join E v → ∃ x, R x v ∧ S x v) : R = S := by
  funext u v
  apply propext
  by_cases j : Join E v
  · obtain ⟨x,a,b⟩ := h j
    exact ⟨fun e => (s.one a e) ▸ b,fun e => (t.one b e) ▸ a⟩
  exact sel_agree s t j

lemma three_choices [Fintype V] (g : Frame E ρ)
    (s : Sel E S) (r : Sel E R) (f : Sel E F)
    (sr : S ≠ R) (sf : S ≠ F) (rf : R ≠ F) : 2 ≤ mass E := by
  by_contra small
  have one : One (Join E) := one_iff.mpr (show (joins E).card ≤ 1 from Nat.le_of_lt_succ (not_le.mp small))
  have ex : ∃ v, Join E v := by
    by_contra! no
    exact sr (equal_on_joins s r (fun _ j => (no _ j).elim))
  obtain ⟨v,j⟩ := ex
  obtain ⟨u,_,p,_⟩ := fail_one j
  obtain ⟨a,e⟩ := s.enter (show E u v from p)
  obtain ⟨b,d⟩ := r.enter (show E u v from p)
  obtain ⟨c,h⟩ := f.enter (show E u v from p)
  have ab : a ≠ b := by
    rintro rfl
    exact sr (equal_on_joins s r (fun _ q => ⟨a,one j q ▸ e,one j q ▸ d⟩))
  rcases g.pin v (s.sub e) (r.sub d) (f.sub h) ab with rfl|rfl
  · exact sf (equal_on_joins s f (fun _ q => ⟨c,one j q ▸ e,one j q ▸ h⟩))
  exact rf (equal_on_joins r f (fun _ q => ⟨c,one j q ▸ d,one j q ▸ h⟩))

lemma Required.at_least_two [Fintype V] (h : Required E L A J) (g : Frame E ρ)
    (p : J.Nonempty) : 2 ≤ mass E := by
  obtain ⟨i,hi⟩ := p
  obtain ⟨S,s,a⟩ := h.internal (p:=0) (q:=1) (s:=2) hi (by decide) (by decide) (by decide)
  obtain ⟨R,r,b⟩ := h.internal (p:=0) (q:=2) (s:=1) hi (by decide) (by decide) (by decide)
  obtain ⟨F,f,c⟩ := h.internal (p:=1) (q:=2) (s:=0) hi (by decide) (by decide) (by decide)
  exact three_choices g s r f (by rintro rfl;exact conflict s a b)
    (by rintro rfl;exact conflict s a.swap c)
    (by rintro rfl;exact conflict r b.swap c.swap)

lemma bottom_join [Fintype V] (d : Free E) (p : 0 < mass E) :
    ∃ z, Join E z ∧ Closed E z ∧ ∀ ⦃v⦄, Interior E z v → ¬ Join E v := by
  obtain ⟨z,hz,high⟩ := exists_max_image (joins E) (depth E) (card_pos.mp p)
  have none : ∀ ⦃v⦄, Interior E z v → ¬ Join E v := by
    rintro v ⟨q,ne⟩ j
    rcases q.cases_tail with eq|⟨a,path,e⟩
    · exact ne eq
    exact (lt_of_le_of_lt (depth_le d path) (depth_inc d e)).not_ge
      (high v (mem_joins.mpr j))
  refine ⟨z,mem_joins.mp hz,?_,none⟩
  intro u v e q ne
  have one : One (Inp E v) := not_not.mp (none ⟨q,ne⟩)
  rcases q.cases_tail with eq|⟨a,path,t⟩
  · exact (ne eq).elim
  exact (one t e) ▸ path

lemma Required.empty_or_one [Fintype V] (h : Required E L A J) (g : Frame E ρ)
    (p : J.Nonempty) (d : Closed E z) (low : ∀ ⦃u⦄, Interior E z u → ¬ Join E u) :
    ∃ i ∈ J, ∀ j ∈ J, j ≠ i → ∀ a, ¬ Path E z (L (A j a)) := by
  have miss (i) (hi : i ∈ J) : ¬ Contained E L z (A i) := by
    intro full
    obtain ⟨S,s,a⟩ := h.internal (p:=0) (q:=1) (s:=2) hi (by decide) (by decide) (by decide)
    obtain ⟨R,r,b⟩ := h.internal (p:=0) (q:=2) (s:=1) hi (by decide) (by decide) (by decide)
    exact conflict r (d.transfer_inside g s r (full 0) (full 2)
      (fun _ _ t => sel_agree s r (low t)) a) b
  by_cases ex : ∃ i ∈ J, ∃ a, Path E z (L (A i a))
  · obtain ⟨i,hi,a,v⟩ := ex
    exact ⟨i,hi,fun j hj ji b q => miss j hj (h.single_hit g d hj hi ji q v)⟩
  obtain ⟨i,hi⟩ := p
  exact ⟨i,hi,fun j hj _ a r => ex ⟨j,hj,a,r⟩⟩

lemma avoid_path (f : Part S E)
    (agree : ∀ ⦃a b⦄, ¬ Path E z b → (S a b ↔ R a b))
    (stop : ¬ Path E z v) (p : Path S u v) : Path R u v := by
  induction p with
  | refl => exact .refl
  | tail _ e ih => exact .tail (ih (fun h => stop (.tail h (f e)))) ((agree stop).mp e)

lemma off_cone (r : Sel E R) (a : ¬ Path E z (L t.left)) (b : ¬ Path E z (L t.right))
    (c : ¬ Path E z (L t.out)) (h : Seen E L t) :
    Seen (Fixed E R (fun w => ¬ Path E z w)) L t := by
  obtain ⟨S,s,x,i,j,k⟩ := h
  let P := fun w => ¬ Path E z w
  have agree : ∀ ⦃u v⦄, ¬ Path E z v → (S u v ↔ Mix R S P u v) :=
    fun _ _ q => (mixed_in (P:=P) q).symm
  exact ⟨_,r.fixed s P,x,avoid_path s.sub agree a i,avoid_path s.sub agree b j,
    fun p => k (avoid_path (r.compose s P).sub (fun _ _ d => (agree d).symm) c p)⟩

lemma Required.total [Fintype V] (h : Required E L A J) (g : Real E ρ L X)
    (p : J.Nonempty) : J.card + 1 ≤ mass E := by
  induction eq : mass E using Nat.strong_induction_on generalizing E J with
  | ind n ih =>
    have two := h.at_least_two g.toFrame p
    by_cases small : J.card ≤ 1
    · omega
    obtain ⟨z,j,d,low⟩ := bottom_join g.dag (show 0 < mass E by omega)
    obtain ⟨i,hi,no⟩ := h.empty_or_one g.toFrame p d low
    obtain ⟨R,s⟩ := exists_sel E
    let P := fun w => ¬ Path E z w
    have next : Required (Fixed E R P) L A (J.erase i) := by
      have out (v) (e : v ∈ J.erase i) := no v (mem_erase.mp e).2 (mem_erase.mp e).1
      refine ⟨?_,?_⟩
      · intro u hu a b c ab ac bc
        exact off_cone s (out u hu a) (out u hu b) (out u hu c)
          (h.internal (mem_erase.mp hu).2 ab ac bc)
      intro u v hu hv uv a b ab c
      exact off_cone s (out u hu a) (out u hu b) (out v hv c)
        (h.cross (mem_erase.mp hu).2 (mem_erase.mp hv).2 uv ab c)
    have size := card_erase_add_one hi
    have lt := (smaller s P j (fun t => t .refl)).trans_eq eq
    have bound := ih _ lt next (g.fixed s P) (card_pos.mp (by omega)) rfl
    omega

theorem moduleTotalLower {m k r : ℕ} {X : Finset ℕ} {T : Table} {A : Fin m → Group}
    (hA : Modules X T A) (h : Feasible X T k r) :
    m + 1 ≤ r := by
  obtain ⟨N,L,g,p,_,q,_⟩ := to_raw h
  have hn : (univ : Finset (Fin m)).Nonempty := ⟨⟨0,hA.2.1⟩,mem_univ _⟩
  simpa using ((hA.required p).total g hn).trans q

lemma Required.scaled [Fintype V] (h : Required E L A J) (g : Real E ρ L X)
    (cap : Cap E k) : (J.Nonempty → 2 ≤ k) ∧ k * J.card ≤ (k-1) * mass E := by
  classical
  induction eq : mass E using Nat.strong_induction_on generalizing E J with
  | ind n ih =>
    by_cases nj : J.Nonempty
    · by_cases low : mass E ≤ k
      · have a := card_pos.mpr nj
        have b := h.total g nj
        have c := Nat.mul_le_mul_left k b
        rw [Nat.mul_add,Nat.mul_one,eq] at c
        rw [Nat.sub_mul,Nat.one_mul]
        exact ⟨fun _ => by omega,by omega⟩
      obtain ⟨z,d,⟨a,ja,ain⟩,b,jb,bout⟩ := separating_cut g.toFrame cap (lt_of_not_ge low)
      obtain ⟨R,s⟩ := exists_sel E
      let P := fun i => Contained E L z (A i)
      let I := Interior E z
      let O := fun v => ¬ I v
      have sl := (smaller s I jb bout).trans_eq eq
      have sr := (smaller s O ja (not_not.mpr ain)).trans_eq eq
      have left := h.inside g.toFrame d.1 s (filter_subset P J)
        (fun _ e => (mem_filter.mp e).2)
      have right := h.outside g.toFrame d.1 s (filter_subset (fun i => ¬ P i) J)
        (fun _ e => (mem_filter.mp e).2)
      obtain ⟨l,u⟩ := ih _ sl left (g.fixed s I) (cap.sub (fixed_sub _ _)) rfl
      obtain ⟨r,v⟩ := ih _ sr right (g.fixed s O) (cap.sub (fixed_sub _ _)) rfl
      constructor
      · intro _
        obtain ⟨i,e⟩ := nj
        by_cases y : P i
        · exact l ⟨i,mem_filter.mpr ⟨e,y⟩⟩
        exact r ⟨i,mem_filter.mpr ⟨e,y⟩⟩
      rw [← eq,← mass_split s I,← card_filter_add_card_filter_not (s:=J) P,
        Nat.mul_add,Nat.mul_add]
      exact Nat.add_le_add u v
    simp [not_nonempty_iff_eq_empty.mp nj]

lemma unscale {m k r : ℕ} (hk : 2 ≤ k) (h : k * m ≤ (k-1) * r) :
    m + ceilDiv m (k-1) ≤ r := by
  have le : m ≤ r := by
    have q := h.trans (Nat.mul_le_mul_right r (Nat.sub_le k 1))
    exact Nat.le_of_mul_le_mul_left q (by omega)
  have q : m ≤ (r-m) * (k-1) := by
    rw [Nat.mul_comm,Nat.mul_sub]
    have eq : (k-1) * m = k*m-m := by rw [Nat.sub_mul,Nat.one_mul]
    have high := Nat.le_mul_of_pos_left m (show 0 < k by omega)
    omega
  apply Nat.add_le_of_le_sub' le
  exact (Nat.div_le_iff_le_mul (show 0 < k-1 by omega)).mpr (by omega)

theorem moduleCapLower {m k r : ℕ} {X : Finset ℕ} {T : Table} {A : Fin m → Group}
    (hA : Modules X T A) (h : Feasible X T k r) :
    2 ≤ k ∧ m + ceilDiv m (k - 1) ≤ r := by
  obtain ⟨N,L,g,p,c,q,_⟩ := to_raw h
  obtain ⟨a,b⟩ := (hA.required p).scaled g c
  have hk := a ⟨⟨0,hA.2.1⟩,mem_univ _⟩
  exact ⟨hk,unscale hk (by simpa using b.trans (Nat.mul_le_mul_left _ q))⟩

end HybridBudget
