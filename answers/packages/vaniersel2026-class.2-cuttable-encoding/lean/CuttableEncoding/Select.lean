module

public import CuttableEncoding.Tableau

set_option autoImplicit false

@[expose] public section

namespace CuttableEncodingProof

open CuttableEncoding

namespace Tableau

variable {k d M n r t : ℕ}

abbrev Code (k : ℕ) := (Letter k × Letter k) × (Letter k × Letter k)

def budget (k : ℕ) := Fintype.card (Code k)

lemma budget_pos (k : ℕ) : 0 < budget k := Fintype.card_pos

def used (M n r t : ℕ) := r*M ≤ n ∨ (r-1)*M + t < n

lemma used_mono (h : used M n r t) : used M (n+1) r t := by unfold used at *; omega

lemma earlier (hM : 0 < M) (h : used M n r t) :
    r ≤ n/M ∨ (r = n/M + 1 ∧ t < n%M) := by
  rcases h with h|h
  · exact Or.inl ((Nat.le_div_iff_mul_le hM).mpr h)
  have b : r-1 ≤ n/M := (Nat.le_div_iff_mul_le hM).mpr (by omega)
  by_cases e : r-1 = n/M
  · rw [e] at h
    have g := Nat.mod_add_div' n M
    omega
  omega

def survives (M n : ℕ) (p : Table k) (z : Word d k × Word d k) :=
  ∀ r i, r+i < d → used M n r i → row p (extend z.1) r i ≠ row p (extend z.2) r i

noncomputable def leftOver (d M n : ℕ) (p : Table k) :
    Finset (Word d k × Word d k) := by
  classical
  exact Finset.univ.filter (survives M n p)

lemma mem_leftOver {p : Table k} {z : Word d k × Word d k} :
    z ∈ leftOver d M n p ↔ survives M n p z := by simp [leftOver]

def patch (M n : ℕ) (p : Table k) (e : Equiv.Perm (Letter k)) : Table k :=
  fun r i => if r = n/M ∧ i = n%M then e else p r i

lemma prior (p : Table k) (e : Equiv.Perm (Letter k)) (x : Stream k)
    (i : ℕ) (h : r ≤ n/M) : row (patch M n p e) x r i = row p x r i := by
  induction r generalizing i with
  | zero => rfl
  | succ r ih =>
    rw [next_row,next_row,ih i (by omega),ih _ (by omega)]
    simp [patch,show r ≠ n/M by omega]

lemma unchanged (hM : 0 < M) (p : Table k) (e : Equiv.Perm (Letter k)) (x : Stream k)
    (h : used M n r t) : row (patch M n p e) x r t = row p x r t := by
  rcases earlier hM h with h|⟨rfl,ht⟩
  · exact prior _ _ _ _ h
  rw [next_row,next_row,prior _ _ _ _ le_rfl,prior _ _ _ _ le_rfl]
  simp [patch,ht.ne]

lemma shrink (hM : 0 < M) (d : ℕ) (p : Table k) (e : Equiv.Perm (Letter k)) :
    leftOver d M (n+1) (patch M n p e) ⊆ leftOver d M n p := by
  intro z hz
  rw [mem_leftOver] at hz ⊢
  intro r i hi hu
  have ne := hz _ _ hi (used_mono hu)
  rwa [unchanged hM _ _ _ hu,unchanged hM _ _ _ hu] at ne

def code (M n : ℕ) (p : Table k) (z : Word d k × Word d k) : Code k :=
  let cell (x : Word d k) := row p (extend x) (n/M)
  ((cell z.1 (n%M), cell z.1 (n%M+1)),(cell z.2 (n%M),cell z.2 (n%M+1)))

lemma force (a b c d : Letter k) (h : a ≠ c) (g : b ≠ d) :
    ∃ e : Equiv.Perm (Letter k), e a + b = e c + d := by
  have ha : a ≠ a+b-d := by
    intro e
    have h' := congrArg (fun x => x+d) e
    simp only [sub_add_cancel] at h'
    exact g (add_left_cancel h'.symm)
  exact ⟨Equiv.swap c (a+b-d),by
    rw [Equiv.swap_apply_of_ne_of_ne h ha,Equiv.swap_apply_left,sub_add_cancel]⟩

lemma eliminate (hM : 0 < M) (hn : n < M*M) (p : Table k)
    {z : Word (2*M) k × Word (2*M) k} (hz : z ∈ leftOver (2*M) M n p) :
    ∃ e, ∀ z' : Word (2*M) k × Word (2*M) k, code M n p z' = code M n p z →
      z' ∉ leftOver (2*M) M (n+1) (patch M n p e) := by
  have i := Nat.mod_lt n hM
  have r : n/M < M := (Nat.div_lt_iff_lt_mul hM).mpr hn
  have old : ∀ t, used M n (n/M) t := fun _ => Or.inl (Nat.div_mul_le_self _ _)
  have s := mem_leftOver.mp hz
  obtain ⟨e,h⟩ := force _ _ _ _ (s _ (n%M) (by omega) (old _))
    (s _ (n%M+1) (by omega) (old _))
  refine ⟨e,fun z' eq hz' => ?_⟩
  have curr : used M (n+1) (n/M+1) (n%M) := by
    right
    rw [Nat.add_sub_cancel,add_comm,Nat.mod_add_div']
    omega
  apply mem_leftOver.mp hz' _ _ (by omega) curr
  simp only [code,Prod.mk.injEq] at eq
  rw [next_row,next_row,prior _ _ _ _ le_rfl,prior _ _ _ _ le_rfl,
    prior _ _ _ _ le_rfl,prior _ _ _ _ le_rfl,eq.1.1,eq.1.2,eq.2.1,eq.2.2]
  simpa [patch] using h

lemma large_fiber {A B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (f : A → B) (s : Finset A) (hs : 0 < s.card) :
    ∃ a ∈ s, s.card ≤ Fintype.card B * (s.filter (fun b => f b = f a)).card := by
  let n := (s.card-1)/Fintype.card B
  have pos : 0 < Fintype.card B := Fintype.card_pos
  have lt : (Finset.univ : Finset B).card * n < s.card := by
    rw [Finset.card_univ,Nat.mul_comm]
    exact lt_of_le_of_lt (Nat.div_mul_le_self _ _) (by omega)
  obtain ⟨b,_,hb⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := f) (fun _ _ => Finset.mem_univ _) lt
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hb)
  obtain ⟨ha,e⟩ := Finset.mem_filter.mp ha
  refine ⟨a,ha,?_⟩
  rw [e,Nat.mul_comm]
  have h := (Nat.div_lt_iff_lt_mul pos).mp hb
  omega

lemma one_step (hM : 0 < M) (hn : n < M*M) (p : Table k) :
    ∃ q : Table k, let a := (leftOver (2*M) M n p).card
                   let b := (leftOver (2*M) M (n+1) q).card
                   budget k * b + a ≤ budget k * a := by
  classical
  let s := leftOver (2*M) M n p
  by_cases h : 0 < s.card
  · obtain ⟨z,hz,hc⟩ := large_fiber (code M n p) s h
    obtain ⟨e,he⟩ := eliminate hM hn p hz
    let q := patch M n p e
    let t := leftOver (2*M) M (n+1) q
    let f := s.filter (fun a => code M n p a = code M n p z)
    have u : t ∪ f ⊆ s := Finset.union_subset (shrink hM _ _ _) (Finset.filter_subset _ _)
    have dis : Disjoint t f := Finset.disjoint_left.mpr
      (fun a ha hb => he a (Finset.mem_filter.mp hb).2 ha)
    have le := Finset.card_le_card u
    rw [Finset.card_union_of_disjoint dis] at le
    refine ⟨q,?_⟩
    change s.card ≤ budget k * f.card at hc
    exact (Nat.add_le_add_left hc _).trans
      (by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ le)
  have hs : s.card = 0 := by omega
  let e := Equiv.refl (Letter k)
  have le := Finset.card_le_card (shrink (n := n) hM (2*M) p e)
  refine ⟨patch M n p e,?_⟩
  change budget k * _ + s.card ≤ budget k * s.card
  change _ ≤ s.card at le
  rw [hs] at le ⊢
  simp [Nat.eq_zero_of_le_zero le]

end Tableau

end CuttableEncodingProof
