module
public import CladeTriplets.Inversions
@[expose] public noncomputable section
namespace CladeTriplets
open scoped Classical
open Finset
variable {n : ℕ} {T S : Tree n} {U V A B H : Clade n} {a b c : Fin n}

theorem key_order (r : ℕ → ℕ) (d : a < b) :
    key r a < key r b ↔ r a ≤ r b := by
  unfold key
  constructor
  · intro t
    by_contra! q
    have u := Nat.mul_le_mul_right n (show r b + 1 ≤ r a from q)
    rw [Nat.add_mul,one_mul] at u
    omega
  intro t
  exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right n t) d

theorem key_distinct (r : ℕ → ℕ) (d : a < b) : key r a ≠ key r b := by
  by_cases t : r a ≤ r b
  · exact ((key_order r d).mpr t).ne
  have u := Nat.mul_le_mul_right n (show r b + 1 ≤ r a by omega)
  rw [Nat.add_mul,one_mul] at u
  unfold key
  omega

theorem mem_comb (r : ℕ → ℕ) :
    U ∈ combNodes n r ↔ U = univ ∨ (∃ i, {i} = U) ∨ ∃ i, tailClade r i = U := by
  simp [combNodes]

theorem comb_exists (n : ℕ) (h : 0 < n) (r : ℕ → ℕ) :
    ∃ T : Tree n, T.nodes = combNodes n r := by
  refine ⟨⟨combNodes n r,mem_insert_self _ _,fun i => (mem_comb _).mpr (.inr (.inl ⟨i,rfl⟩)),
    ?_,?_⟩,rfl⟩
  · intro U u
    rcases (mem_comb _).mp u with rfl|⟨i,rfl⟩|⟨i,rfl⟩
    · exact ⟨⟨0,h⟩,mem_univ _⟩
    · exact singleton_nonempty _
    exact ⟨i,by simp [tailClade]⟩
  intro U u V v
  rcases (mem_comb _).mp u with rfl|⟨i,rfl⟩|⟨i,rfl⟩
  · exact .inr (.inl (subset_univ _))
  · by_cases p : i ∈ V
    · exact .inl (singleton_subset_iff.mpr p)
    exact .inr (.inr (disjoint_singleton_left.mpr p))
  rcases (mem_comb _).mp v with rfl|⟨j,rfl⟩|⟨j,rfl⟩
  · exact .inl (subset_univ _)
  · by_cases p : j ∈ tailClade r i
    · exact .inr (.inl (singleton_subset_iff.mpr p))
    exact .inr (.inr (disjoint_singleton_right.mpr p))
  have s {x y : Fin n} (e : key r x ≤ key r y) : tailClade r y ⊆ tailClade r x :=
    fun _ t => mem_filter.mpr ⟨mem_univ _,e.trans (mem_filter.mp t).2⟩
  exact (le_total (key r i) (key r j)).elim (fun e => .inr (.inl (s e))) (fun e => .inl (s e))

theorem comb_shape (r : ℕ → ℕ) (h : T.nodes = combNodes n r) (p : a < b) (q : b < c) :
    shape T a b c = 3 ↔ r a ≤ r b ∧ r a ≤ r c := by
  rw [shape_third,← key_order r p,← key_order r (p.trans q)]
  simp only [shows,h,mem_comb]
  constructor
  · rintro ⟨U,u,l,m,g⟩
    rcases u with rfl|⟨x,rfl⟩|⟨x,rfl⟩
    · exact (g (mem_univ _)).elim
    · exact (q.ne ((mem_singleton.mp l).trans (mem_singleton.mp m).symm)).elim
    simp [tailClade] at l m g
    exact ⟨g.trans_le l,g.trans_le m⟩
  rintro ⟨l,m⟩
  have node (x : Fin n) : tailClade r x ∈ combNodes n r :=
    (mem_comb _).mpr (.inr (.inr ⟨x,rfl⟩))
  rcases le_total (key r b) (key r c) with e|e
  · exact ⟨_,(mem_comb _).mp (node b),by simp [tailClade],by simp [tailClade,e],
      by simp [tailClade,l]⟩
  exact ⟨_,(mem_comb _).mp (node c),by simp [tailClade,e],by simp [tailClade],
    by simp [tailClade,m]⟩

theorem comb_distance {n : ℕ} (T S : Tree n) (r : ℕ → ℕ)
    (t : T.nodes = combNodes n id) (s : S.nodes = combNodes n r) :
    tripleWeight T S (fun _ => 1) (fun i j => i ≠ j) = ↑(catDist n r) := by
  let f (a b c : ℕ) : ℕ :=
    if a < b ∧ b < c ∧ (r b < r a ∨ r c < r a) then 1 else 0
  have k : catDist n r = ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, f a b c := by
    rw [show catDist n r = ∑ a ∈ range n, ∑ b ∈ range n, ∑ c ∈ range n, f a b c from rfl,
      ← Fin.sum_univ_eq_sum_range (fun a => ∑ b ∈ range n, ∑ c ∈ range n, f a b c)]
    refine sum_congr rfl fun i _ => ?_
    rw [← Fin.sum_univ_eq_sum_range (fun b => ∑ c ∈ range n, f i b c)]
    exact sum_congr rfl fun j _ => (Fin.sum_univ_eq_sum_range (f i j) n).symm
  rw [k]
  simp only [tripleWeight,Nat.cast_sum]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro c _
  by_cases p : a < b
  · by_cases q : b < c
    · have z := (comb_shape id t p q).mpr ⟨p.le,(p.trans q).le⟩
      have e : 3 ≠ shape S a b c ↔ r b < r a ∨ r c < r a := by
        rw [ne_comm,ne_eq,comb_shape r s p q]
        omega
      simp [p,q,z,e,f,show a.val < b.val from p,show b.val < c.val from q]
    simp [q,f,show ¬b.val < c.val from q]
  simp [p,f,show ¬a.val < b.val from p]

end CladeTriplets
