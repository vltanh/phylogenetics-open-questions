module
public import UniversalFive.Runs
@[expose] public noncomputable section
namespace UniversalFive
open scoped Classical
open Finset

variable {n k : ℕ} {T : Profile n} {X : Finset (Fin n)} {r : Fin n}

def Aligned (T : Profile n) (X : Finset (Fin n)) :=
  ∀ ⦃a b c d⦄, a ∈ X → b ∈ X → c ∈ X → d ∈ X → a ≠ b → c ≠ d →
    a < c → b < c → a < d → b < d → T a b c d

theorem aligned_agreement (ht : binary T) (u : Aligned T X) (sz : k ≤ X.card) :
    agrees k (Dendro.comb n).tree T := by
  have good : Match (Dendro.comb n).tree T X := by
    intro a b c d i j l m q
    obtain ⟨⟨ab,_,_,_,_,cd⟩,w⟩ := q
    simp only [Dendro.near,Dendro.comb] at w
    rcases w with w|w
    · exact u i j l m ab cd (by omega) (by omega) (by omega) (by omega)
    · exact ht.swap (u l m i j cd ab (by omega) (by omega) (by omega) (by omega))
  have bad := good.reverse (Dendro.comb n).binary_tree ht
  obtain ⟨A,sub,eq⟩ := exists_subset_card_eq sz
  let f := (A.orderEmbOfFin eq).toEmbedding
  have mem (i : Fin k) : f i ∈ X := sub (orderEmbOfFin_mem A eq i)
  exact ⟨f,fun i j l m => ⟨good (mem i) (mem j) (mem l) (mem m),
    bad (mem i) (mem j) (mem l) (mem m)⟩⟩

theorem oriented (ht : binary T) {a b c d : Fin n} (q : T a b c r) (v : T a b d r)
    (ne : c ≠ d) : T a b c d :=
  ht.swap (ht.transitive (ht.left (ht.swap q)) (ht.left (ht.swap v)) ne)

theorem ascending (ht : binary T) (up : Run T r (· < ·) X)
    (last : ∀ a ∈ X, a < r) : Aligned T (insert r X) := by
  intro a b c d ha hb hc hd ne diff ac bc ad bd
  have top (x) (hx : x ∈ insert r X) : x ≤ r := by
    rcases mem_insert.mp hx with e|e
    · exact e.le
    exact (last x e).le
  have aX := (mem_insert.mp ha).resolve_left (ac.trans_le (top c hc)).ne
  have bX := (mem_insert.mp hb).resolve_left (bc.trans_le (top c hc)).ne
  rcases mem_insert.mp hc with e|cX
  · subst c
    have dX := (mem_insert.mp hd).resolve_left diff.symm
    exact ht.right (up aX bX dX ne ad bd)
  have u := up aX bX cX ne ac bc
  rcases mem_insert.mp hd with e|dX
  · rwa [e]
  exact oriented ht u (up aX bX dX ne ad bd) diff

theorem descending (ht : binary T) (down : Run T r (· > ·) X) : Aligned T X := by
  intro a b c d ha hb hc hd ne diff ac bc ad bd
  exact ht.swap (oriented ht (down hc hd ha diff ac ad) (down hc hd hb diff bc bd) ne)

/-- A comb works at every order above the Delannoy bound. -/
theorem comb_bound (k n : ℕ) (hk : 4 ≤ k) (size : delannoy (k-3) (k-2) + 2 ≤ n) :
    universal k (Dendro.comb n).tree := by
  refine ⟨(Dendro.comb n).binary_tree,?_⟩
  intro T ht
  let r : Fin n := ⟨n-1,by omega⟩
  let X := univ.erase r
  have hX : r ∉ X := by simp [X]
  have last (x) (hx : x ∈ X) : x < r := by
    have ne := (mem_erase.mp hx).1
    have eq : r.val = n-1 := rfl
    omega
  by_contra bad
  have a : Cap T r (· < ·) X (k-3) := by
    intro A sub up
    by_contra! lt
    apply bad
    apply aligned_agreement ht (ascending ht up (fun _ e => last _ (sub e)))
    rw [card_insert_of_notMem (mt (@sub r) hX)]
    omega
  have b : Cap T r (· > ·) X (k-2) := by
    intro A _ down
    by_contra! lt
    exact bad (aligned_agreement ht (descending ht down) (by omega))
  have s := run_bound ht hX a b
  have c : X.card = n-1 := by unfold X; rw [card_erase_of_mem (mem_univ r)]; simp
  omega

theorem delannoy_le (p q : ℕ) : delannoy p q ≤ 2^p*3^q := by
  induction p generalizing q with
  | zero => simp only [delannoy,pow_zero,one_mul]; exact Nat.one_le_pow _ _ (by decide)
  | succ p ih =>
    induction q with
    | zero => simp only [delannoy,pow_zero,mul_one]; exact Nat.one_le_pow _ _ (by decide)
    | succ q jh =>
      rw [delannoy]
      calc
        _ ≤ 2^p*3^(q+1)+2^(p+1)*3^q+2^p*3^q :=
          Nat.add_le_add (Nat.add_le_add (ih _) jh) (ih _)
        _ = _ := by rw [pow_succ,pow_succ]; ring

theorem host_upper (k n : ℕ) (hk : 4 ≤ k) (size : delannoy (k-3) (k-2) + 2 ≤ n) :
    hasHost k n := by
  have u := comb_bound k n hk size
  obtain ⟨f,_⟩ := u.2 _ u.1
  exact ⟨by simpa using Fintype.card_le_of_injective f f.injective,_,u⟩

theorem caterpillar_upper (k : ℕ) (hk : 4 ≤ k) :
    hasHost k (8^(k-1)+1) := by
  apply host_upper _ _ hk
  have le : 2^(k-3)*3^(k-2) ≤ 8^(k-2) := by
    calc
      _ ≤ 2^(k-2)*3^(k-2) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
      _ ≤ _ := by rw [← mul_pow]; exact Nat.pow_le_pow_left (by decide) _
  have v := (delannoy_le (k-3) (k-2)).trans le
  rw [show k-1 = k-2+1 by omega,pow_succ]
  have e := delannoy_pos (k-3) (k-2)
  omega

end UniversalFive
