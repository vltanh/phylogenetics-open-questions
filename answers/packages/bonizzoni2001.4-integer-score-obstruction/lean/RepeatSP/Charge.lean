module
public import RepeatSP.Slice
@[expose] public noncomputable section
namespace RepeatSP
open Finset
open scoped Classical

variable {I : Type} [Fintype I] {w u : I → Word} {n : ℕ} {T : Tags}

def price (d : Cost) (A : ∀ i, Row (u i) n) (c : ℕ) :=
  column d (fun i => (A i).x c)

lemma unanimous (d : Cost) (metric : GuardMetric d) (A : ∀ i, Row (u i) n)
    (a i : I) (c : ℕ) (h : price d A c = 0) : (A a).x c = (A i).x c := by
  have bound : d ((A a).x c) ((A i).x c) ≤ price d A c :=
    (single_le_sum (f := fun j => d ((A a).x c) ((A j).x c))
      (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
      (single_le_sum (f := fun e => ∑ j, d ((A e).x c) ((A j).x c))
        (fun _ _ => Nat.zero_le _) (mem_univ a))
  by_contra ne
  have := metric.positive _ _ ne
  omega

def aligned (P : ∀ i, Packed T (w i) (u i)) (A : ∀ i, Row (u i) n) (j a b : ℕ) : Prop :=
  ∀ i, (P i).start j ≤ (A i).p a ∧ (A i).p a < (P i).start j + slab T ∧
       (P i).start j + stop T ≤ (A i).p b ∧ (A i).p b < (P i).start j + span T

lemma witness (d : Cost) (metric : GuardMetric d) (P : ∀ i, Packed T (w i) (u i))
    (A : ∀ i, Row (u i) n) (x : I) (j l e : ℕ) (hj : j ≤ T.copies)
    (le : l ≤ e) (en : e ≤ n)
    (start : (A x).p l = (P x).start j) (finish : (A x).p e = (P x).start j + span T) :
    ∃ a b, l ≤ a ∧ a ≤ b ∧ b ≤ e ∧
      (aligned P A j a b ∨ T.q ≤ bill (price d A) a b) := by
  by_cases small : bill (price d A) l e < T.q
  · have room : span T = stop T + slab T := rfl
    have side : stop T = slab T + T.len * slab T := rfl
    have step : slab T = 12*T.q := rfl
    have hn := le.trans en
    obtain ⟨a,al,ae,a1,a2,an,az⟩ := hit (A x) _ _ _ ((P x).start j + 11*T.q)
      T.q (by omega) (by omega) en hn small
    obtain ⟨b,bl,be,b1,b2,_,_⟩ := hit (A x) _ _ _ ((P x).start j + stop T + 5*T.q)
      T.q (by omega) (by omega) en hn small
    have ab := before (A x) (ae.le.trans en) (b := b) (by omega)
    refine ⟨a,b,al,ab.le,be.le,Or.inl ?_⟩
    intro i
    have h := synchronize (P x) (P i) (A x) (A i) (price d A)
      (fun c _ => unanimous d metric A x i c) j l e hj start finish en hn small a al ae a1
      (by omega) an az
    exact ⟨h.1,h.2.1,h.2.2 b bl be b1 (by omega)⟩
  exact ⟨l,e,le_rfl,le,le_rfl,Or.inr (le_of_not_gt small)⟩

lemma charge (d : Cost) (metric : GuardMetric d) (P : ∀ i, Packed T (w i) (u i))
    (A : ∀ i, Row (u i) n) (v : ℕ) (opt : floorCost d w v) (q : 2*v ≤ T.q)
    (j : ℕ) (hj : j < T.copies) (a b c e : ℕ) (bc : b ≤ c) (last : c ≤ n)
    (h1 : aligned P A j a b ∨ T.q ≤ bill (price d A) a b)
    (h2 : aligned P A (j+1) c e ∨ T.q ≤ bill (price d A) c e) :
    2*v ≤ bill (price d A) a b + 2 * bill (price d A) b c + bill (price d A) c e := by
  rcases h1 with u|u
  · rcases h2 with z|z
    · have bound : v ≤ bill (price d A) b c := extract d metric P A v opt j hj b c bc last
        (fun i => ⟨(u i).2.2.1,(u i).2.2.2,(z i).1,(z i).2.1⟩)
      omega
    omega
  omega

end RepeatSP
