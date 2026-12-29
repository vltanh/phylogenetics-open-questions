module

public import PairedMarkers.Marker

public section
noncomputable section
namespace PairedMarkers.Proof
open Finset

variable {K : Type} [Fintype K] [DecidableEq K] {n d : ℕ}

/-- A balance equation for any additive statistic of the chromosomes. -/
theorem transport (x y : K → ℕ) (L R : List K) (h : update x y L R) (p : K → ℕ) :
    (∑ k, y k * p k) + (L.map p).sum = (∑ k, x k * p k) + (R.map p).sum := by
  have get (l : List K) : (l.map p).sum = ∑ k, hist l k * p k := by
    have u := type_sum l (fun k => (p k:ℝ))
    have e : (l.map p).sum = ∑ i : Fin l.length, p (l.get i) := by
      calc
        _ = ((List.ofFn l.get).map p).sum := by rw [List.ofFn_get]
        _ = _ := by rw [List.map_ofFn,List.sum_ofFn]; rfl
    have uu : ((l.map p).sum : ℝ) = ↑(∑ k, hist l k * p k) := by
      rw [e]
      simpa only [Nat.cast_sum,Nat.cast_mul] using u
    exact Nat.cast_injective (R := ℝ) uu
  rw [get L,get R,←sum_add_distrib,←sum_add_distrib]
  simp only [← add_mul]
  exact sum_congr rfl (fun i _ => congrArg (· * p i) (h i))

private theorem active (a : Segment d) : ∃ i, (a.val i).isSome = true := by
  by_contra! h
  apply a.property
  funext i
  simpa using h i

private theorem local_update (R : BlockRates d) (x y : Segment d → ℕ) (a : Segment d)
    (rate : localIntensity R x (some y) a ≠ 0) :
    y ≠ x ∧ ∀ s, loadAt (block R) y s = loadAt (block R) x s := by
  classical
  have weight (z : Segment d → ℕ) (s : Fin d) :
      (∑ j, z j * (if (block R).carry j s then 1 else 0)) = loadAt (block R) z s := by
    unfold loadAt
    apply sum_congr rfl
    intro j _
    split <;> simp
  simp only [localIntensity] at rate
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero rate
  split at hi
  · rename_i h
    obtain ⟨b,hb,hu⟩ := h
    refine ⟨?_,?_⟩
    · intro eq
      have k := transport x y [a] [b] hu (fun j => if j=a then 1 else 0)
      rw [eq] at k
      have ba : b ≠ a := by
        intro e
        have u := hb.2 i
        rw [e,ite_eq_left rfl] at u
        have ne := hb.1
        cases e' : a.val i with
        | none => exact ne e'
        | some z => cases z <;> simp [e'] at u
      simp [ba] at k
    intro s
    have k := transport x y [a] [b] hu (fun j => if (block R).carry j s then 1 else 0)
    have e : (b.val s).isSome = (a.val s).isSome := by
      rw [hb.2 s]
      split <;> simp
    rw [weight,weight] at k
    simp [block,e] at k
    exact Nat.add_right_cancel k
  split at hi
  · rename_i h
    obtain ⟨b,c,hbc,hu⟩ := h
    refine ⟨?_,?_⟩
    · intro eq
      have k := transport x y [a] [b,c] hu (fun _ => 1)
      simp [eq] at k
    intro s
    have k := transport x y [a] [b,c] hu (fun j => if (block R).carry j s then 1 else 0)
    obtain ⟨hb,hc⟩ := hbc s
    rw [weight,weight] at k
    by_cases lt : s < i <;> simp [block,hb,hc,lt] at k <;> exact Nat.add_right_cancel k
  simp at hi

theorem block_closure (R : BlockRates d) (hR : R.Valid) (seen : Fin d → Bool)
    (x : Box (Segment d) n) (hx : Allowed (block R) seen x)
    (z : Segment d → ℕ) (hr : intensity (block R) (multisetOf x) (some z) ≠ 0) :
    ∃ y : Legal n (block R) seen, multisetOf y.val = z ∧ x ≠ y.val := by
  classical
  unfold intensity at hr
  by_cases one : (∑ a, (multisetOf x a : ℝ) * (block R).move (multisetOf x) (some z) a) ≠ 0
  · obtain ⟨a,_,ha⟩ := exists_ne_zero_of_sum_ne_zero one
    obtain ⟨ne,eq⟩ := local_update R (multisetOf x) z a (right_ne_zero_of_mul ha)
    have bound (k) : z k < n+1 := by
      obtain ⟨s,hs⟩ := active k
      have le : z k ≤ loadAt (block R) z s := by
        unfold loadAt
        simpa [block,hs] using single_le_sum
          (f := fun j => if (block R).carry j s then z j else 0)
          (fun i _ => Nat.zero_le _) (mem_univ k)
      rw [eq] at le
      have h := hx s
      split at h <;> omega
    let y : Box (Segment d) n := fun i => ⟨z i,bound i⟩
    have hy : Allowed (block R) seen y := by
      intro t
      rw [show multisetOf y = z from rfl,eq]
      exact hx t
    exact ⟨⟨y,hy⟩,rfl,fun e => ne (congrArg multisetOf e.symm)⟩
  rw [not_ne_iff.mp one,zero_add] at hr
  obtain ⟨a,_,ha⟩ := exists_ne_zero_of_sum_ne_zero hr
  obtain ⟨b,_,hb⟩ := exists_ne_zero_of_sum_ne_zero ha
  have m := left_ne_zero_of_mul hb
  have h := right_ne_zero_of_mul hb
  have stock : 0 < multisetOf x a ∧ 0 < multisetOf x b ∧ (a=b → 2 ≤ multisetOf x a) := by
    unfold multiplicity at m
    by_cases e : a=b
    · rw [ite_eq_left e] at m
      have low : 2 ≤ multisetOf x a := le_of_not_gt fun small =>
        m (by rw [Nat.choose_eq_zero_of_lt small,Nat.cast_zero])
      exact ⟨by omega,e ▸ (show 0 < multisetOf x a by omega),fun _ => low⟩
    rw [ite_eq_right e] at m
    exact ⟨Nat.pos_of_ne_zero fun u => m (by simp [u]),
      Nat.pos_of_ne_zero fun u => m (by simp [u]),fun h => False.elim (e h)⟩
  unfold collision at h
  cases e : (block R).combine a b with
  | none => simp [e] at h
  | some k =>
    simp only [e] at h
    split at h
    · rename_i hz
      obtain ⟨y,hy,step,rank⟩ := merger_target (block R) (block_valid R hR) seen x hx a b k
        (active k) stock.1 stock.2.1 stock.2.2 e
      refine ⟨⟨y,hy⟩,?_,?_⟩
      · exact funext fun j => Nat.add_right_cancel ((step j).trans (hz j).symm)
      intro e'
      change x=y at e'
      rw [e'] at rank
      omega
    contradiction

end PairedMarkers.Proof
