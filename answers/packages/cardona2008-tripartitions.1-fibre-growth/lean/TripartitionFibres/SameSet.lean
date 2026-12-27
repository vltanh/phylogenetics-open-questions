module

public import TripartitionFibres.LayerData

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TripartitionFibresChallenge

namespace Layers
open Network V
variable {n : ℕ} (w : Layout n) {i j : Fin n} {x y : V n}

variable {w} {u : Layout n}

theorem two_le {a b : ℕ} : 2*a ≤ 2*b ↔ a ≤ b := by omega

theorem donor_iff (a : w.pivot i) (b : w.pivot j) :
    w.s i ≤ w.s j ↔ j ≤ i := by
  constructor
  · exact fun e => le_of_not_gt fun hh => (w.reverse i j a b hh).not_ge e
  intro h
  rcases lt_or_eq_of_le h with h|rfl
  · exact (w.reverse j i b a h).le
  exact le_rfl

theorem parallel_donor (hs : w.pivot = u.pivot) (a : w.pivot i) :
    Parallel w u (donor w i) (donor u i) := by
  have a' : u.pivot i := hs ▸ a
  refine ⟨hs,Iff.rfl,by simp [donor],by simp [donor],fun j => ?_,fun j hj => ?_⟩
  · simp [donor,stamp,two_le,(w.front _ a j).le,(u.front _ a' j).le]
  · have hj' : u.pivot j := hs ▸ hj
    simp [donor,stamp,two_le,donor_iff a hj,donor_iff a' hj']

theorem parallel_primary (hs : w.pivot = u.pivot) (i : Fin n) :
    Parallel w u (primary w i) (primary u i) := by
  refine ⟨hs,Iff.rfl,by simp [primary],by simp [primary],fun j => ?_,fun j hj => ?_⟩
  · simp [primary,stamp,two_le,w.primary.le_iff_le,u.primary.le_iff_le]
  · have hj' : u.pivot j := hs ▸ hj
    simp [primary,stamp,two_le,(w.front _ hj i).not_ge,(u.front _ hj' i).not_ge]

theorem parallel_hidden (a : ¬ w.pivot i) :
    Parallel w w (donor w i) (afterS w i) := by
  refine ⟨rfl,Iff.rfl,by simp [donor,afterS],by simp [donor,afterS],fun j => ?_,fun j hj => ?_⟩
  · have := w.separate i j
    simp [donor,afterS,stamp]
    omega
  · have hn : w.s i ≠ w.s j := fun e => a ((w.donor e).symm ▸ hj)
    simp [donor,afterS,stamp]
    omega

theorem parallel_gate (hs : w.pivot = u.pivot) (i : Fin n) :
    Parallel w u (gate i) (gate i) := by
  refine ⟨hs,by simp [onLine,hs],fun _ => Iff.rfl,fun _ => Iff.rfl,fun j => ?_,fun j hj => ?_⟩
  · have he := w.primary.lt_iff_lt (a:=i) (b:=j) |>.trans u.primary.lt_iff_lt.symm
    simp only [stamp]
    omega
  · have := w.front _ hj i
    have := u.front _ (show u.pivot j from hs ▸ hj) i
    simp only [stamp]
    omega

theorem parallel_label (hs : w.pivot = u.pivot) (i : Fin n) :
    Parallel w u (label i) (label i) := by
  refine ⟨hs,Iff.rfl,fun _ => Iff.rfl,fun _ => Iff.rfl,fun j => ?_,fun j hj => ?_⟩
  · have he := w.primary.lt_iff_lt (a:=i) (b:=j) |>.trans u.primary.lt_iff_lt.symm
    simp only [stamp]
    omega
  · have := w.front _ hj i
    have := u.front _ (show u.pivot j from hs ▸ hj) i
    simp only [stamp]
    omega

theorem parallel_final (hs : w.pivot = u.pivot) :
    Parallel w u (lastV n) (lastV n) := by
  refine ⟨hs,Iff.rfl,fun _ => Iff.rfl,fun _ => Iff.rfl,fun j => ?_,fun j _ => ?_⟩
  · have := w.top j
    have := u.top j
    simp [lastV,stamp];omega
  · have := (w.span j).trans (w.top j)
    have := (u.span j).trans (u.top j)
    simp [lastV,stamp];omega

theorem nonroot_donor (hs : w.pivot = u.pivot) (hp : w.pivot i) (hn : donor w i ≠ startV n) :
    donor u i ≠ startV n := by
  have hi : w.s i ≠ 0 := fun h => hn (congrArg atP (Fin.ext h))
  rcases w.total 0 (by have := w.top i;omega) with ⟨j,hj⟩ | ⟨j,hj⟩
  · have h : w.pivot j := by
      by_contra h
      obtain ⟨a,_,_,ha,_⟩ := w.hidden j h
      omega
    have hv : w.s j ≤ w.s i := by omega
    have hji : i < j := lt_of_le_of_ne ((donor_iff h hp).mp hv)
      (fun eq => hi (by rw [eq,hj]))
    have hh := u.reverse i j (hs ▸ hp) (hs ▸ h) hji
    exact fun eq => (Nat.lt_irrefl 0) (lt_of_le_of_lt (Nat.zero_le _)
      (hh.trans_le (show u.s i ≤ 0 from (congrArg Fin.val (V.atP.inj eq)).le)))
  have := w.span j
  omega

theorem supported (hs : w.pivot = u.pivot) (v : V n) (hn : v ≠ startV n) :
    ∃ y, Parallel w u v y ∧ y ≠ startV n := by
  cases v with
  | label i => exact ⟨_,parallel_label hs i,hn⟩
  | gate i => exact ⟨_,parallel_gate hs i,hn⟩
  | atP t =>
    induction t using WellFounded.induction (measure (fun v : Fin (2*n+1) => 2*n - v.val)).wf with
    | h t ih =>
      rcases slots w t with h | ⟨i,h⟩ | ⟨i,h⟩ <;> rw [h] at hn ⊢
      · exact ⟨_,parallel_final hs,hn⟩
      · by_cases hp : w.pivot i
        · exact ⟨_,parallel_donor hs hp,nonroot_donor hs hp hn⟩
        have hi : t.val = w.s i := congrArg Fin.val (V.atP.inj h)
        have hv : 2*n-(w.s i+1) < 2*n-t.val := by have := (w.span i).trans (w.top i);omega
        have he : afterS w i ≠ startV n := by simp [afterS,startV,Fin.ext_iff]
        obtain ⟨y,hy,hn'⟩ := ih ⟨w.s i+1,Nat.succ_lt_succ ((w.span i).trans (w.top i))⟩ hv he
        exact ⟨y,(parallel_hidden hp).trans hy,hn'⟩
      · refine ⟨_,parallel_primary hs i,?_⟩
        intro he
        have hi : u.p i = 0 := congrArg Fin.val (V.atP.inj he)
        have := u.span i
        omega

theorem included (hn : 0 < n) (hs : w.pivot = u.pivot) :
    (net w).support ⊆ (net u).support := by
  intro key hk
  obtain ⟨v,hv,hx⟩ := (has_profile (rooted w) (binary w hn).2.2.1 _).mp hk
  obtain ⟨y,hy,hy'⟩ := supported hs v hx
  exact (has_profile (rooted u) (binary u hn).2.2.1 _).mpr ⟨y,hy.same.symm.trans hv,hy'⟩

theorem layouts_share (hn : 0 < n) (hs : w.pivot = u.pivot) :
    (net w).support = (net u).support :=
  Set.Subset.antisymm (included hn hs) (included hn hs.symm)

end Layers

end TripartitionFibresChallenge
