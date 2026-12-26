module
public import SparseSplits.Separator
import Mathlib.Tactic
@[expose] public noncomputable section
namespace SparseSplits
open Finset Filter
open scoped Classical

private lemma flipCrossing {n : ℕ} {S T : Finset ℕ} (h : crosses S T n) :
    crosses T S n := by
  rcases h with ⟨⟨a,ha,as',at'⟩,⟨b,hb,bs,bt⟩,⟨c,hc,cs,ct⟩,⟨d,hd,ds,dt⟩⟩
  exact ⟨⟨a,ha,at',as'⟩,⟨c,hc,ct,cs⟩,⟨b,hb,bt,bs⟩,⟨d,hd,dt,ds⟩⟩

private lemma propagate {n : ℕ} {S B T : Finset ℕ} (hs : ¬crosses S B n)
    (hst : crosses S T n) (hv : varies n S B) : varies n T B := by
  rcases hst with ⟨⟨a,ha,as',at'⟩,⟨b,hb,bs,bt⟩,⟨c,hc,cs,ct⟩,⟨d,hd,ds,dt⟩⟩
  by_cases hout : ∃ x < n, x ∈ S ∧ x ∉ B
  · have inside (x : ℕ) (hx : x < n) (hxs : x ∉ S) : x ∈ B := by
      by_contra hxb
      exact hs ⟨hv.1,hout,hv.2,x,hx,hxs,hxb⟩
    exact ⟨⟨c,hc,ct,inside _ hc cs⟩,⟨d,hd,dt,inside _ hd ds⟩⟩
  · have inside (x : ℕ) (hx : x < n) (hxs : x ∈ S) : x ∈ B := by
      by_contra hxb
      exact hout ⟨x,hx,hxs,hxb⟩
    exact ⟨⟨a,ha,at',inside _ ha as'⟩,⟨b,hb,bt,inside _ hb bs⟩⟩

theorem incompatible {n : ℕ} (F : Finset (Finset ℕ))
    (h : linked n F) (sep : separates n F) (B : Finset ℕ) (hb : interior n B) :
    ∃ S ∈ F, crosses S B n := by
  by_contra! nocross
  let f (S : Finset ℕ) : Finset (Finset ℕ) := if varies n S B then {B} else ∅
  have same : ∀ S ∈ F, ∀ T ∈ F, crosses S T n → f S = f T := by
    intro S hs T ht hst
    have eq : varies n S B ↔ varies n T B :=
      ⟨propagate (nocross S hs) hst,propagate (nocross T ht) (flipCrossing hst)⟩
    simp only [f, eq]
  rcases hb with ⟨⟨x,hx,y,hy,hxy,bx,by'⟩,⟨u,hu,v,hv,huv,bu,bv⟩⟩
  obtain ⟨S,hs,hsxy⟩ := sep x y hx hy hxy
  obtain ⟨T,ht,htuv⟩ := sep u v hu hv huv
  have vs : varies n S B := by
    by_cases sx : x ∈ S
    · have sy : y ∉ S := fun hy' => hsxy (iff_of_true sx hy')
      exact ⟨⟨x,hx,sx,bx⟩,⟨y,hy,sy,by'⟩⟩
    · have sy : y ∈ S := by
        by_contra hsy
        exact hsxy (iff_of_false sx hsy)
      exact ⟨⟨y,hy,sy,by'⟩,⟨x,hx,sx,bx⟩⟩
  have vt : varies n T B := by
    have eq := h f same S hs T ht
    by_contra hvt
    simp [f,vs,hvt] at eq
  apply nocross T ht
  by_cases tu : u ∈ T
  · have tv : v ∉ T := fun hv' => htuv (iff_of_true tu hv')
    exact ⟨vt.1,⟨u,hu,tu,bu⟩,vt.2,⟨v,hv,tv,bv⟩⟩
  · have tv : v ∈ T := by
      by_contra htv
      exact htuv (iff_of_false tu htv)
    exact ⟨vt.1,⟨v,hv,tv,bv⟩,vt.2,⟨u,hu,tu,bu⟩⟩

end SparseSplits
