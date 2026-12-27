module

public import ComparableLadder.Path

@[expose] public section

namespace ComparableLadder

namespace Net
open Proof

variable {N : Net} {S T : Set ℕ} {u v w t p q r x y z a b c d l : ℕ}

namespace Fork

variable (F : N.Fork b r p q)
include F

theorem flip : N.Fork b r q p := ⟨F.leaf,F.edge,F.right,F.left,F.ne.symm⟩

theorem isRetic : N.retic r := ⟨p,q,F.left,F.right,F.ne⟩

theorem ends (H : N.normal) (h : N.path S r x) (hx : x ∈ N.X) : b = x := by
  have hn : r ≠ x := by
    intro he
    exact H.terminal (he ▸ hx : r ∈ N.X) F.edge
  obtain ⟨u,hu,ht⟩ := h.first hn
  have he := H.single F.isRetic hu F.edge
  subst u
  exact ht.reach.leaf H F.leaf

theorem step (H : N.normal) (h : N.path S w x) (hx : x ∈ N.X) (hne : x ≠ b) :
    N.path {i | i ∈ S ∧ i ≠ r ∧ i ≠ b} w x := by
  apply h.bound
  rintro i hi ht
  refine ⟨hi.last,?_,?_⟩
  · rintro rfl
    exact hne (F.ends H ht hx).symm
  · rintro rfl
    exact hne (ht.reach.leaf H F.leaf).symm

theorem back (H : N.normal) (hb : N.path S w b)
    (hx : N.path S w x) (hm : x ∈ N.X) (hn : x ≠ b) :
    N.path S w p ∨ N.path S w q := by
  have hnb : w ≠ b := fun he => hn ((he ▸ hx : N.path S b x).reach.leaf H F.leaf).symm
  obtain ⟨v,hv,hvb⟩ := hb.back hnb
  have he := parent_eq (H.noLeafRetic _ F.leaf) hvb F.edge
  subst v
  have hnr : w ≠ r := fun e => hn (F.ends H (e ▸ hx : N.path S r x) hm).symm
  obtain ⟨u,hu,hur⟩ := hv.back hnr
  rcases H.parents F.left F.right F.ne _ hur with e|e
  · exact Or.inl (e ▸ hu)
  exact Or.inr (e ▸ hu)

theorem front (H : N.normal) (h : N.path S N.root b) :
    N.path S N.root p ∨ N.path S N.root q := by
  have hr := h.forced H F.edge (H.noLeafRetic _ F.leaf)
  obtain ⟨u,hu,hur⟩ := hr.back (below_root H F.left)
  rcases H.parents F.left F.right F.ne _ hur with e|e
  · exact Or.inl (e ▸ hu)
  exact Or.inr (e ▸ hu)

theorem excluded (H : N.normal) : ¬ N.visible p b := by
  intro h
  have hq : N.path {i | i ≠ p} N.root q :=
    (H.rooted F.right).bound fun _ _ h₁ he => H.incomparable F.left F.right F.ne (he ▸ h₁)
  have hpb : p ≠ b := fun e => H.terminal F.leaf (e ▸ F.left : N.edge b r)
  exact h _ ((hq.step F.right (parent_ne H F.left).symm).step F.edge hpb.symm) rfl

theorem zone_split (H : N.normal) (hc : N.visible p c) (cm : c ∈ N.X)
    (hx : ¬ N.visible p x) (hm : x ∈ N.X) (hn : x ≠ b) : N.displays b c x := by
  unfold visible at hx
  push Not at hx
  obtain ⟨U,hy,hpu⟩ := hx
  let A := {i | N.path U N.root i ∧ N.reaches i x}
  have hpath : N.path A N.root x := hy.bound fun _ a b => ⟨a,b.reach⟩
  have clo (i : ℕ) (hi : i ∈ A) : N.path A N.root i :=
    hi.1.bound fun _ hu hz => ⟨hu,hz.reach.trans hi.2⟩
  have hpa : p ∉ A := fun h => hpu h.1.last
  have hra : r ∉ A := fun h => hn (F.ends H h.2 hm).symm
  have hba : b ∉ A := fun h => hn (h.2.leaf H F.leaf).symm
  exact ⟨p,A,hpath, .step (.step (.refl hpa) F.left hra) F.edge hba,
    visible_avoid H hc (visible_reach H cm hc) clo hpa⟩

theorem exchange (H : N.normal) (hx : N.reaches p x) (hm : x ∈ N.X) (hn : x ≠ b)
    (hy : y ∈ N.X) (hne : y ≠ b) (hl : N.visible q l)
    (h : N.displays b y l) : N.displays x y b := by
  obtain ⟨w,A,h₁,h₂,h₃⟩ := h
  have hq := (touch h₁ hl).1
  have hw := (F.back H h₂ h₃ hy hne).resolve_right fun h => h.last hq.last
  let Y := {i | (i ∈ A ∧ N.reaches i q) ∨ i = r ∨ i = b}
  have hq' : N.path Y N.root q := hq.bound fun _ a b => .inl ⟨a.last,b.reach⟩
  have hw' : N.path Yᶜ w p := hw.bound fun _ a z he => by
    rcases he with ⟨hh,_⟩|e|e
    · exact a.last hh
    · exact no_back H F.left (e ▸ z.reach)
    · exact H.terminal F.leaf ((((e ▸ z.reach : N.reaches b p).leaf H F.leaf).symm) ▸ F.left)
  have hx' : N.path Yᶜ p x := by
    apply hx.bound
    intro i hp hi he
    rcases he with ⟨_,h⟩|e|e
    · exact H.incomparable F.left F.right F.ne (hp.trans h)
    · exact hn (F.ends H (e ▸ hi : N.reaches r x) hm).symm
    exact hn ((e ▸ hi : N.reaches b x).leaf H F.leaf).symm
  refine ⟨w,Y,(hq'.step F.right (.inr (.inl rfl))).step F.edge (.inr (.inr rfl)),
    hw'.trans hx',?_⟩
  apply (F.step H h₃ hy hne).mono
  rintro i ⟨hA,hr,hb⟩ (⟨hi,_⟩|e|e)
  · exact hA hi
  · exact hr e
  · exact hb e

theorem no_lower (H : N.normal) (hp : N.pair p d r) (e : N.edge d x) :
    ¬ N.retic x := by
  intro hr
  rcases H.comparable hp e F.isRetic hr with hrx|hxr
  · by_cases he : r = x
    · exact H.incomparable hp.right (he.symm ▸ e) (parent_ne H hp.left) (edge_path hp.left)
    obtain ⟨z,hz,ht⟩ := path.first hrx he
    have hb := H.single F.isRetic hz F.edge
    subst z
    exact H.noLeafRetic b F.leaf (ht.reach.leaf H F.leaf ▸ hr)
  have h := (edge_path e).trans hxr
  obtain ⟨y,hy,ey⟩ := path.back h hp.ne
  have he : p ≠ y := fun eq => no_back H hp.left (eq.symm ▸ hy)
  exact H.incomparable F.left ey he ((edge_path hp.left).trans hy)

theorem upper (H : N.normal) (e : N.pair u p v) (hr : N.retic v) :
    N.reaches u q := by
  have hv : v ≠ r := fun eq =>
    H.incomparable (eq ▸ e.right) F.left (parent_ne H e.left) (edge_path e.left)
  rcases H.comparable e F.left hr F.isRetic with hvr|hrv
  · obtain ⟨y,hy,ey⟩ := path.back hvr hv
    rcases H.parents F.left F.right F.ne _ ey with eq|eq
    · have hpy : N.reaches v p := eq ▸ hy
      have np := not_parent H F.isRetic F.left
      have hne : v ≠ p := e.ne.symm
      obtain ⟨z,hz,f⟩ := path.back hpy hne
      exact (no_back H e.right ((parent_eq np f e.left) ▸ hz)).elim
    exact (edge_path e.right).trans (eq ▸ hy)
  obtain ⟨z,hz,f⟩ := path.back hrv hv.symm
  have he : u ≠ z := fun eq => no_back H e.left ((edge_path F.left).trans (eq.symm ▸ hz))
  exact (H.incomparable e.right f he (((edge_path e.left).thenEdge F.left).trans hz)).elim

end Fork
end Net
end ComparableLadder
