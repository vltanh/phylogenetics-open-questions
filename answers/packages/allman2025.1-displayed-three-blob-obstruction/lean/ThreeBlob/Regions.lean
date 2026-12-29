module

public import ThreeBlob.Exchange

@[expose] public section

noncomputable section

open Finset Relation
open scoped Classical

namespace ThreeBlob

namespace Network

variable {V E : Type*} {N : Network V E} {u v x y z : V}
  {i j k : Port} {s t : V → Bool}

theorem hits.trans {e : E} (hx : N.hits s e x) (hy : N.Under s x y) :
    N.hits s e y := ⟨hx.1,hx.2.trans hy⟩

theorem hits_of_eq {e : E} (hx : N.hits s e x)
    (he : ∀ w, N.Reach (N.head e) w → N.Reach w x → t w = s w) : N.hits t e x := by
  exact ⟨by rw [he _ .refl (forget hx.2),hx.1],inherited_path hx.2 fun w h h' _ => he w h h'⟩

theorem hits_ext {e : E}
    (he : ∀ w, N.Reach (N.head e) w → N.Reach w x → s w = t w) :
    N.hits s e x ↔ N.hits t e x :=
  ⟨fun h => hits_of_eq h (fun w h h' => (he w h h').symm),fun h => hits_of_eq h he⟩

namespace Fork

variable (h : N.Fork v i j) (hc : N.Closed v)
include h hc

theorem two_hits {e : E} (hi : N.hits s e (N.tip i)) (hj : N.hits s e (N.tip j)) :
    N.hits s e v := by
  rcases comparable hi.2 (hc.dominates h.left s) with h₁ | h₁
  · exact ⟨hi.1,h₁⟩
  by_cases he : N.head e = v
  · exact ⟨hi.1,he ▸ .refl⟩
  exact (h.ne (h.single (forget h₁) he (forget hi.2) (forget hj.2))).elim

theorem outer_hits {e : E} (hk : ¬N.Reach v (N.tip k)) (ha : N.hits s e (N.tip k))
    (hi : N.hits s e (N.tip i)) : N.hits s e v := by
  rcases comparable hi.2 (hc.dominates h.left s) with h₁ | h₁
  · exact ⟨hi.1,h₁⟩
  exact (hk (forget (h₁.trans ha.2))).elim

theorem inner_arm {e : E} (hk : ¬N.Reach v (N.tip k)) :
    N.arm s i e ↔ (N.Reach v (N.head e) ∧ N.head e ≠ v) ∧ N.hits s e (N.tip i) := by
  constructor
  · intro ha
    have hn : ¬N.hits s e v := fun he =>
      ha _ h.ne.symm (iff_of_true (he.trans (hc.dominates h.left s))
        (he.trans (hc.dominates h.right s)))
    have hi : N.hits s e (N.tip i) := by
      by_contra hi
      have hj : N.hits s e (N.tip j) := by
        by_contra hj
        exact ha _ h.ne.symm (iff_of_false hi hj)
      have hl : N.hits s e (N.tip k) := by
        by_contra hl
        exact ha k (fun he => hk (he.symm ▸ h.left)) (iff_of_false hi hl)
      exact hn (h.symm.outer_hits hc hk hl hj)
    rcases comparable hi.2 (hc.dominates h.left s) with h₁ | h₁
    · exact (hn ⟨hi.1,h₁⟩).elim
    exact ⟨⟨forget h₁,fun h₂ => hn ⟨hi.1,h₂ ▸ .refl⟩⟩,hi⟩
  rintro ⟨⟨hu,hn⟩,hi⟩ a ha h₀
  exact ha (h.single hu hn (forget (h₀.mp hi).2) (forget hi.2))

theorem outer_arm {e : E} (hk : ¬N.Reach v (N.tip k)) :
    N.arm s k e ↔ ¬(N.hits s e (N.tip k) ↔ N.hits s e v) := by
  have hki : k ≠ i := fun he => hk (he.symm ▸ h.left)
  have hkj : k ≠ j := fun he => hk (he.symm ▸ h.right)
  constructor
  · intro ha he
    by_cases h₁ : N.hits s e (N.tip k)
    · exact ha _ hki.symm (iff_of_true h₁ ((he.mp h₁).trans (hc.dominates h.left s)))
    have hi : N.hits s e (N.tip i) := by
      by_contra hi
      exact ha _ hki.symm (iff_of_false h₁ hi)
    have hj : N.hits s e (N.tip j) := by
      by_contra hj
      exact ha _ hkj.symm (iff_of_false h₁ hj)
    exact h₁ (he.mpr (h.two_hits hc hi hj))
  intro hn a ha he
  apply hn
  rcases ports h.ne hki hkj a with rfl | rfl | he'
  · exact ⟨fun hx => h.outer_hits hc hk hx (he.mp hx),
      fun hx => he.mpr (hx.trans (hc.dominates h.left s))⟩
  · exact ⟨fun hx => h.symm.outer_hits hc hk hx (he.mp hx),
      fun hx => he.mpr (hx.trans (hc.dominates h.right s))⟩
  exact (ha he').elim

theorem inner_ext {e : E} (hk : ¬ N.Reach v (N.tip k))
    (he : ∀ w, N.Reach v w → w ≠ v → N.Reach w (N.tip i) → s w = t w) :
    N.arm s i e ↔ N.arm t i e := by
  rw [h.inner_arm hc hk,h.inner_arm hc hk]
  refine and_congr_right fun ⟨h₁,h₂⟩ => hits_ext ?_
  intro w hw hw'
  apply he w (h₁.trans hw) _ hw'
  rintro rfl
  exact (rank_lt h₁ h₂.symm).not_ge (rank_le hw)

theorem outer_ext {e : E} (hk : ¬ N.Reach v (N.tip k))
    (he : ∀ w, N.Reach w (N.tip k) ∨ N.Reach w v → s w = t w) :
    N.arm s k e ↔ N.arm t k e := by
  rw [h.outer_arm hc hk,h.outer_arm hc hk]
  rw [hits_ext (s := s) (t := t) (e := e) (x := N.tip k) fun w _ hw => he w (.inl hw),
      hits_ext (s := s) (t := t) (e := e) (x := v) fun w _ hw => he w (.inr hw)]

end Fork

end Network

end ThreeBlob
