module

public import OrderedDisplays.Routes

@[expose] public section

noncomputable section

namespace OrderedDisplays

namespace Network

variable {X : Type} {G F : Graph X} {u v w : Node X} {a b : Arc X}
  {p q r s : Route X} {i j k : Key X} {d l : ℝ} {z : Option (Node X)}

def Complete (G : Graph X) (p q : Route X) : Prop :=
  ∃ i j r s, Realizes G i r ∧ Realizes G j s ∧ p <:+ r ∧ q <:+ s ∧ Compatible r s

lemma Complete.symm (h : Complete G p q) : Complete G q p := by
  obtain ⟨i,j,r,s,hi,hj,hp,hq,hc⟩ := h
  exact ⟨j,i,s,r,hj,hi,hq,hp,hc.symm⟩

variable (S : Skeleton G)
def Clear (S : Skeleton G) (v u : Node X) (p : Route X) : Prop :=
  ∀ x b, (x,b) ∈ p → x = v ∨ S.level u ≤ S.level x

include S

lemma complete_step {t : Mark X} (hp : Path G (some (.inr t)) p)
    (hc : Compatible p q) (hf : Clear S (.inr t) v p) (hg : Clear S v (.inr t) q)
    (hl : S.level v ≤ S.level (.inr t))
    (rec : ∀ x r, Path G (some x) r → Compatible r q → Clear S x v r → Clear S v x q →
      S.level x < S.level (.inr t) → Complete G r q) :
    Complete G p q := by
  obtain ⟨x,d,hx,ha⟩ := S.branch hp v
  have hd := S.down ha
  have h₁ : Compatible ((x,some (.inr t),d)::p) q := by
    intro y a b hy hb
    rcases List.mem_cons.mp hy with he|hy
    · cases he
      exact ((hg _ _ hb).elim hx hd.not_ge).elim
    · exact hc _ _ _ hy hb
  have h₂ : Clear S x v ((x,some (.inr t),d)::p) := by
    intro y a hy
    rcases List.mem_cons.mp hy with he|hy
    · cases he; exact .inl rfl
    · exact .inr ((hf _ _ hy).elim (fun e => by rw [e]; exact hl) id)
  have h₃ : Clear S v x q := fun y b hy => (hg y b hy).imp_right (fun h => hd.le.trans h)
  obtain ⟨i,j,r,s,hi,hj,hr,hs,h⟩ := rec x _ (.go ha hp) h₁ h₂ h₃ hd
  exact ⟨i,j,r,s,hi,hj,(List.suffix_cons _ _).trans hr,hs,h⟩

lemma complete_of_clear (hp : Path G (some u) p) (hq : Path G (some v) q)
    (hc : Compatible p q) (hf : Clear S u v p) (hg : Clear S v u q) : Complete G p q := by
  generalize hn : S.level u + S.level v = n
  induction n using Nat.strong_induction_on generalizing u v p q with
  | ind n ih =>
    have left {t : Mark X} (hx : Path G (some (.inr t)) p)
        (hf' : Clear S (.inr t) v p) (hg' : Clear S v (.inr t) q)
        (hn' : S.level (.inr t) + S.level v = n) (hl : S.level v ≤ S.level (.inr t)) :
        Complete G p q := by
      apply complete_step S hx hc hf' hg' hl
      exact fun x _ h hr h₁ h₂ hd => ih (S.level x + S.level v) (by omega)
        h hq hr h₁ h₂ rfl
    have right {t : Mark X} (hx : Path G (some (.inr t)) q)
        (hg' : Clear S (.inr t) u q) (hf' : Clear S u (.inr t) p)
        (hn' : S.level u + S.level (.inr t) = n) (hl : S.level u ≤ S.level (.inr t)) :
        Complete G p q := by
      apply Complete.symm
      apply complete_step S hx hc.symm hg' hf' hl
      exact fun x _ h hr h₁ h₂ hd => ih (S.level x + S.level u) (by omega)
        h hp hr h₁ h₂ rfl
    cases u with
    | inl x =>
      cases v with
      | inl y =>
        exact ⟨(x,length p),(y,length q),p,q,⟨hp,rfl⟩,⟨hq,rfl⟩,self_suffix _,self_suffix _,hc⟩
      | inr t => exact right hq hg hf hn (by rw [S.baseLevel]; omega)
    | inr t =>
      cases v with
      | inl y => exact left hp hf hg hn (by rw [S.baseLevel]; omega)
      | inr s =>
        rcases le_total (S.level (.inr t)) (S.level (.inr s)) with h|h
        · exact right hq hg hf hn h
        · exact left hp hf hg hn h

lemma fork_complete (hp : Path G (some w) p) (hu : G u (some w,d)) (hv : G v (some w,l))
    (hne : u ≠ v) : Complete G ((u,some w,d)::p) ((v,some w,l)::p) := by
  apply complete_of_clear S (.go hu hp) (.go hv hp)
  · intro x a b ha hb
    rcases List.mem_cons.mp ha with ea|ha <;> rcases List.mem_cons.mp hb with eb|hb
    · cases ea; cases eb; exact (hne rfl).elim
    · cases ea; exact (lt_irrefl _ (Path.strict S hp hu hb)).elim
    · cases eb; exact (lt_irrefl _ (Path.strict S hp hv ha)).elim
    · exact hp.compatible S _ _ _ ha hb
  · intro x b hx
    rcases List.mem_cons.mp hx with he|hx
    · cases he; exact .inl rfl
    · exact .inr (Path.strict S hp hv hx).le
  · intro x b hx
    rcases List.mem_cons.mp hx with he|hx
    · cases he; exact .inl rfl
    · exact .inr (Path.strict S hp hu hx).le

lemma extend_longest (hp : Path G (some v) p) :
    ∃ i q, Realizes G i q ∧ p <:+ q ∧ i.2 = length p + height v := by
  generalize hn : S.level v = n
  induction n using Nat.strong_induction_on generalizing v p with
  | ind n ih =>
    cases v with
    | inl x => exact ⟨(x,length p),p,⟨hp,rfl⟩,self_suffix _,by simp [height]⟩
    | inr t =>
      obtain ⟨x,d,ha,he⟩ := S.longest hp
      obtain ⟨i,q,hi,hq,hl⟩ := ih (S.level x) (by rw [← hn]; exact S.down ha)
        (.go ha hp) rfl
      refine ⟨i,q,hi,(List.suffix_cons _ _).trans hq,?_⟩
      rw [hl,length_cons]
      change d + length p + height x = length p + t.2
      rw [← he,add_assoc,add_left_comm]

def Linked (G : Graph X) (d : ℝ) := Relation.TransGen (Co G d)

lemma linked_common (h : Linked G d i j) (hi : Realizes G i p) (hj : Realizes G j q) :
    Common p q d := by
  induction h generalizing q with
  | single h =>
    obtain ⟨p',q',hp,hq,hc,_⟩ := h
    rw [S.separate hp hi,S.separate hq hj] at hc
    exact hc
  | tail _ h ih =>
    obtain ⟨p',q',hp,hq,hc,_⟩ := h
    rw [S.separate hq hj] at hc
    exact (ih hp).trans hc

lemma common_linked (hi : Realizes G i p) (hj : Realizes G j q)
    (hr : Path G (some v) r) (hp : r <:+ p) (hq : r <:+ q) (hd : d ≤ length r) :
    Linked G d i j := by
  generalize hn : S.level v = n
  induction n using Nat.strong_induction_on generalizing v r i j p q with
  | ind n ih =>
    cases v with
    | inl x =>
      have hp' := hr.leaf_end S hi.1 hp
      have hq' := hr.leaf_end S hj.1 hq
      subst p q
      exact .single ⟨r,r,hi,hj,⟨r,self_suffix _,self_suffix _,hd⟩,hr.compatible S⟩
    | inr t =>
      have more : ∀ {p : Route X} {i}, Realizes G i p → r <:+ p →
          ∃ v l, G v (some (.inr t),l) ∧ (v,some (.inr t),l)::r <:+ p := by
        intro s i hi hs
        rcases suffix_split hs with he|⟨⟨u,a,l⟩,hu⟩
        · subst s
          cases hr.end_unique hi.1
        · obtain ⟨_,h⟩ := hi.1.suffix hu
          have ha : a = some (.inr t) := h.entry.2.2.end_unique hr
          subst a
          exact ⟨u,l,h.entry.2.1,hu⟩
      have bridge : ∀ {i j : Key X} {p q : Route X} {x y l k},
          Realizes G i p → Realizes G j q →
          G x (some (.inr t),l) → G y (some (.inr t),k) → x ≠ y →
          (x,some (.inr t),l)::r <:+ p → (y,some (.inr t),k)::r <:+ q → Linked G d i j := by
        intro i j p q x y l k hi hj hx hy hxy hp hq
        obtain ⟨i',j',p',q',hi',hj',hp',hq',hc⟩ := fork_complete S hr hx hy hxy
        have left := ih (S.level x) (by rw [← hn]; exact S.down hx) hi hi' (.go hx hr)
          hp hp' (hd.trans (by rw [length_cons]; exact le_add_of_nonneg_left (S.positive hx).le)) rfl
        have right := ih (S.level y) (by rw [← hn]; exact S.down hy) hj' hj (.go hy hr)
          hq' hq (hd.trans (by rw [length_cons]; exact le_add_of_nonneg_left (S.positive hy).le)) rfl
        exact left.trans (.head ⟨p',q',hi',hj',⟨r,(List.suffix_cons _ _).trans hp',
          (List.suffix_cons _ _).trans hq',hd⟩,hc⟩ right)
      obtain ⟨x,l,hx,hp'⟩ := more hi hp
      obtain ⟨y,k,hy,hq'⟩ := more hj hq
      by_cases hxy : x = y
      · subst y
        obtain ⟨z,w,hz,ha⟩ := S.branch hr x
        obtain ⟨u,s,hu,hs,_⟩ := extend_longest S (.go ha hr)
        exact (bridge hi hu hx ha hz.symm hp' hs).trans (bridge hu hj ha hy hz hs hq')
      · exact bridge hi hj hx hy hxy hp' hq'

end Network

end OrderedDisplays
