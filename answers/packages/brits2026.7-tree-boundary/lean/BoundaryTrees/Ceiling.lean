module

public import BoundaryTrees.Stochastic
public import BoundaryTrees.Intersection

set_option autoImplicit false

@[expose] public section

namespace BoundaryTrees
noncomputable section
open Finset

variable {X : Type} [Fintype X] [DecidableEq X] {U V Q : Signal X}
variable {S T : Finset (Finset X)} {s : Finset X} {a b : Finset X → Spectrum}
variable {r f : Spectrum} {D : Law}

lemma boundary_accept (e : D.strict = false) (w : allowed D.model D.ctmc f) :
    D.accepts f := ⟨w,by simp [e]⟩

omit [Fintype X] in
lemma update_channel (ha : D.channels S a) (i : s ∈ S) (w : D.accepts f) :
    D.channels S (Function.update a s f) := by
  intro t
  by_cases h : t = s
  · simpa [Law.admits,h,i]
  rw [Function.update_of_ne h]
  exact ha t

omit [Fintype X] in
lemma update_bound (u : healthy U) (ha : trimmed S a) (i : s ∈ S)
    (l : extend U S (Function.update a s f) ≤ extend U S a) (d : Character) :
    f d ≤ a s d := by
  obtain ⟨x,hx⟩ := ha.1 s i
  let g (y : X) := if y = x then d else 0
  have eq : ∑ y ∈ s, g y = d := by simp [g,hx]
  have v := l g
  simp only [extend, mul_le_mul_iff_right₀ (u.2 g)] at v
  rw [← prod_erase_mul _ _ i,← prod_erase_mul S (fun t => factor t (a t) g) i] at v
  have e : (∏ t ∈ S.erase s, factor t (Function.update a s f t) g) =
      ∏ t ∈ S.erase s, factor t (a t) g :=
    prod_congr rfl fun t h => by rw [Function.update_of_ne (mem_erase.mp h).1]
  have p : 0 < ∏ t ∈ S.erase s, factor t (a t) g :=
    prod_pos fun t _ => (ha.2.2 t).2 _
  rwa [e, mul_le_mul_iff_right₀ p, Function.update_self, factor, factor, eq] at v

lemma greatest_at (e : D.strict = false) (u : healthy U) (v : healthy V)
    (ha : trimmed S a) (hb : trimmed T b) (sa : D.channels S a) (sb : D.channels T b)
    (q : extend U S a = extend V T b)
    (w : IsGreatest (D.slice S U ∩ D.slice T V) (extend U S a)) (i : s ∈ S) (j : s ∈ T) :
    greatestPair D.model D.ctmc (correction U V s) (a s) (b s) := by
  obtain ⟨c,d⟩ := (Proof.contrast _ _ u v S T a b ha hb).mp q
  refine ⟨⟨((sa s).in i).1,((sb s).in j).1,d s (mem_union_left _ i)⟩,?_⟩
  intro f g l h
  have A := update_channel sa i (boundary_accept e l.1)
  have B := update_channel sb j (boundary_accept e l.2.1)
  have z : extend U S (Function.update a s f) = extend V T (Function.update b s g) := by
    apply (Proof.contrast _ _ u v S T _ _ (A.trimmed ha.1) (B.trimmed hb.1)).mpr
    refine ⟨c,fun t ht => ?_⟩
    by_cases m : t = s
    · simpa only [m,Function.update_self] using l.2.2
    rw [Function.update_of_ne m,Function.update_of_ne m]
    exact d _ ht
  have H : extend U S (Function.update a s f) ≤ extend U S a :=
    w.2 ⟨⟨_,A,rfl⟩,_,B,z⟩
  refine ⟨update_bound u ha i H h,?_⟩
  rw [z,q] at H
  exact update_bound v hb j H h

lemma local_max (p : positiveNormalized r) (f : modelEqualities D.model r)
    (k : D.ctmc = false → D.model = .K3P →
      allowed .K3P false r ∨ allowed .K3P false (inverse r)) :
    ∃ a b, greatestPair D.model D.ctmc r a b := by
  cases e : D.ctmc with
  | true => exact ⟨_,_,(Proof.factors _ _ p f).1⟩
  | false =>
    revert f
    cases g : D.model with
    | JC => exact fun f => ⟨_,_,Proof.jc_peak r p f⟩
    | K2P => exact fun f => ⟨_,_,Proof.k2_peak r p f⟩
    | K3P => exact fun _ => (Proof.k3_peak _ p).mpr (k e g)

/-- `thm:greatest` Criterion for a pointwise greatest common Fourier signal at fixed cores. -/
theorem Proof.greatest {X : Type} [Fintype X] [DecidableEq X] (D : Law)
    (e : D.strict = false) (S T : Finset (Finset X))
    (proper : ∀ s ∈ S, s.Nonempty) (proper' : ∀ s ∈ T, s.Nonempty)
    (U V : Signal X) (u : healthy U) (v : healthy V) :
    (∃ Q, IsGreatest (D.slice S U ∩ D.slice T V) Q) ↔
      D.fit S T U V ∧ (D.ctmc = false → D.model = .K3P → ∀ s ∈ S ∩ T,
        allowed .K3P false (correction U V s) ∨
        allowed .K3P false (inverse (correction U V s))) := by
  constructor
  · rintro ⟨Q,w⟩
    refine ⟨(Proof.fits D S T proper proper' U V u v).mp ⟨Q,w.1⟩,?_⟩
    intro c m s hs
    obtain ⟨⟨a,sa,rfl⟩,b,sb,q⟩ := w.1
    have g := greatest_at e u v (sa.trimmed proper) (sb.trimmed proper') sa sb q w
      (mem_inter.mp hs).1 (mem_inter.mp hs).2
    rw [c,m] at g
    exact (Proof.k3_peak _ (correction_pos _ _ _)).mp ⟨_,_,g⟩
  rintro ⟨fit,k⟩
  have ex (s : Finset X) :
      ∃ a b, D.admits S s a ∧ D.admits T s b ∧
      (s ∈ S ∪ T → ∀ h, a h = correction U V s h * b h) ∧
      (s ∈ S ∩ T → greatestPair D.model D.ctmc (correction U V s) a b) := by
    by_cases n : s ∈ S ∩ T
    · obtain ⟨i,j⟩ := mem_inter.mp n
      obtain ⟨a,b,w⟩ := local_max (D := D) (correction_pos _ _ _)
        ((fit.2 s (mem_union_left _ i)).1 i j) (fun c m => k c m s n)
      exact ⟨a,b,by simpa [Law.admits,i] using boundary_accept (D := D) e w.1.1,
        by simpa [Law.admits,j] using boundary_accept (D := D) e w.1.2.1,
        fun _ => w.1.2.2,fun _ => w⟩
    by_cases y : s ∈ S ∪ T
    · obtain ⟨a,b,ha,hb,q⟩ := (Proof.meeting D S T s y _ (correction_pos _ _ _)).mpr (fit.2 _ y)
      exact ⟨a,b,ha,hb,fun _ => q,fun f => (n f).elim⟩
    simp only [mem_union,not_or] at y
    exact ⟨identity,identity,by simp [Law.admits,y.1],by simp [Law.admits,y.2],
      by simp [y.1,y.2],fun f => (n f).elim⟩
  choose a b sa sb p g using ex
  have ha := Law.channels.trimmed (D := D) sa proper
  have hb := Law.channels.trimmed (D := D) sb proper'
  have q := (Proof.contrast _ _ u v S T a b ha hb).mpr ⟨fit.1,p⟩
  refine ⟨_,⟨⟨a,sa,rfl⟩,b,sb,q⟩,?_⟩
  rintro _ ⟨⟨f,x,rfl⟩,l,y,z⟩ t
  have d := ((Proof.contrast _ _ u v S T f l (x.trimmed proper) (y.trimmed proper')).mp z).2
  refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun s i => (((x s).in i).1.1.2 _).le)
    (fun s i => ?_)) (u.2 t).le
  by_cases j : s ∈ T
  · exact ((g s (mem_inter.mpr ⟨i,j⟩)).2 _ _
      ⟨((x s).in i).1,((y s).in j).1,d s (mem_union_left _ i)⟩ _).1
  simp only [factor,d s (mem_union_left _ i),p s (mem_union_left _ i),(y s).out j,
    (sb s).out j,le_refl]

omit [Fintype X] in
lemma add_noise (e : D.strict = false) (c : D.ctmc = true) (ss : T ⊆ S)
    (ha : D.channels S a) (hb : D.channels T b) :
    D.channels S (a*b) ∧ extend (extend U S a) T b = extend U S (a*b) := by
  constructor
  · intro s
    by_cases n : s ∈ T
    · have f := ((ha s).in (ss n)).1
      have g := ((hb s).in n).1
      rw [c] at f g
      simp only [Law.admits,ite_eq_left (ss n)]
      apply boundary_accept e
      rw [c]
      exact cont_mul f g
    have z : a s * b s = a s := by
      funext d
      simp [(hb s).out n,identity]
    rw [Pi.mul_apply,z]
    exact ha s
  funext g
  have z : (∏ s ∈ T, factor s (b s) g) = ∏ s ∈ S, factor s (b s) g :=
    prod_subset ss fun s _ n => by rw [(hb s).out n];rfl
  simp only [extend,z,mul_assoc,← prod_mul_distrib]
  rfl

lemma unique_extension (u : healthy U) (ha : trimmed S a) (hb : trimmed S b)
    (q : extend U S a = extend U S b) : a = b := by
  funext s
  by_cases i : s ∈ S
  · funext h
    apply mul_left_cancel₀ ((split_pos U s).2 h).ne'
    rw [← Proof.extract _ u _ _ ha s (ha.1 s i) h,
      ← Proof.extract _ u _ _ hb s (hb.1 s i) h,q]
  rw [ha.2.1 s i,hb.2.1 s i]

/-- `thm:noise` For continuous time, every common Fourier signal at fixed cores comes
from the greatest one by unique admissible channels on the common free sides. -/
theorem Proof.noise {X : Type} [Fintype X] [DecidableEq X] (D : Law)
    (e : D.strict = false) (c : D.ctmc = true) (S T : Finset (Finset X))
    (proper : ∀ s ∈ S, s.Nonempty) (proper' : ∀ s ∈ T, s.Nonempty)
    (U V : Signal X) (u : healthy U) (v : healthy V) (fit : D.fit S T U V) :
    ∃ Q, IsGreatest (D.slice S U ∩ D.slice T V) Q ∧
      ∀ W, W ∈ D.slice S U ∩ D.slice T V ↔
        ∃! l, D.channels (S ∩ T) l ∧ W = extend Q (S ∩ T) l := by
  obtain ⟨Q,w⟩ := (Proof.greatest D e S T proper proper' U V u v).mpr ⟨fit,by simp [c]⟩
  refine ⟨Q,w,?_⟩
  obtain ⟨⟨a,sa,rfl⟩,b,sb,q⟩ := w.1
  have ha := sa.trimmed proper
  have hb := sb.trimmed proper'
  have h := u.extend S (a := a) (fun s _ => ha.2.2 s)
  have z : ∀ s ∈ S ∩ T, s.Nonempty := fun s m => proper _ (mem_inter.mp m).1
  intro W
  constructor
  · rintro ⟨⟨f,x,rfl⟩,l,y,g⟩
    have d := ((Proof.contrast _ _ u v S T f l (x.trimmed proper) (y.trimmed proper')).mp g).2
    have localEx (s) : ∃ t, D.admits (S ∩ T) s t ∧ f s = a s * t := by
      by_cases i : s ∈ S ∩ T
      · obtain ⟨j,k⟩ := mem_inter.mp i
        have G := greatest_at e u v ha hb sa sb q w j k
        have Z : splitPair D.model D.ctmc (correction U V s) (f s) (l s) :=
          ⟨((x s).in j).1,((y s).in k).1,d s (mem_union_left _ j)⟩
        rw [c] at G Z
        obtain ⟨H,F⟩ := Proof.factors D.model _ (correction_pos _ _ _)
          ((fit.2 s (mem_union_left _ j)).1 j k)
        have eq : a s = peak (correction U V s) := funext fun t =>
          le_antisymm (H.2 _ _ G.1 t).1 (G.2 _ _ H.1 t).1
        obtain ⟨t,⟨A,B,_⟩,_⟩ := (F _ _).mp Z
        refine ⟨t,?_,eq.symm ▸ B⟩
        simp only [Law.admits,ite_eq_left i]
        apply boundary_accept e
        rwa [c]
      refine ⟨identity,by simp [Law.admits,i],?_⟩
      funext t
      simp only [Pi.mul_apply,identity,mul_one]
      by_cases j : s ∈ S
      · have n : s ∉ T := fun k => i (mem_inter.mpr ⟨j,k⟩)
        have E := ((Proof.contrast _ _ u v S T a b ha hb).mp q).2
        rw [d s (mem_union_left _ j),E s (mem_union_left _ j),(sb s).out n,(y s).out n]
      rw [(x s).out j,(sa s).out j]
    choose t P R using localEx
    have I : D.channels (S ∩ T) t := P
    have eq : extend U S f = extend (extend U S a) (S ∩ T) t := by
      rw [(add_noise e c inter_subset_left sa I).2,show f = a*t from funext R]
    refine ⟨t,⟨I,eq⟩,?_⟩
    rintro t' ⟨A,B⟩
    exact unique_extension h (A.trimmed z) (I.trimmed z) (B.symm.trans eq)
  rintro ⟨l,⟨I,rfl⟩,_⟩
  have A := add_noise (U := U) e c inter_subset_left sa I
  have B := add_noise (U := V) e c inter_subset_right sb I
  exact ⟨⟨_,A.1,A.2⟩,_,B.1,by rw [q,B.2]⟩

end
end BoundaryTrees
