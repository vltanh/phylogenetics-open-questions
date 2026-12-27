module

public import CuttableEncoding.Defs

set_option autoImplicit false

@[expose] public section

namespace CuttableEncodingProof

open CuttableEncoding

variable {V W X Y : Type} {R : V → V → Prop} {S : W → W → Prop}

def push (G : Graph V) (e : V ≃ W) : Graph W where
  Adj x y := G.Adj (e.symm x) (e.symm y)
  symmetric _ _ p := G.symmetric p
  loopless _ := G.loopless _

def encode (e : V ≃ W) (f : X ≃ Y) (l : X ↪ V) : Y ↪ W :=
  (f.symm.toEmbedding.trans l).trans e.toEmbedding

lemma carry_walk (e : V ≃ W) (a b : V) (w : List V) (p : Walk R a b w)
    (f : ∀ x y, R x y → S (e x) (e y)) : Walk S (e a) (e b) (w.map e) := by
  exact ⟨by simp [p.1],by simp [p.2.1],(List.isChain_map _).mpr (p.2.2.imp f)⟩

lemma carry_degree {v : V} {n : ℕ} (e : V ≃ W) (d : Degree R v n)
    (h : ∀ x y, R x y ↔ S (e x) (e y)) : Degree S (e v) n := by
  obtain ⟨s,m,k⟩ := d
  refine ⟨s.map e.toEmbedding,?_,by simp [k]⟩
  intro w
  obtain ⟨u,rfl⟩ := e.surjective w
  simpa using (m u).trans (h v u)

lemma carry_binary {l : X ↪ V} {j : Y ↪ W} (e : V ≃ W) (f : X ≃ Y)
    (h : ∀ x y, R x y ↔ S (e x) (e y)) (hl : ∀ x, e (l x) = j (f x))
    (b : Binary R l) : Binary S j := by
  have marked (v : V) : Marked l v ↔ Marked j (e v) := by
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨_,(hl x).symm⟩
    rintro ⟨y,hy⟩
    obtain ⟨x,rfl⟩ := f.surjective y
    exact ⟨x,e.injective ((hl x).trans hy)⟩
  refine ⟨?_,?_,?_⟩
  · intro x y
    obtain ⟨a,rfl⟩ := e.surjective x
    obtain ⟨d,rfl⟩ := e.surjective y
    obtain ⟨w,hw⟩ := b.1 a d
    exact ⟨_,carry_walk e a d w hw (fun x y => (h x y).mp)⟩
  · intro w hw
    obtain ⟨v,rfl⟩ := e.surjective w
    exact carry_degree e (b.2.1 _ ((marked v).mpr hw)) h
  intro w hw
  obtain ⟨v,rfl⟩ := e.surjective w
  exact carry_degree e (b.2.2 _ (mt (marked v).mp hw)) h

lemma carry_cuttable (e : V ≃ W) (h : ∀ x y, S x y ↔ R (e.symm x) (e.symm y))
    {q : ℕ} (cut : Cuttable R q) : Cuttable S q := by
  intro m c cyc
  obtain ⟨size,i,ok⟩ := cut m (c.trans e.symm.toEmbedding) (fun i => (h _ _).mp (cyc i))
  refine ⟨size,i,fun j hj => ?_⟩
  obtain ⟨v,hv,nv⟩ := ok j hj
  change R (e.symm _) v at hv
  obtain ⟨w,rfl⟩ := e.symm.surjective v
  refine ⟨w,(h _ _).mpr hv,?_⟩
  rintro ⟨p,hp⟩
  apply nv
  refine ⟨_,carry_walk e.symm _ _ p hp ?_⟩
  intro a b hab
  exact ⟨(h _ _).mp hab.1,by simpa using hab.2⟩

lemma carry_displays {l : X ↪ V} {j : Y ↪ W} {t : Fin 4 ↪ X} {u : Fin 4 ↪ Y}
    (e : V ≃ W) (h : ∀ x y, R x y → S (e x) (e y))
    (hl : ∀ i, e (l (t i)) = j (u i)) (d : DisplaysSplit R l t) : DisplaysSplit S j u := by
  obtain ⟨p,q,hp,hq,apart⟩ := d
  have cy := carry_walk e _ _ p hp.1 h
  have cz := carry_walk e _ _ q hq.1 h
  rw [hl,hl] at cy cz
  refine ⟨_,_,⟨cy,hp.2.map e.injective⟩,⟨cz,hq.2.map e.injective⟩,?_⟩
  intro a ha hb
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
  obtain ⟨w,hw,e0⟩ := List.mem_map.mp hb
  exact apart v hv ((e.injective e0) ▸ hw)

lemma carry_weight (e : V ≃ W) (w : List V) {r : V → V → ℕ} {s : W → W → ℕ}
    (h : ∀ x y, s (e x) (e y) = r x y) : PathWeight s (w.map e) = PathWeight r w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases w with
    | nil => rfl
    | cons b w =>
      simp [PathWeight,h] at ih ⊢
      exact ih

lemma carry_metric {l : X ↪ V} (e : V ≃ W) (f : X ≃ Y)
    (h : ∀ x y, S x y ↔ R (e.symm x) (e.symm y))
    {r : V → V → ℕ} {d : X → X → ℕ} (k : HasWeightedMetric R l r d) :
    HasWeightedMetric S (encode e f l) (fun x y => r (e.symm x) (e.symm y))
      (fun a b => d (f.symm a) (f.symm b)) := by
  refine ⟨fun _ _ => k.1 _ _, fun a b p => k.2.1 _ _ ((h _ _).mp p),fun a b => ?_⟩
  obtain ⟨⟨p,hp,wp⟩,min⟩ := k.2.2 (f.symm a) (f.symm b)
  constructor
  · refine ⟨_,carry_walk e _ _ p hp (S := S) (fun x y => by simp [h]),?_⟩
    rw [carry_weight e p (r := r) (h := by simp),wp]
  intro w hw
  have walk := carry_walk e.symm _ _ w hw (fun x y => (h _ _).mp)
  simp [encode] at walk
  have lower := min _ walk
  exact lower.trans_eq (carry_weight e.symm w (fun _ _ => rfl))

end CuttableEncodingProof
