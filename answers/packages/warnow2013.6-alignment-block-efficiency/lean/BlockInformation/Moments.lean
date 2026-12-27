module
public import BlockInformation.Defs

@[expose] public section
namespace BlockInformationProof
open scoped BigOperators
open BlockInformation Filter

variable {α ι K : Type} [Fintype α] [Fintype ι] [CommRing K]

lemma av_add (p f g : α → K) : av p (fun x => f x + g x) = av p f + av p g := by
  simp [av,mul_add, Finset.sum_add_distrib]
lemma av_left (p f : α → K) (c : K) : av p (fun x => c * f x) = c * av p f := by
  simp only [av,Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
lemma av_right (p f : α → K) (c : K) : av p (fun x => f x * c) = av p f * c := by
  simp [av,Finset.sum_mul,mul_assoc]
lemma av_sum (p : α → K) (f : ι → α → K) :
    av p (fun x => ∑ i, f i x) = ∑ i, av p (f i) := by
  simp only [av, Finset.mul_sum]; exact Finset.sum_comm
lemma av_const {p : α → K} (hp : ∑ x, p x = 1) (c : K) : av p (fun _ => c) = c := by
  simp [av,← Finset.sum_mul,hp]

lemma law_succ (p : α → K) (n : ℕ) (f : (Fin (n+1) → α) → K) :
    av (law p (n+1)) f =
      av p (fun x => av (law p n) (fun y => f (Fin.cons x y))) := by
  unfold av
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => α)),Fintype.sum_prod_type]
  simp [Fin.consEquiv_apply, law, Fin.prod_univ_succ, Finset.mul_sum,mul_assoc]

lemma mass {p : α → K} (hp : ∑ x, p x = 1) (n : ℕ) : ∑ x, law p n x = 1 := by
  induction n with
  | zero => simp [law]
  | succ n ih =>
    simpa [av,← Finset.sum_mul,hp,ih] using law_succ p n (fun _ => 1)

omit [Fintype α] in
lemma tot_cons (f : α → K) (n : ℕ) (x : α) (y : Fin n → α) :
    tot f (Fin.cons x y) = f x + tot f y := by simp [tot,Fin.sum_univ_succ]

variable {p a b c d : α → K}

lemma first (hp : ∑ x, p x = 1) (ha : av p a = 0) (n : ℕ) :
    av (law p n) (tot a) = 0 := by
  induction n with
  | zero => simp [av,tot]
  | succ n ih =>
    rw [law_succ]
    simp only [tot_cons,av_add,av_const (mass hp n),ih,add_zero,ha]

lemma pair (hp : ∑ x, p x = 1) (ha : av p a = 0) (hb : av p b = 0) (n : ℕ) :
    av (law p n) (fun x => tot a x * tot b x) = n * av p (fun x => a x * b x) := by
  induction n with
  | zero => simp [av,tot]
  | succ n ih =>
    rw [law_succ]
    simp only [tot_cons,mul_add,add_mul,av_add,av_const (mass hp n),
      av_left,av_right,first hp ha,first hp hb,ih,zero_mul,mul_zero,add_zero,av_const hp]
    push_cast
    ring

def second (p a b : α → K) : K := av p (fun x => a x * b x)

lemma fourth (hp : ∑ x, p x = 1) (ha : av p a = 0) (hb : av p b = 0)
    (hc : av p c = 0) (hd : av p d = 0) (n : ℕ) :
    av (law p n) (fun x => tot a x * tot b x * tot c x * tot d x) =
      n * av p (fun x => a x * b x * c x * d x) +
      (n : K) * (n - 1 : K) * (second p a b * second p c d +
        second p a c * second p b d + second p a d * second p b c) := by
  induction n with
  | zero => simp [av,tot]
  | succ n ih =>
    have expand (x : α) (y : Fin n → α) :
        tot a (Fin.cons x y) * tot b (Fin.cons x y) *
          tot c (Fin.cons x y) * tot d (Fin.cons x y) =
          (tot a y * tot b y * tot c y * tot d y) +
          a x * (tot b y * tot c y * tot d y) +
          b x * (tot a y * tot c y * tot d y) +
          (a x * b x) * (tot c y * tot d y) +
          c x * (tot a y * tot b y * tot d y) +
          (a x * c x) * (tot b y * tot d y) +
          (b x * c x) * (tot a y * tot d y) +
          (a x * b x * c x) * tot d y +
          d x * (tot a y * tot b y * tot c y) +
          (a x * d x) * (tot b y * tot c y) +
          (b x * d x) * (tot a y * tot c y) +
          (a x * b x * d x) * tot c y +
          (c x * d x) * (tot a y * tot b y) +
          (a x * c x * d x) * tot b y +
          (b x * c x * d x) * tot a y +
          (a x * b x * c x * d x) := by
      simp only [tot_cons]
      ring
    rw [law_succ]
    simp only [expand,av_add,av_const (mass hp n),av_left,av_right,
      first hp ha,first hp hb,first hp hc,first hp hd,
      pair hp ha hb,pair hp ha hc,pair hp ha hd,pair hp hb hc,pair hp hb hd,pair hp hc hd,
      ih,zero_mul,mul_zero,add_zero,av_const hp,ha,hb,hc,hd]
    unfold second
    push_cast
    ring

end BlockInformationProof
