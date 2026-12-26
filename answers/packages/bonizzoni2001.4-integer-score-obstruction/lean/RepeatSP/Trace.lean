module
public import RepeatSP.Cursor
@[expose] public noncomputable section
namespace RepeatSP
open Finset
open scoped Classical

variable {T : Tags} {w u v y : Word} {n : ℕ}

lemma offset (r : Row u n) (s : Row y n) (f : ℕ → ℕ)
    (free : ∀ c, c < n → f c = 0 → r.x c = s.x c)
    {l b q : ℕ} (last : b ≤ n) (small : bill f l b < q)
    {i j : ℕ} (ia : l ≤ i) (ib : i < b) (ja : l ≤ j) (jb : j < b) :
    r.p j + s.p i < r.p i + s.p j + q := by
  rcases le_total i j with h|h
  · exact (drift r s f free i j h (jb.le.trans last)).trans_lt
      (Nat.add_lt_add_left ((subBill f ia jb.le).trans_lt small) _)
  have e := drift s r f (fun _ a u => (free _ a u).symm) j i h (ib.le.trans last)
  have k := subBill f ja ib.le
  omega

lemma matchLetter (r : Row u n) (s : Row y n) (f : ℕ → ℕ)
    (free : ∀ c, c < n → f c = 0 → r.x c = s.x c)
    {i : ℕ} (hi : i < n) (a : r.x i ≠ 0) (z : f i = 0) :
    s.p i < y.len ∧ y.letter (s.p i) = u.letter (r.p i) := by
  have e := free i hi z
  have ne : s.x i ≠ 0 := e ▸ a
  exact ⟨cursorLT s hi ne,(s.read i hi ne).symm.trans (e.symm.trans (r.read i hi a))⟩

lemma locateCode (P : Packed T v y) (a b c : ℕ)
    (order : a < b)
    (dist : b + T.q < c) (close : c < b + 8*T.q)
    (mark : y.letter a = 1) (sz : b < y.len)
    (live : y.letter b ≠ 1) (also : y.letter c ≠ 1) :
    ∃ k, k ≤ T.copies ∧ a < P.start k + slab T ∧ P.start k + slab T ≤ b := by
  obtain ⟨lo,hi,e1,e2,body,sep,kind⟩ := P.runs b sz live
  have before : a < lo := by
    by_contra! h
    exact body a h (by omega) mark
  rcases kind with small|⟨k,hk,eq⟩
  · have past : hi ≤ c := by omega
    have near : c < hi + slab T := by unfold slab; omega
    exact (also (sep c past near)).elim
  exact ⟨k,hk,by omega,by omega⟩

lemma middle (P : Packed T w u) (r : Row u n) (f : ℕ → ℕ) {j l b : ℕ}
    (hj : j ≤ T.copies) (start : r.p l = P.start j)
    (finish : r.p b = P.start j + span T)
    (last : b ≤ n) (left : l ≤ n) (small : bill f l b < T.q)
    (i : ℕ) (hi : i < T.len) :
    ∃ c, l ≤ c ∧ c < b ∧
      P.start j + slab T + i * slab T + 5*T.q ≤ r.p c ∧
      r.p c < P.start j + slab T + i * slab T + 6*T.q ∧ r.x c ≠ 0 ∧ f c = 0 ∧
      u.letter (r.p c) = T.bit j i := by
  have room := Nat.mul_le_mul_right (slab T) (show i+1 ≤ T.len by omega)
  rw [Nat.succ_mul] at room
  have e : 12*T.q = slab T := rfl
  unfold span stop at finish
  obtain ⟨c,cl,cb,lo,up,nz,z⟩ := hit r f l b
    (P.start j + slab T + i*slab T + 5*T.q) T.q (by omega) (by omega) last left small
  exact ⟨c,cl,cb,lo,by omega,nz,z,P.code _ hj _ hi _ (by omega) (by omega)⟩

theorem synchronize {T : Tags} {w u v y : Word} {n : ℕ}
    (P : Packed T w u) (Q : Packed T v y) (r : Row u n) (s : Row y n) (f : ℕ → ℕ)
    (free : ∀ c, c < n → f c = 0 → r.x c = s.x c)
    (j l b : ℕ) (hj : j ≤ T.copies) (start : r.p l = P.start j)
    (finish : r.p b = P.start j + span T)
    (last : b ≤ n) (left : l ≤ n) (small : bill f l b < T.q)
    (a : ℕ) (al : l ≤ a) (ab : a < b)
    (low : P.start j + 11*T.q ≤ r.p a) (high : r.p a < P.start j + slab T)
    (nz : r.x a ≠ 0) (z : f a = 0) :
    Q.start j ≤ s.p a ∧ s.p a < Q.start j + slab T ∧
    ∀ c, l ≤ c → c < b → P.start j + stop T + 5*T.q ≤ r.p c →
      r.p c < P.start j + stop T + 6*T.q →
      Q.start j + stop T ≤ s.p c ∧ s.p c < Q.start j + span T := by
  have comp := fun {i k : ℕ} => @offset u y n r s f free l b T.q last small i k
  have width := T.width
  have step : slab T = 12*T.q := rfl
  have size : span T = slab T + T.len*slab T + slab T := rfl
  have mark := (matchLetter r s f free (ab.trans_le last) nz z).2.trans
    (P.left j hj _ (by omega) high)
  obtain ⟨d,dl,db,d1,d2,dn,dz⟩ := hit r f l b (P.start j + slab T) T.q
    (by omega) (by omega) last left small
  obtain ⟨ds,de⟩ := matchLetter r s f free (db.trans_le last) dn dz
  have near := P.code j hj 0 width (r.p d) (by simp only [zero_mul];omega)
    (by simp only [zero_mul];omega)
  have dn' : y.letter (s.p d) ≠ 1 := by
    rw [de,near]
    have := T.symbols j 0
    omega
  obtain ⟨e,el,eb,e1,e2,en,ez,em⟩ := middle P r f hj start finish last left small 0 width
  simp only [zero_mul] at e1 e2
  have en' : y.letter (s.p e) ≠ 1 := by
    rw [(matchLetter r s f free (eb.trans_le last) en ez).2,em]
    have := T.symbols j 0
    omega
  have ad : a < d := before r (ab.le.trans last) (by omega)
  have le := cursor s ad.le (db.le.trans last)
  have diff : s.p a ≠ s.p d := by intro eq; rw [eq] at mark; contradiction
  have ca := comp dl db al ab
  have cd := comp dl db el eb
  have ce := comp el eb dl db
  obtain ⟨k,hk,ka,kd⟩ := locateCode Q (s.p a) (s.p d) (s.p e) (by omega)
    (by omega) (by omega) mark ds dn' en'
  have ident : j = k := by
    apply T.unique j k hj hk
    intro i hi
    obtain ⟨c,cl,cb,c1,c2,cn,cz,cm⟩ := middle P r f hj start finish last left small i hi
    have u1 := comp cl cb dl db
    have u2 := comp dl db cl cb
    rw [← cm,← (matchLetter r s f free (cb.trans_le last) cn cz).2,
      Q.code k hk i hi _ (by omega) (by omega)]
  subst k
  refine ⟨by omega,ka,?_⟩
  intro c cl cb c1 c2
  have u1 := comp cl cb dl db
  have u2 := comp dl db cl cb
  unfold span
  constructor <;> omega

end RepeatSP
