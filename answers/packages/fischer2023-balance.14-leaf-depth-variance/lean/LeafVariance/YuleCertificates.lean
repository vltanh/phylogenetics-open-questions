import LeafVariance.Trees

namespace LeafVariance

/-- Polynomial numerator nQ-S² of the variance of leaf depths. -/
def varianceNumerator (x : Stats) : ℚ := x 0 * x 2 - (x 1)^2

def cert11 (x : Stats) : ℚ :=
  ((-140 / 3 : ℚ) * (x 0))

def cert21 (x : Stats) : ℚ :=
  (((-114) * ((x 0) ^ 2)) + (3 * ((x 2) ^ 2)) + (8 * ((x 1) ^ 2)) + (10 * (x 0)) + ((x 0) * (x 4)) + ((-8) * (x 0) * (x 2)) + ((-4) * (x 3) * (x 1)))

def cert22 (x : Stats) : ℚ :=
  (((-110) * (x 0)) + ((-24) * ((x 1) ^ 2)) + ((-14) * ((x 0) ^ 2)) + (24 * (x 0) * (x 2)))

def cert23 (x : Stats) : ℚ :=
  ((48 * (x 0)) + (48 * ((x 0) ^ 2)))

def cert31 (x : Stats) : ℚ :=
  (((-70) * ((x 0) ^ 3)) + ((-38) * (x 0)) + ((-24) * ((x 1) ^ 2)) + ((-16) * ((x 1) ^ 3)) + ((-6) * ((x 2) ^ 2)) + (48 * ((x 0) ^ 2)) + ((-1) * (x 4) * ((x 0) ^ 2)) + ((-24) * (x 2) * ((x 0) ^ 2)) + ((-8) * (x 3) * ((x 0) ^ 2)) + ((-3) * (x 0) * ((x 2) ^ 2)) + ((-2) * (x 0) * (x 4)) + (8 * (x 3) * (x 1)) + (24 * (x 0) * (x 2)) + (24 * (x 0) * ((x 1) ^ 2)) + (4 * (x 0) * (x 3) * (x 1)) + (24 * (x 0) * (x 2) * (x 1)))

def cert32 (x : Stats) : ℚ :=
  (((-150) * ((x 0) ^ 2)) + ((-66) * ((x 0) ^ 3)) + (12 * (x 0)) + (48 * ((x 1) ^ 2)) + ((-48) * (x 0) * (x 2)) + ((-24) * (x 2) * ((x 0) ^ 2)) + (24 * (x 0) * ((x 1) ^ 2)))

def cert33 (x : Stats) : ℚ :=
  (((-144) * ((x 0) ^ 2)) + ((-96) * (x 0)) + ((-48) * ((x 0) ^ 3)))

def cert41 (x : Stats) : ℚ :=
  (((x 1) ^ 4) + (3 * ((x 2) ^ 2)) + (16 * ((x 1) ^ 2)) + (16 * ((x 1) ^ 3)) + (66 * ((x 0) ^ 2)) + (70 * ((x 0) ^ 3)) + ((224 / 3 : ℚ) * (x 0)) + ((x 0) * (x 4)) + ((x 4) * ((x 0) ^ 2)) + (((x 0) ^ 2) * ((x 2) ^ 2)) + ((-24) * (x 0) * ((x 1) ^ 2)) + ((-16) * (x 0) * (x 2)) + ((-4) * (x 3) * (x 1)) + (3 * (x 0) * ((x 2) ^ 2)) + (8 * (x 3) * ((x 0) ^ 2)) + (24 * (x 2) * ((x 0) ^ 2)) + ((-24) * (x 0) * (x 2) * (x 1)) + ((-4) * (x 0) * (x 3) * (x 1)) + ((-2) * (x 0) * (x 2) * ((x 1) ^ 2)))

def cert42 (x : Stats) : ℚ :=
  (((-56) * (x 0)) + ((-24) * ((x 0) ^ 2)) + ((-24) * ((x 1) ^ 2)) + ((-20) * (x 0) * ((x 1) ^ 2)) + ((-4) * ((x 0) ^ 2) * ((x 1) ^ 2)) + (4 * (x 2) * ((x 0) ^ 3)) + (20 * (x 2) * ((x 0) ^ 2)) + (24 * (x 0) * (x 2)))

def cert43 (x : Stats) : ℚ :=
  ((8 * ((x 0) ^ 4)) + (48 * (x 0)) + (48 * ((x 0) ^ 3)) + (88 * ((x 0) ^ 2)))

def cert51 (x : Stats) : ℚ :=
  (4 * (x 0))

def cert52 (x : Stats) : ℚ :=
  (((-1) * ((x 1) ^ 2)) + ((-4) * (x 0)) + ((x 0) * (x 2)))

def cert53 (x : Stats) : ℚ :=
  ((2 * (x 0)) + (2 * ((x 0) ^ 2)))

def delta11 (x : Stats) : Fin 5 → ℚ :=
  ![(-140 / 3 : ℚ),
    0,
    0,
    0,
    0]

theorem point11 (x : Stats) (d : ℚ) :
    cert11 (updateStats x d) = cert11 x +
      ∑ k : Fin 5, delta11 x k * d ^ k.val := by
  norm_num [cert11, delta11, updateStats, Fin.sum_univ_succ] <;> ring

theorem collect11 (x : Stats) :
    (∑ k : Fin 5, delta11 x k * x k) = 1 * cert11 x + (fun _ => 0) x := by
  norm_num [cert11, delta11, Fin.sum_univ_succ] <;> ring

theorem expansion11 (xs : List ℚ) :
    ((splitDepths xs).map (fun ys => cert11 (statistics ys))).sum =
      ((xs.length : ℚ) + 1) * cert11 (statistics xs) +
        (fun _ => 0) (statistics xs) :=
  expansion_certificate cert11 (fun _ => 0) 1 delta11 point11 collect11 xs

def delta21 (x : Stats) : Fin 5 → ℚ :=
  ![((-90) + (x 4) + ((-242) * (x 0)) + ((-8) * (x 3)) + (4 * (x 2)) + (24 * (x 1))),
    (((-24) * (x 0)) + ((-8) * (x 1)) + ((-4) * (x 3)) + (24 * (x 2))),
    (((-24) * (x 1)) + (4 * (x 0)) + (6 * (x 2))),
    (((-4) * (x 1)) + (8 * (x 0))),
    (x 0)]

theorem point21 (x : Stats) (d : ℚ) :
    cert21 (updateStats x d) = cert21 x +
      ∑ k : Fin 5, delta21 x k * d ^ k.val := by
  norm_num [cert21, delta21, updateStats, Fin.sum_univ_succ] <;> ring

theorem collect21 (x : Stats) :
    (∑ k : Fin 5, delta21 x k * x k) = 2 * cert21 x + cert22 x := by
  norm_num [cert21, delta21, cert22, Fin.sum_univ_succ] <;> ring

theorem expansion21 (xs : List ℚ) :
    ((splitDepths xs).map (fun ys => cert21 (statistics ys))).sum =
      ((xs.length : ℚ) + 2) * cert21 (statistics xs) +
        cert22 (statistics xs) :=
  expansion_certificate cert21 cert22 2 delta21 point21 collect21 xs

def delta22 (x : Stats) : Fin 5 → ℚ :=
  ![((-172) + ((-96) * (x 1)) + (20 * (x 0)) + (24 * (x 2))),
    (((-48) * (x 1)) + (96 * (x 0))),
    (24 * (x 0)),
    0,
    0]

theorem point22 (x : Stats) (d : ℚ) :
    cert22 (updateStats x d) = cert22 x +
      ∑ k : Fin 5, delta22 x k * d ^ k.val := by
  norm_num [cert22, delta22, updateStats, Fin.sum_univ_succ] <;> ring

theorem collect22 (x : Stats) :
    (∑ k : Fin 5, delta22 x k * x k) = 2 * cert22 x + cert23 x := by
  norm_num [cert22, delta22, cert23, Fin.sum_univ_succ] <;> ring

theorem expansion22 (xs : List ℚ) :
    ((splitDepths xs).map (fun ys => cert22 (statistics ys))).sum =
      ((xs.length : ℚ) + 2) * cert22 (statistics xs) +
        cert23 (statistics xs) :=
  expansion_certificate cert22 cert23 2 delta22 point22 collect22 xs

def delta23 (x : Stats) : Fin 5 → ℚ :=
  ![(96 + (96 * (x 0))),
    0,
    0,
    0,
    0]

theorem point23 (x : Stats) (d : ℚ) :
    cert23 (updateStats x d) = cert23 x +
      ∑ k : Fin 5, delta23 x k * d ^ k.val := by
  norm_num [cert23, delta23, updateStats, Fin.sum_univ_succ] <;> ring

theorem collect23 (x : Stats) :
    (∑ k : Fin 5, delta23 x k * x k) = 2 * cert23 x + (fun _ => 0) x := by
  norm_num [cert23, delta23, Fin.sum_univ_succ] <;> ring

theorem expansion23 (xs : List ℚ) :
    ((splitDepths xs).map (fun ys => cert23 (statistics ys))).sum =
      ((xs.length : ℚ) + 2) * cert23 (statistics xs) +
        (fun _ => 0) (statistics xs) :=
  expansion_certificate cert23 (fun _ => 0) 2 delta23 point23 collect23 xs

def delta31 (x : Stats) : Fin 5 → ℚ :=
  ![((-102) + ((-276) * ((x 0) ^ 2)) + ((-120) * (x 1)) + ((-72) * ((x 1) ^ 2)) + ((-6) * (x 0)) + ((-3) * (x 4)) + ((-3) * ((x 2) ^ 2)) + (12 * (x 2)) + (16 * (x 3)) + ((-12) * (x 0) * (x 2)) + ((-8) * (x 0) * (x 3)) + ((-2) * (x 0) * (x 4)) + (4 * (x 3) * (x 1)) + (24 * (x 2) * (x 1)) + (152 * (x 0) * (x 1))),
    (((-152) * ((x 0) ^ 2)) + ((-48) * (x 2)) + ((-48) * ((x 1) ^ 2)) + ((-24) * (x 1)) + (12 * (x 3)) + (120 * (x 0)) + (4 * (x 0) * (x 3)) + (168 * (x 0) * (x 1))),
    (((-84) * ((x 0) ^ 2)) + ((-18) * (x 2)) + (12 * (x 0)) + (48 * (x 1)) + ((-6) * (x 0) * (x 2)) + (48 * (x 0) * (x 1))),
    (((-16) * (x 0)) + ((-16) * ((x 0) ^ 2)) + (12 * (x 1)) + (4 * (x 0) * (x 1))),
    (((-1) * ((x 0) ^ 2)) + ((-3) * (x 0)))]

theorem point31 (x : Stats) (d : ℚ) :
    cert31 (updateStats x d) = cert31 x +
      ∑ k : Fin 5, delta31 x k * d ^ k.val := by
  norm_num [cert31, delta31, updateStats, Fin.sum_univ_succ] <;> ring

theorem collect31 (x : Stats) :
    (∑ k : Fin 5, delta31 x k * x k) = 3 * cert31 x + cert32 x := by
  norm_num [cert31, delta31, cert32, Fin.sum_univ_succ] <;> ring

theorem expansion31 (xs : List ℚ) :
    ((splitDepths xs).map (fun ys => cert31 (statistics ys))).sum =
      ((xs.length : ℚ) + 3) * cert31 (statistics xs) +
        cert32 (statistics xs) :=
  expansion_certificate cert31 cert32 3 delta31 point31 collect31 xs

def delta32 (x : Stats) : Fin 5 → ℚ :=
  ![((-60) + ((-594) * (x 0)) + ((-246) * ((x 0) ^ 2)) + ((-72) * (x 2)) + (24 * ((x 1) ^ 2)) + (288 * (x 1)) + ((-48) * (x 0) * (x 2)) + (96 * (x 0) * (x 1))),
    (((-288) * (x 0)) + ((-96) * ((x 0) ^ 2)) + (144 * (x 1)) + (48 * (x 0) * (x 1))),
    (((-72) * (x 0)) + ((-24) * ((x 0) ^ 2))),
    0,
    0]

theorem point32 (x : Stats) (d : ℚ) :
    cert32 (updateStats x d) = cert32 x +
      ∑ k : Fin 5, delta32 x k * d ^ k.val := by
  norm_num [cert32, delta32, updateStats, Fin.sum_univ_succ] <;> ring

theorem collect32 (x : Stats) :
    (∑ k : Fin 5, delta32 x k * x k) = 3 * cert32 x + cert33 x := by
  norm_num [cert32, delta32, cert33, Fin.sum_univ_succ] <;> ring

theorem expansion32 (xs : List ℚ) :
    ((splitDepths xs).map (fun ys => cert32 (statistics ys))).sum =
      ((xs.length : ℚ) + 3) * cert32 (statistics xs) +
        cert33 (statistics xs) :=
  expansion_certificate cert32 cert33 3 delta32 point32 collect32 xs

def delta33 (x : Stats) : Fin 5 → ℚ :=
  ![((-288) + ((-432) * (x 0)) + ((-144) * ((x 0) ^ 2))),
    0,
    0,
    0,
    0]

theorem point33 (x : Stats) (d : ℚ) :
    cert33 (updateStats x d) = cert33 x +
      ∑ k : Fin 5, delta33 x k * d ^ k.val := by
  norm_num [cert33, delta33, updateStats, Fin.sum_univ_succ] <;> ring

theorem collect33 (x : Stats) :
    (∑ k : Fin 5, delta33 x k * x k) = 3 * cert33 x + (fun _ => 0) x := by
  norm_num [cert33, delta33, Fin.sum_univ_succ] <;> ring

theorem expansion33 (xs : List ℚ) :
    ((splitDepths xs).map (fun ys => cert33 (statistics ys))).sum =
      ((xs.length : ℚ) + 3) * cert33 (statistics xs) +
        (fun _ => 0) (statistics xs) :=
  expansion_certificate cert33 (fun _ => 0) 3 delta33 point33 collect33 xs

def delta41 (x : Stats) : Fin 5 → ℚ :=
  ![((728 / 3 : ℚ) + ((-20) * (x 2)) + ((-8) * (x 3)) + (2 * (x 4)) + (4 * ((x 2) ^ 2)) + (8 * ((x 1) ^ 3)) + (92 * ((x 1) ^ 2)) + (112 * (x 1)) + (240 * (x 0)) + (280 * ((x 0) ^ 2)) + ((-168) * (x 0) * (x 1)) + ((-32) * (x 2) * (x 1)) + ((-4) * (x 0) * ((x 1) ^ 2)) + ((-4) * (x 3) * (x 1)) + ((-2) * (x 2) * ((x 1) ^ 2)) + (2 * (x 0) * (x 4)) + (2 * (x 0) * ((x 2) ^ 2)) + (4 * (x 2) * ((x 0) ^ 2)) + (8 * (x 0) * (x 3)) + (12 * (x 0) * (x 2)) + ((-8) * (x 0) * (x 2) * (x 1))),
    (((-112) * (x 0)) + ((-8) * (x 3)) + (4 * ((x 1) ^ 3)) + (24 * (x 2)) + (40 * (x 1)) + (64 * ((x 1) ^ 2)) + (168 * ((x 0) ^ 2)) + ((-208) * (x 0) * (x 1)) + ((-8) * (x 0) * ((x 1) ^ 2)) + ((-4) * (x 0) * (x 3)) + ((-4) * (x 2) * (x 1)) + (8 * (x 0) * (x 2)) + (8 * (x 2) * ((x 0) ^ 2)) + ((-4) * (x 0) * (x 2) * (x 1))),
    (((-24) * (x 1)) + ((-20) * (x 0)) + (4 * ((x 1) ^ 2)) + (12 * (x 2)) + (104 * ((x 0) ^ 2)) + ((-72) * (x 0) * (x 1)) + ((-2) * (x 0) * ((x 1) ^ 2)) + (2 * (x 2) * ((x 0) ^ 2)) + (8 * (x 0) * (x 2))),
    (((-8) * (x 1)) + (8 * (x 0)) + (24 * ((x 0) ^ 2)) + ((-8) * (x 0) * (x 1))),
    ((2 * (x 0)) + (2 * ((x 0) ^ 2)))]

theorem point41 (x : Stats) (d : ℚ) :
    cert41 (updateStats x d) = cert41 x +
      ∑ k : Fin 5, delta41 x k * d ^ k.val := by
  norm_num [cert41, delta41, updateStats, Fin.sum_univ_succ] <;> ring

theorem collect41 (x : Stats) :
    (∑ k : Fin 5, delta41 x k * x k) = 4 * cert41 x + cert42 x := by
  norm_num [cert41, delta41, cert42, Fin.sum_univ_succ] <;> ring

theorem expansion41 (xs : List ℚ) :
    ((splitDepths xs).map (fun ys => cert41 (statistics ys))).sum =
      ((xs.length : ℚ) + 4) * cert41 (statistics xs) +
        cert42 (statistics xs) :=
  expansion_certificate cert41 cert42 4 delta41 point41 collect41 xs

def delta42 (x : Stats) : Fin 5 → ℚ :=
  ![((-176) + ((-192) * (x 1)) + ((-24) * ((x 1) ^ 2)) + ((-8) * (x 0)) + (8 * ((x 0) ^ 3)) + (48 * (x 2)) + (48 * ((x 0) ^ 2)) + ((-112) * (x 0) * (x 1)) + ((-16) * (x 1) * ((x 0) ^ 2)) + ((-8) * (x 0) * ((x 1) ^ 2)) + (12 * (x 2) * ((x 0) ^ 2)) + (52 * (x 0) * (x 2))),
    (((-96) * (x 1)) + (16 * ((x 0) ^ 3)) + (112 * ((x 0) ^ 2)) + (192 * (x 0)) + ((-56) * (x 0) * (x 1)) + ((-8) * (x 1) * ((x 0) ^ 2))),
    ((4 * ((x 0) ^ 3)) + (28 * ((x 0) ^ 2)) + (48 * (x 0))),
    0,
    0]

theorem point42 (x : Stats) (d : ℚ) :
    cert42 (updateStats x d) = cert42 x +
      ∑ k : Fin 5, delta42 x k * d ^ k.val := by
  norm_num [cert42, delta42, updateStats, Fin.sum_univ_succ] <;> ring

theorem collect42 (x : Stats) :
    (∑ k : Fin 5, delta42 x k * x k) = 4 * cert42 x + cert43 x := by
  norm_num [cert42, delta42, cert43, Fin.sum_univ_succ] <;> ring

theorem expansion42 (xs : List ℚ) :
    ((splitDepths xs).map (fun ys => cert42 (statistics ys))).sum =
      ((xs.length : ℚ) + 4) * cert42 (statistics xs) +
        cert43 (statistics xs) :=
  expansion_certificate cert42 cert43 4 delta42 point42 collect42 xs

def delta43 (x : Stats) : Fin 5 → ℚ :=
  ![(192 + (32 * ((x 0) ^ 3)) + (192 * ((x 0) ^ 2)) + (352 * (x 0))),
    0,
    0,
    0,
    0]

theorem point43 (x : Stats) (d : ℚ) :
    cert43 (updateStats x d) = cert43 x +
      ∑ k : Fin 5, delta43 x k * d ^ k.val := by
  norm_num [cert43, delta43, updateStats, Fin.sum_univ_succ] <;> ring

theorem collect43 (x : Stats) :
    (∑ k : Fin 5, delta43 x k * x k) = 4 * cert43 x + (fun _ => 0) x := by
  norm_num [cert43, delta43, Fin.sum_univ_succ] <;> ring

theorem expansion43 (xs : List ℚ) :
    ((splitDepths xs).map (fun ys => cert43 (statistics ys))).sum =
      ((xs.length : ℚ) + 4) * cert43 (statistics xs) +
        (fun _ => 0) (statistics xs) :=
  expansion_certificate cert43 (fun _ => 0) 4 delta43 point43 collect43 xs

def delta51 (x : Stats) : Fin 5 → ℚ :=
  ![4,
    0,
    0,
    0,
    0]

theorem point51 (x : Stats) (d : ℚ) :
    cert51 (updateStats x d) = cert51 x +
      ∑ k : Fin 5, delta51 x k * d ^ k.val := by
  norm_num [cert51, delta51, updateStats, Fin.sum_univ_succ] <;> ring

theorem collect51 (x : Stats) :
    (∑ k : Fin 5, delta51 x k * x k) = 1 * cert51 x + (fun _ => 0) x := by
  norm_num [cert51, delta51, Fin.sum_univ_succ] <;> ring

theorem expansion51 (xs : List ℚ) :
    ((splitDepths xs).map (fun ys => cert51 (statistics ys))).sum =
      ((xs.length : ℚ) + 1) * cert51 (statistics xs) +
        (fun _ => 0) (statistics xs) :=
  expansion_certificate cert51 (fun _ => 0) 1 delta51 point51 collect51 xs

def delta52 (x : Stats) : Fin 5 → ℚ :=
  ![((-6) + (x 2) + ((-4) * (x 1)) + (2 * (x 0))),
    (((-2) * (x 1)) + (4 * (x 0))),
    (x 0),
    0,
    0]

theorem point52 (x : Stats) (d : ℚ) :
    cert52 (updateStats x d) = cert52 x +
      ∑ k : Fin 5, delta52 x k * d ^ k.val := by
  norm_num [cert52, delta52, updateStats, Fin.sum_univ_succ] <;> ring

theorem collect52 (x : Stats) :
    (∑ k : Fin 5, delta52 x k * x k) = 2 * cert52 x + cert53 x := by
  norm_num [cert52, delta52, cert53, Fin.sum_univ_succ] <;> ring

theorem expansion52 (xs : List ℚ) :
    ((splitDepths xs).map (fun ys => cert52 (statistics ys))).sum =
      ((xs.length : ℚ) + 2) * cert52 (statistics xs) +
        cert53 (statistics xs) :=
  expansion_certificate cert52 cert53 2 delta52 point52 collect52 xs

def delta53 (x : Stats) : Fin 5 → ℚ :=
  ![(4 + (4 * (x 0))),
    0,
    0,
    0,
    0]

theorem point53 (x : Stats) (d : ℚ) :
    cert53 (updateStats x d) = cert53 x +
      ∑ k : Fin 5, delta53 x k * d ^ k.val := by
  norm_num [cert53, delta53, updateStats, Fin.sum_univ_succ] <;> ring

theorem collect53 (x : Stats) :
    (∑ k : Fin 5, delta53 x k * x k) = 2 * cert53 x + (fun _ => 0) x := by
  norm_num [cert53, delta53, Fin.sum_univ_succ] <;> ring

theorem expansion53 (xs : List ℚ) :
    ((splitDepths xs).map (fun ys => cert53 (statistics ys))).sum =
      ((xs.length : ℚ) + 2) * cert53 (statistics xs) +
        (fun _ => 0) (statistics xs) :=
  expansion_certificate cert53 (fun _ => 0) 2 delta53 point53 collect53 xs

theorem first_decomposition (x : Stats) :
    varianceNumerator x = cert51 x + cert52 x := by
  simp only [varianceNumerator, cert51, cert52]
  ring

theorem second_decomposition (x : Stats) :
    varianceNumerator x ^ 2 = cert11 x + cert21 x + cert31 x + cert41 x := by
  simp only [varianceNumerator, cert11, cert21, cert31, cert41]
  ring

@[simp] theorem initial11 : cert11 (statistics [0]) = (-140 / 3 : ℚ) := by
  norm_num [cert11, statistics]

@[simp] theorem initial21 : cert21 (statistics [0]) = (-104) := by
  norm_num [cert21, statistics]

@[simp] theorem initial22 : cert22 (statistics [0]) = (-124) := by
  norm_num [cert22, statistics]

@[simp] theorem initial23 : cert23 (statistics [0]) = 96 := by
  norm_num [cert23, statistics]

@[simp] theorem initial31 : cert31 (statistics [0]) = (-60) := by
  norm_num [cert31, statistics]

@[simp] theorem initial32 : cert32 (statistics [0]) = (-204) := by
  norm_num [cert32, statistics]

@[simp] theorem initial33 : cert33 (statistics [0]) = (-288) := by
  norm_num [cert33, statistics]

@[simp] theorem initial41 : cert41 (statistics [0]) = (632 / 3 : ℚ) := by
  norm_num [cert41, statistics]

@[simp] theorem initial42 : cert42 (statistics [0]) = (-80) := by
  norm_num [cert42, statistics]

@[simp] theorem initial43 : cert43 (statistics [0]) = 192 := by
  norm_num [cert43, statistics]

@[simp] theorem initial51 : cert51 (statistics [0]) = 4 := by
  norm_num [cert51, statistics]

@[simp] theorem initial52 : cert52 (statistics [0]) = (-4) := by
  norm_num [cert52, statistics]

@[simp] theorem initial53 : cert53 (statistics [0]) = 4 := by
  norm_num [cert53, statistics]

end LeafVariance
