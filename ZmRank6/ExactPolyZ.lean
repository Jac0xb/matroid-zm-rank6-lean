module

public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

/-!
# Exact Polynomial Formulas and Taylor Shift Positivity for `T(G_{4, 6, 181} ⊕ U_{3, n})`

1. Defines exact integer Gaussian binomials (`t1, t2, N1, N2, N3`) and `6`-scaled flag `f`-vector
   polynomials `f1_6 .. f123_6` for `G_{4, 6, q}`.
2. Defines exact `12`-scaled `Z`-polynomial coefficients `Z1_12, Z2_12, Z3_12` for
   `T(M₁ ⊕ U_{3, n})` from the `13` nonzero rank-6 flag numbers `s4_12 .. s21_12`.
3. Specializes to `q = 181`, `n = 76 + u` (`0 ≤ u`), proving strictly positive power-basis Taylor
   expansions for `Z1_12, Z2_12, Z3_12` and `Z1_12 * Z3_12 - Z2_12 ^ 2` for every `n ≥ 76`.
-/

@[expose] public section

namespace ZmRank6.ExactPolyZ

/-! ### 1. Exact `6`-Scaled Flag Polynomials for `G_{4, 6, q}` -/

def t1 (q : ℤ) : ℤ := q + 1
def t2 (q : ℤ) : ℤ := q ^ 2 + q + 1
def N1 (q : ℤ) : ℤ := 1 + q + q ^ 2 + q ^ 3 + q ^ 4 + q ^ 5
def N2 (q : ℤ) : ℤ :=
  1 + q + 2 * q ^ 2 + 2 * q ^ 3 + 3 * q ^ 4 + 2 * q ^ 5 + 2 * q ^ 6 + q ^ 7 + q ^ 8
def N3 (q : ℤ) : ℤ :=
  1 + q + 2 * q ^ 2 + 3 * q ^ 3 + 3 * q ^ 4 + 3 * q ^ 5 + 3 * q ^ 6 + 2 * q ^ 7 + q ^ 8 + q ^ 9

def m0 (q : ℤ) : ℤ := q ^ 3
def c2_6 (q : ℤ) : ℤ := 3 * m0 q * (m0 q - 1)
def c3_6 (q : ℤ) : ℤ := m0 q * (m0 q - 1) * (m0 q - 2)

def f1_6 (q : ℤ) : ℤ := 6 * (N1 q + m0 q)
def f2_6 (q : ℤ) : ℤ := 6 * (N2 q + m0 q * N1 q) + c2_6 q
def f12_6 (q : ℤ) : ℤ := 6 * (N2 q * t1 q + 2 * m0 q * N1 q) + 2 * c2_6 q

def cB_6 (q : ℤ) : ℤ := 6 * q ^ 9
def cN_6 (q : ℤ) : ℤ := 6 * (N3 q - q ^ 9)
def cP1e_6 (q : ℤ) : ℤ := 6 * (m0 q * N2 q - q ^ 9 * t2 q)
def cB3_6 (q : ℤ) : ℤ := N1 q * c2_6 q + c3_6 q

def f3_6 (q : ℤ) : ℤ := cB_6 q + cN_6 q + cP1e_6 q + cB3_6 q
def f13_6 (q : ℤ) : ℤ := cB_6 q * (t2 q + 1) + cN_6 q * t2 q + cP1e_6 q * (t1 q + 1) + cB3_6 q * 3
def f23_6 (q : ℤ) : ℤ := cB_6 q * (t2 q + t2 q) + cN_6 q * t2 q + cP1e_6 q * (1 + t1 q) + cB3_6 q * 3
def f123_6 (q : ℤ) : ℤ :=
  cB_6 q * (t2 q * t1 q + 2 * t2 q) + cN_6 q * (t2 q * t1 q) + cP1e_6 q * (t1 q + 2 * t1 q) + cB3_6 q * 6

/-! ### 2. Exact `12`-Scaled Rank-6 Flag Numbers for `T(M₁ ⊕ U_{3, n})` -/

def c2n (n : ℤ) : ℤ := n * (n - 1)

def s4_12 (f1 f2 _f12 f3 _f13 _f23 _f123 n : ℤ) : ℤ :=
  (6 + f3) * 2 + f2 * (2 * n) + f1 * c2n n
def s5_12 (f1 f2 f12 _f3 f13 _f23 _f123 n : ℤ) : ℤ :=
  f13 * 2 + (6 + f2 + f12) * (2 * n) + f1 * c2n n + f1 * (2 * c2n n)
def s6_12 (f1 f2 f12 _f3 _f13 f23 _f123 n : ℤ) : ℤ :=
  f23 * 2 + (f2 + f12) * (2 * n) + (6 + f1) * c2n n + f1 * (2 * c2n n)
def s7_12 (f1 _f2 f12 _f3 _f13 _f23 f123 n : ℤ) : ℤ :=
  f123 * 2 + (3 * f12) * (2 * n) + (6 + 3 * f1) * (2 * c2n n)
def s8_12 (f1 f2 _f12 f3 _f13 _f23 _f123 n : ℤ) : ℤ :=
  (6 + f1) * 2 + f3 * (2 * n) + f2 * c2n n
def s9_12 (f1 f2 f12 f3 f13 _f23 _f123 n : ℤ) : ℤ :=
  (2 * f1) * 2 + (f1 + f3 + f13) * (2 * n) + f12 * c2n n + f2 * (2 * c2n n)
def s12_12 (f1 f2 f12 f3 _f13 f23 _f123 n : ℤ) : ℤ :=
  (f1 + f3) * 2 + (f3 + f23) * (2 * n) + (f1 + f12) * c2n n + f2 * (2 * c2n n)
def s13_12 (f1 f2 f12 _f3 f13 f23 f123 n : ℤ) : ℤ :=
  f13 * 2 + (f1 + f13 + f23 + f123) * (2 * n) + (f1 + f12) * c2n n + (f1 + f2 + 2 * f12) * (2 * c2n n)
def s16_12 (_f1 f2 _f12 f3 _f13 _f23 _f123 n : ℤ) : ℤ :=
  f2 * 2 + 6 * (2 * n) + f3 * c2n n
def s18_12 (f1 f2 f12 f3 f13 f23 _f123 n : ℤ) : ℤ :=
  f2 * 2 + (f1 + f2 + f12) * (2 * n) + (f2 + f3 + f23) * c2n n + f13 * (2 * c2n n)
def s19_12 (f1 f2 f12 f3 f13 _f23 f123 n : ℤ) : ℤ :=
  f12 * 2 + (2 * f1 + 3 * f12) * (2 * n) + f123 * c2n n + (f2 + f3 + 2 * f13) * (2 * c2n n)
def s20_12 (_f1 f2 f12 f3 f13 f23 _f123 n : ℤ) : ℤ :=
  f2 * 2 + (2 * f2 + f3) * (2 * n) + (f12 + f3 + f13) * c2n n + f23 * (2 * c2n n)
def s21_12 (_f1 f2 f12 _f3 f13 f23 f123 n : ℤ) : ℤ :=
  (3 * f2 + 2 * f12 + f13) * (2 * n) + (f12 + 2 * f13) * c2n n + (f12 + f13 + f23 + f123) * (2 * c2n n)

def Z1_12_flags (f1 f2 f12 f3 f13 f23 f123 n : ℤ) : ℤ :=
  s16_12 f1 f2 f12 f3 f13 f23 f123 n

def Z2_12_flags (f1 f2 f12 f3 f13 f23 f123 n : ℤ) : ℤ :=
  s8_12 f1 f2 f12 f3 f13 f23 f123 n -
  s12_12 f1 f2 f12 f3 f13 f23 f123 n +
  s20_12 f1 f2 f12 f3 f13 f23 f123 n

def Z3_12_flags (f1 f2 f12 f3 f13 f23 f123 n : ℤ) : ℤ :=
  s4_12 f1 f2 f12 f3 f13 f23 f123 n -
  s5_12 f1 f2 f12 f3 f13 f23 f123 n -
  s6_12 f1 f2 f12 f3 f13 f23 f123 n +
  s7_12 f1 f2 f12 f3 f13 f23 f123 n +
  s9_12 f1 f2 f12 f3 f13 f23 f123 n -
  s13_12 f1 f2 f12 f3 f13 f23 f123 n +
  s18_12 f1 f2 f12 f3 f13 f23 f123 n -
  s19_12 f1 f2 f12 f3 f13 f23 f123 n +
  s21_12 f1 f2 f12 f3 f13 f23 f123 n

def Z1_12 (q n : ℤ) : ℤ :=
  Z1_12_flags (f1_6 q) (f2_6 q) (f12_6 q) (f3_6 q) (f13_6 q) (f23_6 q) (f123_6 q) n

def Z2_12 (q n : ℤ) : ℤ :=
  Z2_12_flags (f1_6 q) (f2_6 q) (f12_6 q) (f3_6 q) (f13_6 q) (f23_6 q) (f123_6 q) n

def Z3_12 (q n : ℤ) : ℤ :=
  Z3_12_flags (f1_6 q) (f2_6 q) (f12_6 q) (f3_6 q) (f13_6 q) (f23_6 q) (f123_6 q) n

/-! ### 3. Exact Taylor Shift at `q = 181`, `n = 76 + u` (`u ≥ 0`) -/

lemma Z1_12_shift_eq (u : ℤ) :
    Z1_12 181 (76 + u) =
      117469195666130547387181000884 +
      3111903252875053676675432184 * u +
      20608630813742077328976372 * u ^ 2 := by
  unfold Z1_12 Z1_12_flags s16_12 c2n f2_6 f3_6 cB_6 cN_6 cP1e_6 cB3_6 c2_6 c3_6
    m0 t2 N1 N2 N3
  ring

lemma Z2_12_shift_eq (u : ℤ) :
    Z2_12 181 (76 + u) =
      2338097445007913609531255792640 +
      62191663706820070481236116894 * u +
      413508964590821497489620294 * u ^ 2 := by
  unfold Z2_12 Z2_12_flags s8_12 s12_12 s20_12 c2n f1_6 f2_6 f12_6 f3_6 f13_6 f23_6
    cB_6 cN_6 cP1e_6 cB3_6 c2_6 c3_6 m0 t1 t2 N1 N2 N3
  ring

lemma Z3_12_shift_eq (u : ℤ) :
    Z3_12 181 (76 + u) =
      46541040334789598041222818594660 +
      1248283078884931010936228446794 * u +
      8369686616092325459253218946 * u ^ 2 := by
  unfold Z3_12 Z3_12_flags s4_12 s5_12 s6_12 s7_12 s9_12 s13_12 s18_12 s19_12 s21_12 c2n
    f1_6 f2_6 f12_6 f3_6 f13_6 f23_6 f123_6 cB_6 cN_6 cP1e_6 cB3_6 c2_6 c3_6 m0 t1 t2 N1 N2 N3
  ring

lemma turan_144_shift_eq (u : ℤ) :
    Z1_12 181 (76 + u) * Z3_12 181 (76 + u) - Z2_12 181 (76 + u) ^ 2 =
      438911240139645006709710020196421069225081026470419509840 +
      645684022859868639354969193473649029255793660925345783016 * u +
      25412104590469411779777540865645247819675871562624260324 * u ^ 2 +
      337439198767851737795696493353744237031420395094815760 * u ^ 3 +
      1498117700791687780036327332299049317100371880097476 * u ^ 4 := by
  rw [Z1_12_shift_eq, Z2_12_shift_eq, Z3_12_shift_eq]
  ring

theorem exact_z_pos_and_turan_of_ge_76 (n : ℤ) (hn : 76 ≤ n) :
    0 < Z1_12 181 n ∧ 0 < Z2_12 181 n ∧ 0 < Z3_12 181 n ∧
    Z2_12 181 n ^ 2 < Z1_12 181 n * Z3_12 181 n := by
  set u : ℤ := n - 76
  have hu : 0 ≤ u := by omega
  have hne : n = 76 + u := by omega
  rw [hne, Z1_12_shift_eq, Z2_12_shift_eq, Z3_12_shift_eq]
  have htur := turan_144_shift_eq u
  rw [Z1_12_shift_eq, Z2_12_shift_eq, Z3_12_shift_eq] at htur
  refine ⟨by positivity, by positivity, by positivity, ?_⟩
  have hdiff : 0 <
      (117469195666130547387181000884 + 3111903252875053676675432184 * u +
        20608630813742077328976372 * u ^ 2) *
      (46541040334789598041222818594660 + 1248283078884931010936228446794 * u +
        8369686616092325459253218946 * u ^ 2) -
      (2338097445007913609531255792640 + 62191663706820070481236116894 * u +
        413508964590821497489620294 * u ^ 2) ^ 2 := by
    rw [htur]; positivity
  linarith

end ZmRank6.ExactPolyZ
