module

public import ZmRank6.Defs
public import ZmRank6.Palindromic
public import ZmRank6.UniversalRank6
public import ZmRank6.MRDCode3
public import ZmRank6.GrassmannCount3
public import ZmRank6.ExactPolyZ
public import ZmRank6.ConstructionG4
public import ZmRank6.TruncSum
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

/-!
# Main Disproof Theorems for Rank-6 `Z`-Polynomial Log-Concavity (`ZmRank6`)

Instantiates `F := ZMod 181`, `M₁ := G_{4, 6, 181}`, and `T_n := T(G_{4, 6, 181} ⊕ U_{3, n})`
for `n = 76` and all `n ≥ 76`, closing all three `Challenge.lean` theorems unconditionally.
-/

@[expose] public section

namespace ZmRank6

open ZmRank6.FinMatroid
open ZmRank6.ExactPolyZ
open ZmRank6.ConstructionG4
open ZmRank6.TruncSum

private instance instFactPrime181 : Fact (Nat.Prime 181) := ⟨by norm_num⟩

private theorem zPoly_counterexample_for_n (n : ℕ) (hn : 76 ≤ n) :
    let F := ZMod 181
    let M₁ := G4 F 181
    let M := truncSum M₁ (uniformMatroid 3 n)
    M.IsSimple ∧ M.IsConnected ∧ M.rank = 6 ∧
    (∀ k ≤ 6, 0 < M.zPoly.coeff k) ∧
    (M.zPoly.coeff 2) ^ 2 < M.zPoly.coeff 1 * M.zPoly.coeff 3 := by
  have hcard : Fintype.card (ZMod 181) = 181 := ZMod.card 181
  have hq4 : 4 ≤ Fintype.card (ZMod 181) := by rw [hcard]; decide
  have hM1S : (G4 (ZMod 181) 181).IsSimple := G4_isSimple (ZMod 181) 181
  have hM1r : (G4 (ZMod 181) 181).rank = 4 := G4_rank_eq_four (ZMod 181) 181 hq4
  have hn3 : 3 ≤ n := by omega
  set M := truncSum (G4 (ZMod 181) 181) (uniformMatroid 3 n)
  have hMS : M.IsSimple := truncSum_u3_isSimple _ hM1S hM1r hn3
  have hMC : M.IsConnected := truncSum_u3_isConnected _ hM1S hM1r hn3
  have hMr : M.rank = 6 := truncSum_u3_rank _ hM1r hn3
  have hfl := G4_flags_eq_poly (ZMod 181) 181 hq4
  rw [hcard] at hfl
  simp only [Nat.cast_ofNat] at hfl
  rcases hfl with ⟨hf1, hf2, hf12, hf3, hf13, hf23, hf123⟩
  have hz_flags := truncSum_u3_zPoly_coeffs (G4 (ZMod 181) 181) hM1S hM1r hn3
  dsimp only at hz_flags
  rw [hf1, hf2, hf12, hf3, hf13, hf23, hf123] at hz_flags
  rcases hz_flags with ⟨hz1, hz2, hz3⟩
  change 12 * M.zPoly.coeff 1 = Z1_12 181 (n : ℤ) at hz1
  change 12 * M.zPoly.coeff 2 = Z2_12 181 (n : ℤ) at hz2
  change 12 * M.zPoly.coeff 3 = Z3_12 181 (n : ℤ) at hz3
  have hexact := exact_z_pos_and_turan_of_ge_76 (n : ℤ) (by exact_mod_cast hn)
  rcases hexact with ⟨hp1, hp2, hp3, htur⟩
  have hc1_pos : 0 < M.zPoly.coeff 1 := by omega
  have hc2_pos : 0 < M.zPoly.coeff 2 := by omega
  have hc3_pos : 0 < M.zPoly.coeff 3 := by omega
  have hcoeffs := zPoly_rk6_coeffs M hMS hMr
  have hpos_all : ∀ k ≤ 6, 0 < M.zPoly.coeff k := by
    intro k hk
    interval_cases k
    · rw [hcoeffs.1]; decide
    · exact hc1_pos
    · exact hc2_pos
    · exact hc3_pos
    · rw [hcoeffs.2.2.2.2.1, ← hcoeffs.2.2.1]; exact hc2_pos
    · rw [hcoeffs.2.2.2.2.2.1, ← hcoeffs.2.1]; exact hc1_pos
    · rw [hcoeffs.2.2.2.2.2.2]; decide
  have hturan : (M.zPoly.coeff 2) ^ 2 < M.zPoly.coeff 1 * M.zPoly.coeff 3 := by
    rw [← hz1, ← hz2, ← hz3] at htur
    nlinarith
  exact ⟨hMS, hMC, hMr, hpos_all, hturan⟩

/-- Calibration check on `U_{2, 3}`: `Z_{U_{2,3}}(t) = 1 + 3t + t^2`. -/
theorem zPoly_u23_calibration :
    ∀ (M : FinMatroid (Fin 3)),
      (∀ A : Finset (Fin 3), M.rk A = min 2 A.card) →
      M.zPoly = 1 + 3 * Polynomial.X + Polynomial.X ^ 2 :=
  zPoly_u23_calibration_proof

/-- **Main Theorem 1 (Disproof of `Z`-polynomial log-concavity at rank 6):**
There exists a finite, simple, connected matroid `M` of rank 6 whose `Z`-polynomial has strictly
positive coefficients `z_0, ..., z_6` satisfying `z_2(M)^2 < z_1(M) * z_3(M)`. -/
theorem exists_simple_connected_rank6_zPoly_not_logConcave :
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (M : FinMatroid α),
      M.IsSimple ∧ M.IsConnected ∧ M.rank = 6 ∧
      (∀ k ≤ 6, 0 < M.zPoly.coeff k) ∧
      (M.zPoly.coeff 2) ^ 2 < M.zPoly.coeff 1 * M.zPoly.coeff 3 := by
  refine ⟨Ground (ZMod 181) 181 ⊕ Fin 76, inferInstance, inferInstance,
    truncSum (G4 (ZMod 181) 181) (uniformMatroid 3 76), ?_⟩
  exact zPoly_counterexample_for_n 76 (le_rfl)

/-- **Main Theorem 2 (Infinitely many rank-6 counterexamples):**
For every `N : ℕ`, there exists a finite, simple, connected matroid `M` of rank 6 on at least `N`
elements whose `Z`-polynomial has strictly positive coefficients `z_0, ..., z_6` violating
log-concavity at index `2` (`z_2(M)^2 < z_1(M) * z_3(M)`). -/
theorem infinitely_many_simple_connected_rank6_zPoly_not_logConcave :
    ∀ N : ℕ, ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (M : FinMatroid α),
      N ≤ Fintype.card α ∧ M.IsSimple ∧ M.IsConnected ∧ M.rank = 6 ∧
      (∀ k ≤ 6, 0 < M.zPoly.coeff k) ∧
      (M.zPoly.coeff 2) ^ 2 < M.zPoly.coeff 1 * M.zPoly.coeff 3 := by
  intro N
  let n : ℕ := max 76 N
  have hn76 : 76 ≤ n := le_max_left 76 N
  have hnN : N ≤ n := le_max_right 76 N
  have hcard : N ≤ Fintype.card (Ground (ZMod 181) 181 ⊕ Fin n) := by
    rw [Fintype.card_sum, Fintype.card_fin]
    omega
  refine ⟨Ground (ZMod 181) 181 ⊕ Fin n, inferInstance, inferInstance,
    truncSum (G4 (ZMod 181) 181) (uniformMatroid 3 n), hcard, ?_⟩
  exact zPoly_counterexample_for_n n hn76

end ZmRank6
