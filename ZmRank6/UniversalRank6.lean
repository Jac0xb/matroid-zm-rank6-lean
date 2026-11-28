module

public import ZmRank6.Palindromic

/-!
# Universal Rank-6 Flag `f`-Vector Formulas for `Z_M(t)`

Derives:
1. Closed forms for `mu` and `klPoly` at ranks `1..5` (specifically `klPoly_rk5_coeff2`).
2. `zPoly_u23_calibration_proof` (`Z_{U_{2,3}}(t) = 1 + 3t + t^2`).
3. `zPoly_rk6_coeffs`: exact universal rank-6 formulas for `z_0, ..., z_6`.
-/

@[expose] public section

open scoped Polynomial BigOperators

namespace ZmRank6.FinMatroid

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ### Flag `f`-Vector Chain Counts -/

noncomputable def c1 (M : FinMatroid α) (F G : Finset α) : ℤ := (M.slice F G 1).card
noncomputable def c2 (M : FinMatroid α) (F G : Finset α) : ℤ := (M.slice F G 2).card
noncomputable def c12 (M : FinMatroid α) (F G : Finset α) : ℤ := ∑ H₂ ∈ M.slice F G 2, M.c1 F H₂
noncomputable def c3 (M : FinMatroid α) (F G : Finset α) : ℤ := (M.slice F G 3).card
noncomputable def c13 (M : FinMatroid α) (F G : Finset α) : ℤ := ∑ H₃ ∈ M.slice F G 3, M.c1 F H₃
noncomputable def c23 (M : FinMatroid α) (F G : Finset α) : ℤ := ∑ H₃ ∈ M.slice F G 3, M.c2 F H₃
noncomputable def c123 (M : FinMatroid α) (F G : Finset α) : ℤ := ∑ H₃ ∈ M.slice F G 3, M.c12 F H₃
noncomputable def c4 (M : FinMatroid α) (F G : Finset α) : ℤ := (M.slice F G 4).card
noncomputable def c14 (M : FinMatroid α) (F G : Finset α) : ℤ := ∑ H₄ ∈ M.slice F G 4, M.c1 F H₄
noncomputable def c24 (M : FinMatroid α) (F G : Finset α) : ℤ := ∑ H₄ ∈ M.slice F G 4, M.c2 F H₄
noncomputable def c124 (M : FinMatroid α) (F G : Finset α) : ℤ := ∑ H₄ ∈ M.slice F G 4, M.c12 F H₄
noncomputable def c34 (M : FinMatroid α) (F G : Finset α) : ℤ := ∑ H₄ ∈ M.slice F G 4, M.c3 F H₄
noncomputable def c134 (M : FinMatroid α) (F G : Finset α) : ℤ := ∑ H₄ ∈ M.slice F G 4, M.c13 F H₄
noncomputable def c234 (M : FinMatroid α) (F G : Finset α) : ℤ := ∑ H₄ ∈ M.slice F G 4, M.c23 F H₄
noncomputable def c1234 (M : FinMatroid α) (F G : Finset α) : ℤ := ∑ H₄ ∈ M.slice F G 4, M.c123 F H₄
noncomputable def c5 (M : FinMatroid α) (F G : Finset α) : ℤ := (M.slice F G 5).card
noncomputable def c15 (M : FinMatroid α) (F G : Finset α) : ℤ := ∑ H₅ ∈ M.slice F G 5, M.c1 F H₅
noncomputable def c25 (M : FinMatroid α) (F G : Finset α) : ℤ := ∑ H₅ ∈ M.slice F G 5, M.c2 F H₅
noncomputable def c125 (M : FinMatroid α) (F G : Finset α) : ℤ := ∑ H₅ ∈ M.slice F G 5, M.c12 F H₅
noncomputable def c35 (M : FinMatroid α) (F G : Finset α) : ℤ := ∑ H₅ ∈ M.slice F G 5, M.c3 F H₅
noncomputable def c135 (M : FinMatroid α) (F G : Finset α) : ℤ := ∑ H₅ ∈ M.slice F G 5, M.c13 F H₅

lemma sum_c1_slice1 (M : FinMatroid α) (F G : Finset α) :
    ∑ H ∈ M.slice F G 1, M.c1 H G = M.c12 F G := by
  simp only [c12, c1, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  exact (M.sum_slice_swap F G 1 2 (by omega) (fun _ _ => (1 : ℤ))).symm

lemma sum_c1_slice2 (M : FinMatroid α) (F G : Finset α) :
    ∑ H ∈ M.slice F G 2, M.c1 H G = M.c23 F G := by
  simp only [c23, c2, c1, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  exact (M.sum_slice_swap F G 2 3 (by omega) (fun _ _ => (1 : ℤ))).symm

lemma sum_c2_slice1 (M : FinMatroid α) (F G : Finset α) :
    ∑ H ∈ M.slice F G 1, M.c2 H G = M.c13 F G := by
  simp only [c13, c1, c2, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  exact (M.sum_slice_swap F G 1 3 (by omega) (fun _ _ => (1 : ℤ))).symm

lemma sum_c3_slice1 (M : FinMatroid α) (F G : Finset α) :
    ∑ H ∈ M.slice F G 1, M.c3 H G = M.c14 F G := by
  simp only [c14, c1, c3, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  exact (M.sum_slice_swap F G 1 4 (by omega) (fun _ _ => (1 : ℤ))).symm

lemma sum_c2_slice2 (M : FinMatroid α) (F G : Finset α) :
    ∑ H ∈ M.slice F G 2, M.c2 H G = M.c24 F G := by
  simp only [c24, c2, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  exact (M.sum_slice_swap F G 2 4 (by omega) (fun _ _ => (1 : ℤ))).symm

lemma sum_c1_slice3 (M : FinMatroid α) (F G : Finset α) :
    ∑ H ∈ M.slice F G 3, M.c1 H G = M.c34 F G := by
  simp only [c34, c3, c1, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  exact (M.sum_slice_swap F G 3 4 (by omega) (fun _ _ => (1 : ℤ))).symm

lemma sum_c2_slice3 (M : FinMatroid α) (F G : Finset α) :
    ∑ H ∈ M.slice F G 3, M.c2 H G = M.c35 F G := by
  simp only [c35, c3, c2, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  exact (M.sum_slice_swap F G 3 5 (by omega) (fun _ _ => (1 : ℤ))).symm

lemma sum_c1_mul_c1_slice2 (M : FinMatroid α) (F G : Finset α) :
    ∑ H₂ ∈ M.slice F G 2, M.c1 F H₂ * M.c1 H₂ G = M.c123 F G := by
  simp only [c123, c12, c1, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  trans ∑ H₂ ∈ M.slice F G 2, ∑ H₃ ∈ M.slice H₂ G 1, ∑ _H₁ ∈ M.slice F H₂ 1, (1 : ℤ)
  · refine Finset.sum_congr rfl fun H₂ _ => ?_
    rw [Finset.mul_sum]; simp [mul_one]
  · rw [← M.sum_slice_swap F G 2 3 (by omega) (fun H₂ _ => ∑ _H₁ ∈ M.slice F H₂ 1, (1 : ℤ))]

lemma sum_c1_mul_c2_slice2 (M : FinMatroid α) (F G : Finset α) :
    ∑ H₂ ∈ M.slice F G 2, M.c1 F H₂ * M.c2 H₂ G = M.c124 F G := by
  calc
    ∑ H₂ ∈ M.slice F G 2, M.c1 F H₂ * M.c2 H₂ G
        = ∑ H₂ ∈ M.slice F G 2, ∑ _H₄ ∈ M.slice H₂ G 2, M.c1 F H₂ := by
          refine Finset.sum_congr rfl fun H₂ _ => ?_
          simp only [c2, Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ = ∑ H₄ ∈ M.slice F G 4, ∑ H₂ ∈ M.slice F H₄ 2, M.c1 F H₂ :=
          (M.sum_slice_swap F G 2 4 (by omega) (fun H₂ _ => M.c1 F H₂)).symm
    _ = M.c124 F G := rfl

lemma sum_c12_slice1 (M : FinMatroid α) (F G : Finset α) :
    ∑ H₁ ∈ M.slice F G 1, M.c12 H₁ G = M.c123 F G := by
  calc
    ∑ H₁ ∈ M.slice F G 1, ∑ H₃ ∈ M.slice H₁ G 2, M.c1 H₁ H₃
      = ∑ H₃ ∈ M.slice F G 3, ∑ H₁ ∈ M.slice F H₃ 1, M.c1 H₁ H₃ :=
        (M.sum_slice_swap F G 1 3 (by omega) (fun H₁ H₃ => M.c1 H₁ H₃)).symm
    _ = ∑ H₃ ∈ M.slice F G 3, M.c12 F H₃ :=
        Finset.sum_congr rfl fun H₃ _ => M.sum_c1_slice1 F H₃

lemma sum_c23_slice1 (M : FinMatroid α) (F G : Finset α) :
    ∑ H₁ ∈ M.slice F G 1, M.c23 H₁ G = M.c134 F G := by
  calc
    ∑ H₁ ∈ M.slice F G 1, ∑ H₄ ∈ M.slice H₁ G 3, M.c2 H₁ H₄
      = ∑ H₄ ∈ M.slice F G 4, ∑ H₁ ∈ M.slice F H₄ 1, M.c2 H₁ H₄ :=
        (M.sum_slice_swap F G 1 4 (by omega) (fun H₁ H₄ => M.c2 H₁ H₄)).symm
    _ = ∑ H₄ ∈ M.slice F G 4, M.c13 F H₄ :=
        Finset.sum_congr rfl fun H₄ _ => M.sum_c2_slice1 F H₄

lemma sum_c14_slice1 (M : FinMatroid α) (F G : Finset α) :
    ∑ H₁ ∈ M.slice F G 1, M.c14 H₁ G = M.c125 F G := by
  calc
    ∑ H₁ ∈ M.slice F G 1, ∑ H₅ ∈ M.slice H₁ G 4, M.c1 H₁ H₅
      = ∑ H₅ ∈ M.slice F G 5, ∑ H₁ ∈ M.slice F H₅ 1, M.c1 H₁ H₅ :=
        (M.sum_slice_swap F G 1 5 (by omega) (fun H₁ H₅ => M.c1 H₁ H₅)).symm
    _ = ∑ H₅ ∈ M.slice F G 5, M.c12 F H₅ :=
        Finset.sum_congr rfl fun H₅ _ => M.sum_c1_slice1 F H₅

lemma sum_c24_slice1 (M : FinMatroid α) (F G : Finset α) :
    ∑ H₁ ∈ M.slice F G 1, M.c24 H₁ G = M.c135 F G := by
  calc
    ∑ H₁ ∈ M.slice F G 1, ∑ H₅ ∈ M.slice H₁ G 4, M.c2 H₁ H₅
      = ∑ H₅ ∈ M.slice F G 5, ∑ H₁ ∈ M.slice F H₅ 1, M.c2 H₁ H₅ :=
        (M.sum_slice_swap F G 1 5 (by omega) (fun H₁ H₅ => M.c2 H₁ H₅)).symm
    _ = ∑ H₅ ∈ M.slice F G 5, M.c13 F H₅ :=
        Finset.sum_congr rfl fun H₅ _ => M.sum_c2_slice1 F H₅

lemma sum_c3_slice2 (M : FinMatroid α) (F G : Finset α) :
    ∑ H₂ ∈ M.slice F G 2, M.c3 H₂ G = M.c25 F G := by
  simp only [c25, c2, c3, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  exact (M.sum_slice_swap F G 2 5 (by omega) (fun _ _ => (1 : ℤ))).symm

private lemma coeff_lin_add (a b : ℤ) :
    (Polynomial.C a + Polynomial.C b * Polynomial.X).coeff 0 = a ∧
    (Polynomial.C a + Polynomial.C b * Polynomial.X).coeff 1 = b ∧
    (Polynomial.C a + Polynomial.C b * Polynomial.X).coeff 2 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul, Polynomial.coeff_X] <;>
    simp

private lemma coeff_lin_add_ext (a b : ℤ) (k : ℕ) :
    (Polynomial.C a + Polynomial.C b * Polynomial.X).coeff k =
      if k = 0 then a else if k = 1 then b else 0 := by
  simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul, Polynomial.coeff_X]
  split_ifs <;> first | omega | simp

private lemma coeff_quad_add_ext (a b c : ℤ) (k : ℕ) :
    (Polynomial.C a + Polynomial.C b * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2).coeff k =
      if k = 0 then a else if k = 1 then b else if k = 2 then c else 0 := by
  simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul, Polynomial.coeff_X,
    Polynomial.coeff_X_pow]
  split_ifs <;> first | omega | simp

/-! ### Ranks 1..5 Closed Forms -/

lemma mu_rk1 (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (hG : M.IsFlat G) (hFG : F ⊆ G) (hd : M.rk G - M.rk F = 1) :
    M.mu F G = -1 := by
  have hlt : F ⊂ G := Finset.ssubset_iff_subset_ne.mpr ⟨hFG, fun h => by subst h; omega⟩
  rw [M.mu_of_lt hF hG hlt, M.sum_interval_erase_top hG hFG hd]
  simp [M.slice_zero hF hFG, M.mu_self hF]

lemma charPoly_rk1 (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (hG : M.IsFlat G) (hFG : F ⊆ G) (hd : M.rk G - M.rk F = 1) :
    M.charPoly F G = Polynomial.X - 1 := by
  unfold charPoly
  rw [M.sum_interval_eq_sum_slices hFG hd]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [M.slice_zero hF hFG, M.slice_top_of_eq hG hFG hd]
  simp [M.mu_self hF, M.mu_rk1 hF hG hFG hd, hd, sub_eq_add_neg]

lemma klPoly_rk1 (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (hG : M.IsFlat G) (hFG : F ⊆ G) (hd : M.rk G - M.rk F = 1) :
    M.klPoly F G = 1 := by
  have hlt : F ⊂ G := Finset.ssubset_iff_subset_ne.mpr ⟨hFG, fun h => by subst h; omega⟩
  rw [M.klPoly_of_lt hF hG hlt, M.sum_interval_erase_bot hF hFG hd, hd]
  have hIco : Finset.Ico 1 (1 + 1) = {1} := by decide
  rw [hIco, Finset.sum_singleton, M.slice_top_of_eq hG hFG hd]
  rw [Finset.sum_singleton, M.charPoly_rk1 hF hG hFG hd, M.klPoly_self hG, mul_one]
  ext k
  rw [Polynomial.coeff_neg, coeff_lowTrunc, Polynomial.coeff_one]
  cases k <;> simp

lemma mu_rk2 (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (hG : M.IsFlat G) (hFG : F ⊆ G) (hd : M.rk G - M.rk F = 2) :
    M.mu F G = M.c1 F G - 1 := by
  have hlt : F ⊂ G := Finset.ssubset_iff_subset_ne.mpr ⟨hFG, fun h => by subst h; omega⟩
  rw [M.mu_of_lt hF hG hlt, M.sum_interval_erase_top hG hFG hd]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [M.slice_zero hF hFG, Finset.sum_singleton, M.mu_self hF]
  have hsum1 : ∑ H ∈ M.slice F G 1, M.mu F H = - M.c1 F G := by
    calc ∑ H ∈ M.slice F G 1, M.mu F H = ∑ _H ∈ M.slice F G 1, (-1 : ℤ) := by
          refine Finset.sum_congr rfl fun H hH => ?_
          rw [mem_slice_iff] at hH
          exact M.mu_rk1 hF hH.1 hH.2.1 (by omega)
      _ = - M.c1 F G := by simp [c1]
  rw [hsum1]; ring

lemma charPoly_rk2 (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (hG : M.IsFlat G) (hFG : F ⊆ G) (hd : M.rk G - M.rk F = 2) :
    M.charPoly F G =
      Polynomial.X ^ 2 - Polynomial.C (M.c1 F G) * Polynomial.X + Polynomial.C (M.c1 F G - 1) := by
  unfold charPoly
  rw [M.sum_interval_eq_sum_slices hFG hd]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [M.slice_zero hF hFG, M.slice_top_of_eq hG hFG hd]
  rw [Finset.sum_singleton, Finset.sum_singleton, M.mu_self hF, M.mu_rk2 hF hG hFG hd, hd]
  have hsum1 : ∑ H ∈ M.slice F G 1, Polynomial.C (M.mu F H) * Polynomial.X ^ (M.rk G - M.rk H) =
      - Polynomial.C (M.c1 F G) * Polynomial.X := by
    calc ∑ H ∈ M.slice F G 1, Polynomial.C (M.mu F H) * Polynomial.X ^ (M.rk G - M.rk H)
          = ∑ _H ∈ M.slice F G 1, (- Polynomial.X : ℤ[X]) := by
            refine Finset.sum_congr rfl fun H hH => ?_
            rw [mem_slice_iff] at hH
            have h1 : M.rk G - M.rk H = 1 := by omega
            rw [M.mu_rk1 hF hH.1 hH.2.1 (by omega), h1]; simp
      _ = - Polynomial.C (M.c1 F G) * Polynomial.X := by
            simp [c1, Finset.sum_const, nsmul_eq_mul]
  rw [hsum1]
  simp only [Nat.sub_self, pow_zero, mul_one, map_one, one_mul]
  ring

lemma klPoly_rk2 (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (hG : M.IsFlat G) (hFG : F ⊆ G) (hd : M.rk G - M.rk F = 2) :
    M.klPoly F G = 1 := by
  have hlt : F ⊂ G := Finset.ssubset_iff_subset_ne.mpr ⟨hFG, fun h => by subst h; omega⟩
  rw [M.klPoly_of_lt hF hG hlt, M.sum_interval_erase_bot hF hFG hd, hd]
  have hIco : Finset.Ico 1 (2 + 1) = {1, 2} := by decide
  rw [hIco, Finset.sum_pair (by decide), M.slice_top_of_eq hG hFG hd, Finset.sum_singleton]
  rw [M.charPoly_rk2 hF hG hFG hd, M.klPoly_self hG, mul_one]
  have hsum1 : ∑ H ∈ M.slice F G 1, M.charPoly F H * M.klPoly H G =
      Polynomial.C (M.c1 F G) * (Polynomial.X - 1) := by
    calc ∑ H ∈ M.slice F G 1, M.charPoly F H * M.klPoly H G
          = ∑ _H ∈ M.slice F G 1, (Polynomial.X - 1 : ℤ[X]) := by
            refine Finset.sum_congr rfl fun H hH => ?_
            rw [mem_slice_iff] at hH
            rw [M.charPoly_rk1 hF hH.1 hH.2.1 (by omega), M.klPoly_rk1 hH.1 hG hH.2.2.1 (by omega), mul_one]
      _ = Polynomial.C (M.c1 F G) * (Polynomial.X - 1) := by
            simp [c1, Finset.sum_const, nsmul_eq_mul]; ring
  rw [hsum1]
  ext k
  rw [Polynomial.coeff_neg, coeff_lowTrunc, Polynomial.coeff_one]
  cases k <;> simp

lemma mu_rk3 (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (hG : M.IsFlat G) (hFG : F ⊆ G) (hd : M.rk G - M.rk F = 3) :
    M.mu F G = -1 + M.c1 F G + M.c2 F G - M.c12 F G := by
  have hlt : F ⊂ G := Finset.ssubset_iff_subset_ne.mpr ⟨hFG, fun h => by subst h; omega⟩
  rw [M.mu_of_lt hF hG hlt, M.sum_interval_erase_top hG hFG hd]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [M.slice_zero hF hFG, Finset.sum_singleton, M.mu_self hF]
  have h1 : ∑ H ∈ M.slice F G 1, M.mu F H = - M.c1 F G := by
    calc ∑ H ∈ M.slice F G 1, M.mu F H = ∑ _H ∈ M.slice F G 1, (-1 : ℤ) :=
          Finset.sum_congr rfl fun H hH => M.mu_rk1 hF ((M.mem_slice_iff).mp hH).1
            ((M.mem_slice_iff).mp hH).2.1 (by have := ((M.mem_slice_iff).mp hH).2.2.2; omega)
      _ = - M.c1 F G := by simp [c1]
  have h2 : ∑ H ∈ M.slice F G 2, M.mu F H = M.c12 F G - M.c2 F G := by
    calc ∑ H ∈ M.slice F G 2, M.mu F H = ∑ H ∈ M.slice F G 2, (M.c1 F H - 1) :=
          Finset.sum_congr rfl fun H hH => M.mu_rk2 hF ((M.mem_slice_iff).mp hH).1
            ((M.mem_slice_iff).mp hH).2.1 (by have := ((M.mem_slice_iff).mp hH).2.2.2; omega)
      _ = M.c12 F G - M.c2 F G := by simp [c12, c2, Finset.sum_sub_distrib]
  rw [h1, h2]; ring

lemma charPoly_rk3_coeff (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (hG : M.IsFlat G) (hFG : F ⊆ G) (hd : M.rk G - M.rk F = 3) :
    (M.charPoly F G).coeff 0 = -1 + M.c1 F G + M.c2 F G - M.c12 F G ∧
    (M.charPoly F G).coeff 1 = M.c12 F G - M.c2 F G ∧
    (M.charPoly F G).coeff 2 = - M.c1 F G := by
  have hcoeff : ∀ k, (M.charPoly F G).coeff k =
      ∑ r ∈ Finset.range 4, ∑ H ∈ M.slice F G r, if M.rk G - M.rk H = k then M.mu F H else 0 := fun k => by
    rw [M.charPoly_coeff F G k, M.sum_interval_eq_sum_slices hFG hd]
  have hle : M.rk F ≤ M.rk G := M.rk_mono hFG
  refine ⟨?_, ?_, ?_⟩
  · rw [hcoeff 0]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have h0 : ∑ H ∈ M.slice F G 0, (if M.rk G - M.rk H = 0 then M.mu F H else 0) = 0 := by
      rw [M.slice_zero hF hFG, Finset.sum_singleton]; simp [show M.rk G - M.rk F ≠ 0 by omega]
    have h1 : ∑ H ∈ M.slice F G 1, (if M.rk G - M.rk H = 0 then M.mu F H else 0) = 0 :=
      Finset.sum_eq_zero fun H hH => by have := ((M.mem_slice_iff).mp hH).2.2.2; simp [show M.rk G - M.rk H ≠ 0 by omega]
    have h2 : ∑ H ∈ M.slice F G 2, (if M.rk G - M.rk H = 0 then M.mu F H else 0) = 0 :=
      Finset.sum_eq_zero fun H hH => by have := ((M.mem_slice_iff).mp hH).2.2.2; simp [show M.rk G - M.rk H ≠ 0 by omega]
    have h3 : ∑ H ∈ M.slice F G 3, (if M.rk G - M.rk H = 0 then M.mu F H else 0) = M.mu F G := by
      rw [M.slice_top_of_eq hG hFG hd, Finset.sum_singleton]; simp
    rw [h0, h1, h2, h3, M.mu_rk3 hF hG hFG hd]; ring
  · rw [hcoeff 1]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have h0 : ∑ H ∈ M.slice F G 0, (if M.rk G - M.rk H = 1 then M.mu F H else 0) = 0 := by
      rw [M.slice_zero hF hFG, Finset.sum_singleton]; simp [show M.rk G - M.rk F ≠ 1 by omega]
    have h1 : ∑ H ∈ M.slice F G 1, (if M.rk G - M.rk H = 1 then M.mu F H else 0) = 0 :=
      Finset.sum_eq_zero fun H hH => by have := ((M.mem_slice_iff).mp hH).2.2.2; simp [show M.rk G - M.rk H ≠ 1 by omega]
    have h2 : ∑ H ∈ M.slice F G 2, (if M.rk G - M.rk H = 1 then M.mu F H else 0) = M.c12 F G - M.c2 F G := by
      calc ∑ H ∈ M.slice F G 2, (if M.rk G - M.rk H = 1 then M.mu F H else 0)
            = ∑ H ∈ M.slice F G 2, (M.c1 F H - 1) := by
              refine Finset.sum_congr rfl fun H hH => ?_
              have hh := (M.mem_slice_iff).mp hH
              simp [show M.rk G - M.rk H = 1 by omega, M.mu_rk2 hF hh.1 hh.2.1 (by omega)]
        _ = M.c12 F G - M.c2 F G := by simp [c12, c2, Finset.sum_sub_distrib]
    have h3 : ∑ H ∈ M.slice F G 3, (if M.rk G - M.rk H = 1 then M.mu F H else 0) = 0 := by
      rw [M.slice_top_of_eq hG hFG hd, Finset.sum_singleton]; simp
    rw [h0, h1, h2, h3]; ring
  · rw [hcoeff 2]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have h0 : ∑ H ∈ M.slice F G 0, (if M.rk G - M.rk H = 2 then M.mu F H else 0) = 0 := by
      rw [M.slice_zero hF hFG, Finset.sum_singleton]; simp [show M.rk G - M.rk F ≠ 2 by omega]
    have h1 : ∑ H ∈ M.slice F G 1, (if M.rk G - M.rk H = 2 then M.mu F H else 0) = - M.c1 F G := by
      calc ∑ H ∈ M.slice F G 1, (if M.rk G - M.rk H = 2 then M.mu F H else 0)
            = ∑ _H ∈ M.slice F G 1, (-1 : ℤ) := by
              refine Finset.sum_congr rfl fun H hH => ?_
              have hh := (M.mem_slice_iff).mp hH
              simp [show M.rk G - M.rk H = 2 by omega, M.mu_rk1 hF hh.1 hh.2.1 (by omega)]
        _ = - M.c1 F G := by simp [c1]
    have h2 : ∑ H ∈ M.slice F G 2, (if M.rk G - M.rk H = 2 then M.mu F H else 0) = 0 :=
      Finset.sum_eq_zero fun H hH => by have := ((M.mem_slice_iff).mp hH).2.2.2; simp [show M.rk G - M.rk H ≠ 2 by omega]
    have h3 : ∑ H ∈ M.slice F G 3, (if M.rk G - M.rk H = 2 then M.mu F H else 0) = 0 := by
      rw [M.slice_top_of_eq hG hFG hd, Finset.sum_singleton]; simp
    rw [h0, h1, h2, h3]; ring

lemma klPoly_rk3 (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (hG : M.IsFlat G) (hFG : F ⊆ G) (hd : M.rk G - M.rk F = 3) :
    M.klPoly F G = 1 + Polynomial.C (M.c2 F G - M.c1 F G) * Polynomial.X := by
  have hlt : F ⊂ G := Finset.ssubset_iff_subset_ne.mpr ⟨hFG, fun h => by subst h; omega⟩
  rw [M.klPoly_of_lt hF hG hlt, M.sum_interval_erase_bot hF hFG hd, hd]
  have hIco : Finset.Ico 1 (3 + 1) = {1, 2, 3} := by decide
  rw [hIco]
  have hsum : ∑ k ∈ ({1, 2, 3} : Finset ℕ), ∑ H ∈ M.slice F G k, M.charPoly F H * M.klPoly H G =
      (∑ H ∈ M.slice F G 1, M.charPoly F H * M.klPoly H G) +
      (∑ H ∈ M.slice F G 2, M.charPoly F H * M.klPoly H G) + M.charPoly F G := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [M.slice_top_of_eq hG hFG hd, Finset.sum_singleton, M.klPoly_self hG, mul_one]
    ring
  rw [hsum]
  have hs1 : ∑ H ∈ M.slice F G 1, M.charPoly F H * M.klPoly H G =
      Polynomial.C (- M.c1 F G) + Polynomial.C (M.c1 F G) * Polynomial.X := by
    calc ∑ H ∈ M.slice F G 1, M.charPoly F H * M.klPoly H G
          = ∑ _H ∈ M.slice F G 1, (Polynomial.X - 1 : ℤ[X]) := by
            refine Finset.sum_congr rfl fun H hH => ?_
            have hh := (M.mem_slice_iff).mp hH
            rw [M.charPoly_rk1 hF hh.1 hh.2.1 (by omega), M.klPoly_rk2 hh.1 hG hh.2.2.1 (by omega), mul_one]
      _ = Polynomial.C (- M.c1 F G) + Polynomial.C (M.c1 F G) * Polynomial.X := by
            simp [c1, Finset.sum_const, nsmul_eq_mul, map_neg]; ring
  have hs2 : ∑ H ∈ M.slice F G 2, M.charPoly F H * M.klPoly H G =
      Polynomial.C (M.c12 F G - M.c2 F G) + Polynomial.C (- M.c12 F G) * Polynomial.X +
        Polynomial.C (M.c2 F G) * Polynomial.X ^ 2 := by
    calc ∑ H ∈ M.slice F G 2, M.charPoly F H * M.klPoly H G
          = ∑ H ∈ M.slice F G 2, (Polynomial.X ^ 2 - Polynomial.C (M.c1 F H) * Polynomial.X + Polynomial.C (M.c1 F H - 1)) := by
            refine Finset.sum_congr rfl fun H hH => ?_
            have hh := (M.mem_slice_iff).mp hH
            rw [M.charPoly_rk2 hF hh.1 hh.2.1 (by omega), M.klPoly_rk1 hh.1 hG hh.2.2.1 (by omega), mul_one]
      _ = Polynomial.C (M.c12 F G - M.c2 F G) + Polynomial.C (- M.c12 F G) * Polynomial.X +
          Polynomial.C (M.c2 F G) * Polynomial.X ^ 2 := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← map_sum,
              Finset.sum_const, nsmul_eq_mul, mul_one]
            simp only [c2, c12, map_sub, map_neg, map_natCast, map_one]
            ring
  have hc3 := M.charPoly_rk3_coeff hF hG hFG hd
  ext k
  rw [Polynomial.coeff_neg, coeff_lowTrunc]
  rw [show (1 + Polynomial.C (M.c2 F G - M.c1 F G) * Polynomial.X) =
      (Polynomial.C 1 + Polynomial.C (M.c2 F G - M.c1 F G) * Polynomial.X) by simp]
  rw [coeff_lin_add_ext]
  match k with
  | 0 =>
    rw [Polynomial.coeff_add, Polynomial.coeff_add, hs1, hs2,
      (coeff_lin_add (-M.c1 F G) (M.c1 F G)).1, coeff_quad_add_ext, hc3.1]
    simp; ring
  | 1 =>
    rw [Polynomial.coeff_add, Polynomial.coeff_add, hs1, hs2,
      (coeff_lin_add (-M.c1 F G) (M.c1 F G)).2.1, coeff_quad_add_ext, hc3.2.1]
    simp; ring
  | k + 2 =>
    simp only [show ¬(k + 2 < (3 + 1) / 2) by omega, ↓reduceIte, neg_zero,
      show ¬(k + 2 = 0) by omega, show ¬(k + 2 = 1) by omega]

lemma mu_rk4 (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (hG : M.IsFlat G) (hFG : F ⊆ G) (hd : M.rk G - M.rk F = 4) :
    M.mu F G = -1 + M.c1 F G + M.c2 F G - M.c12 F G + M.c3 F G - M.c13 F G - M.c23 F G + M.c123 F G := by
  have hlt : F ⊂ G := Finset.ssubset_iff_subset_ne.mpr ⟨hFG, fun h => by subst h; omega⟩
  rw [M.mu_of_lt hF hG hlt, M.sum_interval_erase_top hG hFG hd]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [M.slice_zero hF hFG, Finset.sum_singleton, M.mu_self hF]
  have h1 : ∑ H ∈ M.slice F G 1, M.mu F H = - M.c1 F G := by
    calc ∑ H ∈ M.slice F G 1, M.mu F H = ∑ _H ∈ M.slice F G 1, (-1 : ℤ) :=
          Finset.sum_congr rfl fun H hH => M.mu_rk1 hF ((M.mem_slice_iff).mp hH).1
            ((M.mem_slice_iff).mp hH).2.1 (by have := ((M.mem_slice_iff).mp hH).2.2.2; omega)
      _ = - M.c1 F G := by simp [c1]
  have h2 : ∑ H ∈ M.slice F G 2, M.mu F H = M.c12 F G - M.c2 F G := by
    calc ∑ H ∈ M.slice F G 2, M.mu F H = ∑ H ∈ M.slice F G 2, (M.c1 F H - 1) :=
          Finset.sum_congr rfl fun H hH => M.mu_rk2 hF ((M.mem_slice_iff).mp hH).1
            ((M.mem_slice_iff).mp hH).2.1 (by have := ((M.mem_slice_iff).mp hH).2.2.2; omega)
      _ = M.c12 F G - M.c2 F G := by simp [c12, c2, Finset.sum_sub_distrib]
  have h3 : ∑ H ∈ M.slice F G 3, M.mu F H = - M.c3 F G + M.c13 F G + M.c23 F G - M.c123 F G := by
    calc ∑ H ∈ M.slice F G 3, M.mu F H = ∑ H ∈ M.slice F G 3, (-1 + M.c1 F H + M.c2 F H - M.c12 F H) :=
          Finset.sum_congr rfl fun H hH => M.mu_rk3 hF ((M.mem_slice_iff).mp hH).1
            ((M.mem_slice_iff).mp hH).2.1 (by have := ((M.mem_slice_iff).mp hH).2.2.2; omega)
      _ = - M.c3 F G + M.c13 F G + M.c23 F G - M.c123 F G := by
          simp [c3, c13, c23, c123, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [h1, h2, h3]; ring

lemma charPoly_rk4_coeff (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (hG : M.IsFlat G) (hFG : F ⊆ G) (hd : M.rk G - M.rk F = 4) :
    (M.charPoly F G).coeff 0 = M.mu F G ∧
    (M.charPoly F G).coeff 1 = - M.c3 F G + M.c13 F G + M.c23 F G - M.c123 F G ∧
    (M.charPoly F G).coeff 2 = M.c12 F G - M.c2 F G := by
  have hcoeff : ∀ k, (M.charPoly F G).coeff k =
      ∑ r ∈ Finset.range 5, ∑ H ∈ M.slice F G r, if M.rk G - M.rk H = k then M.mu F H else 0 := fun k => by
    rw [M.charPoly_coeff F G k, M.sum_interval_eq_sum_slices hFG hd]
  have hle : M.rk F ≤ M.rk G := M.rk_mono hFG
  refine ⟨?_, ?_, ?_⟩
  · rw [hcoeff 0]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have z0 : ∑ H ∈ M.slice F G 0, (if M.rk G - M.rk H = 0 then M.mu F H else 0) = 0 := by
      rw [M.slice_zero hF hFG, Finset.sum_singleton]; simp [show M.rk G - M.rk F ≠ 0 by omega]
    have z1 : ∑ H ∈ M.slice F G 1, (if M.rk G - M.rk H = 0 then M.mu F H else 0) = 0 :=
      Finset.sum_eq_zero fun H hH => by have := ((M.mem_slice_iff).mp hH).2.2.2; simp [show M.rk G - M.rk H ≠ 0 by omega]
    have z2 : ∑ H ∈ M.slice F G 2, (if M.rk G - M.rk H = 0 then M.mu F H else 0) = 0 :=
      Finset.sum_eq_zero fun H hH => by have := ((M.mem_slice_iff).mp hH).2.2.2; simp [show M.rk G - M.rk H ≠ 0 by omega]
    have z3 : ∑ H ∈ M.slice F G 3, (if M.rk G - M.rk H = 0 then M.mu F H else 0) = 0 :=
      Finset.sum_eq_zero fun H hH => by have := ((M.mem_slice_iff).mp hH).2.2.2; simp [show M.rk G - M.rk H ≠ 0 by omega]
    have z4 : ∑ H ∈ M.slice F G 4, (if M.rk G - M.rk H = 0 then M.mu F H else 0) = M.mu F G := by
      rw [M.slice_top_of_eq hG hFG hd, Finset.sum_singleton]; simp
    rw [z0, z1, z2, z3, z4]; ring
  · rw [hcoeff 1]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have z0 : ∑ H ∈ M.slice F G 0, (if M.rk G - M.rk H = 1 then M.mu F H else 0) = 0 := by
      rw [M.slice_zero hF hFG, Finset.sum_singleton]; simp [show M.rk G - M.rk F ≠ 1 by omega]
    have z1 : ∑ H ∈ M.slice F G 1, (if M.rk G - M.rk H = 1 then M.mu F H else 0) = 0 :=
      Finset.sum_eq_zero fun H hH => by have := ((M.mem_slice_iff).mp hH).2.2.2; simp [show M.rk G - M.rk H ≠ 1 by omega]
    have z2 : ∑ H ∈ M.slice F G 2, (if M.rk G - M.rk H = 1 then M.mu F H else 0) = 0 :=
      Finset.sum_eq_zero fun H hH => by have := ((M.mem_slice_iff).mp hH).2.2.2; simp [show M.rk G - M.rk H ≠ 1 by omega]
    have z3 : ∑ H ∈ M.slice F G 3, (if M.rk G - M.rk H = 1 then M.mu F H else 0) =
        - M.c3 F G + M.c13 F G + M.c23 F G - M.c123 F G := by
      calc ∑ H ∈ M.slice F G 3, (if M.rk G - M.rk H = 1 then M.mu F H else 0)
            = ∑ H ∈ M.slice F G 3, (-1 + M.c1 F H + M.c2 F H - M.c12 F H) := by
              refine Finset.sum_congr rfl fun H hH => ?_
              have hh := (M.mem_slice_iff).mp hH
              simp [show M.rk G - M.rk H = 1 by omega, M.mu_rk3 hF hh.1 hh.2.1 (by omega)]
        _ = - M.c3 F G + M.c13 F G + M.c23 F G - M.c123 F G := by
              simp [c3, c13, c23, c123, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have z4 : ∑ H ∈ M.slice F G 4, (if M.rk G - M.rk H = 1 then M.mu F H else 0) = 0 := by
      rw [M.slice_top_of_eq hG hFG hd, Finset.sum_singleton]; simp
    rw [z0, z1, z2, z3, z4]; ring
  · rw [hcoeff 2]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have z0 : ∑ H ∈ M.slice F G 0, (if M.rk G - M.rk H = 2 then M.mu F H else 0) = 0 := by
      rw [M.slice_zero hF hFG, Finset.sum_singleton]; simp [show M.rk G - M.rk F ≠ 2 by omega]
    have z1 : ∑ H ∈ M.slice F G 1, (if M.rk G - M.rk H = 2 then M.mu F H else 0) = 0 :=
      Finset.sum_eq_zero fun H hH => by have := ((M.mem_slice_iff).mp hH).2.2.2; simp [show M.rk G - M.rk H ≠ 2 by omega]
    have z2 : ∑ H ∈ M.slice F G 2, (if M.rk G - M.rk H = 2 then M.mu F H else 0) = M.c12 F G - M.c2 F G := by
      calc ∑ H ∈ M.slice F G 2, (if M.rk G - M.rk H = 2 then M.mu F H else 0)
            = ∑ H ∈ M.slice F G 2, (M.c1 F H - 1) := by
              refine Finset.sum_congr rfl fun H hH => ?_
              have hh := (M.mem_slice_iff).mp hH
              simp [show M.rk G - M.rk H = 2 by omega, M.mu_rk2 hF hh.1 hh.2.1 (by omega)]
        _ = M.c12 F G - M.c2 F G := by simp [c12, c2, Finset.sum_sub_distrib]
    have z3 : ∑ H ∈ M.slice F G 3, (if M.rk G - M.rk H = 2 then M.mu F H else 0) = 0 :=
      Finset.sum_eq_zero fun H hH => by have := ((M.mem_slice_iff).mp hH).2.2.2; simp [show M.rk G - M.rk H ≠ 2 by omega]
    have z4 : ∑ H ∈ M.slice F G 4, (if M.rk G - M.rk H = 2 then M.mu F H else 0) = 0 := by
      rw [M.slice_top_of_eq hG hFG hd, Finset.sum_singleton]; simp
    rw [z0, z1, z2, z3, z4]; ring

lemma klPoly_rk4 (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (hG : M.IsFlat G) (hFG : F ⊆ G) (hd : M.rk G - M.rk F = 4) :
    M.klPoly F G = 1 + Polynomial.C (M.c3 F G - M.c1 F G) * Polynomial.X := by
  have hlt : F ⊂ G := Finset.ssubset_iff_subset_ne.mpr ⟨hFG, fun h => by subst h; omega⟩
  rw [M.klPoly_of_lt hF hG hlt, M.sum_interval_erase_bot hF hFG hd, hd]
  have hIco : Finset.Ico 1 (4 + 1) = {1, 2, 3, 4} := by decide
  rw [hIco]
  set rhs := ∑ k ∈ ({1, 2, 3, 4} : Finset ℕ), ∑ H ∈ M.slice F G k, M.charPoly F H * M.klPoly H G
  have hrhs_split : rhs =
      (∑ H ∈ M.slice F G 1, M.charPoly F H * M.klPoly H G) +
      (∑ H ∈ M.slice F G 2, M.charPoly F H * M.klPoly H G) +
      (∑ H ∈ M.slice F G 3, M.charPoly F H * M.klPoly H G) + M.charPoly F G := by
    change ∑ k ∈ ({1, 2, 3, 4} : Finset ℕ), ∑ H ∈ M.slice F G k, M.charPoly F H * M.klPoly H G = _
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, M.slice_top_of_eq hG hFG hd, Finset.sum_singleton, M.klPoly_self hG, mul_one]
    ring
  have hc4 := M.charPoly_rk4_coeff hF hG hFG hd
  have hmu4 := M.mu_rk4 hF hG hFG hd
  have hS1 : (∑ H ∈ M.slice F G 1, M.charPoly F H * M.klPoly H G) =
      Polynomial.C (- M.c1 F G) + Polynomial.C (M.c1 F G - M.c13 F G + M.c12 F G) * Polynomial.X +
        Polynomial.C (M.c13 F G - M.c12 F G) * Polynomial.X ^ 2 := by
    calc ∑ H ∈ M.slice F G 1, M.charPoly F H * M.klPoly H G
          = ∑ H ∈ M.slice F G 1, (Polynomial.C (-1 : ℤ) + Polynomial.C (1 - (M.c2 H G - M.c1 H G)) * Polynomial.X +
              Polynomial.C (M.c2 H G - M.c1 H G) * Polynomial.X ^ 2) := by
            refine Finset.sum_congr rfl fun H hH => ?_
            have hh := (M.mem_slice_iff).mp hH
            rw [M.charPoly_rk1 hF hh.1 hh.2.1 (by omega), M.klPoly_rk3 hh.1 hG hh.2.2.1 (by omega)]
            simp only [map_neg, map_one, map_sub]; ring
      _ = _ := by
            simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← map_sum, Finset.sum_const, nsmul_eq_mul,
              mul_one, Finset.sum_sub_distrib, M.sum_c2_slice1 F G, M.sum_c1_slice1 F G]
            simp only [c1, map_mul, map_neg, map_add, map_sub, map_natCast, map_one]
            ring
  have hS2 : (∑ H ∈ M.slice F G 2, M.charPoly F H * M.klPoly H G) =
      Polynomial.C (M.c12 F G - M.c2 F G) + Polynomial.C (- M.c12 F G) * Polynomial.X +
        Polynomial.C (M.c2 F G) * Polynomial.X ^ 2 := by
    calc ∑ H ∈ M.slice F G 2, M.charPoly F H * M.klPoly H G
          = ∑ H ∈ M.slice F G 2, (Polynomial.C (M.c1 F H - 1) + Polynomial.C (- M.c1 F H) * Polynomial.X +
              Polynomial.C (1 : ℤ) * Polynomial.X ^ 2) := by
            refine Finset.sum_congr rfl fun H hH => ?_
            have hh := (M.mem_slice_iff).mp hH
            rw [M.charPoly_rk2 hF hh.1 hh.2.1 (by omega), M.klPoly_rk2 hh.1 hG hh.2.2.1 (by omega)]
            simp only [map_sub, map_neg, map_one]; ring
      _ = _ := by
            simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← map_sum, Finset.sum_const, nsmul_eq_mul,
              mul_one, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
            simp only [c12, c2, map_neg, map_sub, map_natCast, map_one]
  have h0_3 : (∑ H ∈ M.slice F G 3, M.charPoly F H * M.klPoly H G).coeff 0 =
      - M.c3 F G + M.c13 F G + M.c23 F G - M.c123 F G := by
    rw [Polynomial.finsetSum_coeff]
    calc ∑ H ∈ M.slice F G 3, (M.charPoly F H * M.klPoly H G).coeff 0
          = ∑ H ∈ M.slice F G 3, (-1 + M.c1 F H + M.c2 F H - M.c12 F H) := by
            refine Finset.sum_congr rfl fun H hH => ?_
            have hh := (M.mem_slice_iff).mp hH
            rw [M.klPoly_rk1 hh.1 hG hh.2.2.1 (by omega), mul_one]
            exact (M.charPoly_rk3_coeff hF hh.1 hh.2.1 (by omega)).1
      _ = - M.c3 F G + M.c13 F G + M.c23 F G - M.c123 F G := by
            simp [c3, c13, c23, c123, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1_3 : (∑ H ∈ M.slice F G 3, M.charPoly F H * M.klPoly H G).coeff 1 = M.c123 F G - M.c23 F G := by
    rw [Polynomial.finsetSum_coeff]
    calc ∑ H ∈ M.slice F G 3, (M.charPoly F H * M.klPoly H G).coeff 1
          = ∑ H ∈ M.slice F G 3, (M.c12 F H - M.c2 F H) := by
            refine Finset.sum_congr rfl fun H hH => ?_
            have hh := (M.mem_slice_iff).mp hH
            rw [M.klPoly_rk1 hh.1 hG hh.2.2.1 (by omega), mul_one]
            exact (M.charPoly_rk3_coeff hF hh.1 hh.2.1 (by omega)).2.1
      _ = M.c123 F G - M.c23 F G := by simp [c123, c23, Finset.sum_sub_distrib]
  ext k
  rw [Polynomial.coeff_neg, coeff_lowTrunc]
  rw [show (1 + Polynomial.C (M.c3 F G - M.c1 F G) * Polynomial.X) =
      (Polynomial.C 1 + Polynomial.C (M.c3 F G - M.c1 F G) * Polynomial.X) by simp]
  rw [coeff_lin_add_ext]
  match k with
  | 0 =>
    rw [hrhs_split, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
      hS1, hS2, coeff_quad_add_ext, coeff_quad_add_ext, h0_3, hc4.1, hmu4]
    simp; ring
  | 1 =>
    rw [hrhs_split, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
      hS1, hS2, coeff_quad_add_ext, coeff_quad_add_ext, h1_3, hc4.2.1]
    simp; ring
  | k + 2 =>
    simp only [show ¬(k + 2 < (4 + 1) / 2) by omega, ↓reduceIte, neg_zero,
      show ¬(k + 2 = 0) by omega, show ¬(k + 2 = 1) by omega]

lemma charPoly_rk5_coeff2 (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (_hG : M.IsFlat G) (hFG : F ⊆ G) (hd : M.rk G - M.rk F = 5) :
    (M.charPoly F G).coeff 2 = - M.c3 F G + M.c13 F G + M.c23 F G - M.c123 F G := by
  rw [M.charPoly_coeff F G 2, M.sum_interval_eq_sum_slices hFG hd]
  have z_skip : ∀ (r : ℕ), r ≤ 5 → 5 - r ≠ 2 →
      ∑ H ∈ M.slice F G r, (if M.rk G - M.rk H = 2 then M.mu F H else 0) = 0 := fun r _ hne =>
    Finset.sum_eq_zero fun H hH => by have := ((M.mem_slice_iff).mp hH).2.2.2; simp [show M.rk G - M.rk H ≠ 2 by omega]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    z_skip 0 (by omega) (by omega), z_skip 1 (by omega) (by omega),
    z_skip 2 (by omega) (by omega), z_skip 4 (by omega) (by omega),
    z_skip 5 (by omega) (by omega), add_zero]
  calc ∑ H ∈ M.slice F G 3, (if M.rk G - M.rk H = 2 then M.mu F H else 0)
        = ∑ H ∈ M.slice F G 3, (-1 + M.c1 F H + M.c2 F H - M.c12 F H) := by
          refine Finset.sum_congr rfl fun H hH => ?_
          have hh := (M.mem_slice_iff).mp hH
          simp [show M.rk G - M.rk H = 2 by omega, M.mu_rk3 hF hh.1 hh.2.1 (by omega)]
    _ = - M.c3 F G + M.c13 F G + M.c23 F G - M.c123 F G := by
          simp [c3, c13, c23, c123, Finset.sum_add_distrib, Finset.sum_sub_distrib]

lemma klPoly_rk5_coeff2 (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (hG : M.IsFlat G) (hFG : F ⊆ G) (hd : M.rk G - M.rk F = 5) :
    (M.klPoly F G).coeff 2 =
      - M.c2 F G + M.c12 F G + M.c3 F G - M.c23 F G - M.c14 F G + M.c24 F G := by
  have hlt : F ⊂ G := Finset.ssubset_iff_subset_ne.mpr ⟨hFG, fun h => by subst h; omega⟩
  rw [M.klPoly_of_lt hF hG hlt, M.sum_interval_erase_bot hF hFG hd, hd,
    Polynomial.coeff_neg, coeff_lowTrunc]
  simp only [show (2 : ℕ) < (5 + 1) / 2 by decide, ↓reduceIte]
  have hIco : Finset.Ico 1 (5 + 1) = {1, 2, 3, 4, 5} := by decide
  rw [hIco]
  set S1 := ∑ H ∈ M.slice F G 1, M.charPoly F H * M.klPoly H G
  set S2 := ∑ H ∈ M.slice F G 2, M.charPoly F H * M.klPoly H G
  set S3 := ∑ H ∈ M.slice F G 3, M.charPoly F H * M.klPoly H G
  set S4 := ∑ H ∈ M.slice F G 4, M.charPoly F H * M.klPoly H G
  have hrhs : (∑ k ∈ ({1, 2, 3, 4, 5} : Finset ℕ), ∑ H ∈ M.slice F G k, M.charPoly F H * M.klPoly H G) =
      S1 + S2 + S3 + S4 + M.charPoly F G := by
    change ∑ k ∈ ({1, 2, 3, 4, 5} : Finset ℕ), ∑ H ∈ M.slice F G k, M.charPoly F H * M.klPoly H G = _
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton,
      M.slice_top_of_eq hG hFG hd, Finset.sum_singleton, M.klPoly_self hG, mul_one]
    ring
  rw [hrhs, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add]
  have hS1 : S1.coeff 2 = M.c14 F G - M.c12 F G := by
    rw [Polynomial.finsetSum_coeff]
    calc ∑ H ∈ M.slice F G 1, (M.charPoly F H * M.klPoly H G).coeff 2
          = ∑ H ∈ M.slice F G 1, (M.c3 H G - M.c1 H G) := by
            refine Finset.sum_congr rfl fun H hH => ?_
            have hh := (M.mem_slice_iff).mp hH
            rw [M.charPoly_rk1 hF hh.1 hh.2.1 (by omega), M.klPoly_rk4 hh.1 hG hh.2.2.1 (by omega)]
            have hq : (Polynomial.X - 1) * (1 + Polynomial.C (M.c3 H G - M.c1 H G) * Polynomial.X) =
                Polynomial.C (-1 : ℤ) + Polynomial.C (1 - (M.c3 H G - M.c1 H G)) * Polynomial.X +
                  Polynomial.C (M.c3 H G - M.c1 H G) * Polynomial.X ^ 2 := by
              simp only [map_neg, map_one, map_sub]; ring
            rw [hq, coeff_quad_add_ext]; simp
      _ = M.c14 F G - M.c12 F G := by
            simp only [Finset.sum_sub_distrib, M.sum_c3_slice1 F G, M.sum_c1_slice1 F G]
  have hS2 : S2.coeff 2 = M.c2 F G - M.c124 F G + M.c123 F G := by
    rw [Polynomial.finsetSum_coeff]
    calc ∑ H ∈ M.slice F G 2, (M.charPoly F H * M.klPoly H G).coeff 2
          = ∑ H ∈ M.slice F G 2, (1 - M.c1 F H * M.c2 H G + M.c1 F H * M.c1 H G) := by
            refine Finset.sum_congr rfl fun H hH => ?_
            have hh := (M.mem_slice_iff).mp hH
            rw [M.charPoly_rk2 hF hh.1 hh.2.1 (by omega), M.klPoly_rk3 hh.1 hG hh.2.2.1 (by omega)]
            have hq : (Polynomial.X ^ 2 - Polynomial.C (M.c1 F H) * Polynomial.X + Polynomial.C (M.c1 F H - 1)) *
                  (1 + Polynomial.C (M.c2 H G - M.c1 H G) * Polynomial.X) =
                Polynomial.C (M.c1 F H - 1) +
                  Polynomial.C (-M.c1 F H + (M.c1 F H - 1) * (M.c2 H G - M.c1 H G)) * Polynomial.X +
                  Polynomial.C (1 - M.c1 F H * (M.c2 H G - M.c1 H G)) * Polynomial.X ^ 2 +
                  Polynomial.C (M.c2 H G - M.c1 H G) * Polynomial.X ^ 3 := by
              simp only [map_sub, map_add, map_neg, map_mul, map_one]; ring
            rw [hq, Polynomial.coeff_add, coeff_quad_add_ext, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
            simp
            ring
      _ = M.c2 F G - M.c124 F G + M.c123 F G := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
              M.sum_c1_mul_c2_slice2 F G, M.sum_c1_mul_c1_slice2 F G]
            simp only [c2, mul_one]
  have hS3 : S3.coeff 2 = - M.c13 F G := by
    rw [Polynomial.finsetSum_coeff]
    calc ∑ H ∈ M.slice F G 3, (M.charPoly F H * M.klPoly H G).coeff 2
          = ∑ H ∈ M.slice F G 3, (- M.c1 F H) := by
            refine Finset.sum_congr rfl fun H hH => ?_
            have hh := (M.mem_slice_iff).mp hH
            rw [M.klPoly_rk2 hh.1 hG hh.2.2.1 (by omega), mul_one]
            exact (M.charPoly_rk3_coeff hF hh.1 hh.2.1 (by omega)).2.2
      _ = - M.c13 F G := by simp [c13, Finset.sum_neg_distrib]
  have hS4 : S4.coeff 2 = M.c124 F G - M.c24 F G := by
    rw [Polynomial.finsetSum_coeff]
    calc ∑ H ∈ M.slice F G 4, (M.charPoly F H * M.klPoly H G).coeff 2
          = ∑ H ∈ M.slice F G 4, (M.c12 F H - M.c2 F H) := by
            refine Finset.sum_congr rfl fun H hH => ?_
            have hh := (M.mem_slice_iff).mp hH
            rw [M.klPoly_rk1 hh.1 hG hh.2.2.1 (by omega), mul_one]
            exact (M.charPoly_rk4_coeff hF hh.1 hh.2.1 (by omega)).2.2
      _ = M.c124 F G - M.c24 F G := by simp [c124, c24, Finset.sum_sub_distrib]
  have hC5 := M.charPoly_rk5_coeff2 hF hG hFG hd
  rw [hS1, hS2, hS3, hS4, hC5]; ring

/-! ### Calibration Theorem (`Z_{U_{2,3}}(t) = 1 + 3t + t^2`) -/

theorem zPoly_u23_calibration_proof (M : FinMatroid (Fin 3))
    (hrk : ∀ A : Finset (Fin 3), M.rk A = min 2 A.card) :
    M.zPoly = 1 + 3 * Polynomial.X + Polynomial.X ^ 2 := by
  have hS : M.IsSimple := fun A hA => by rw [hrk A]; omega
  have hrank : M.rank = 2 := by
    change M.rk Finset.univ = 2; rw [hrk, Finset.card_univ, Fintype.card_fin]; decide
  have hbot : M.botFlat = ∅ := M.botFlat_eq_empty_of_isSimple hS
  have hF0 : M.IsFlat ∅ := M.isFlat_empty_of_isSimple hS
  have hG : M.IsFlat Finset.univ := M.isFlat_univ
  have hc2 : M.zPoly.coeff 2 = 1 := by
    unfold zPoly
    rw [hbot, M.rk_empty, Polynomial.finsetSum_coeff,
      M.sum_interval_eq_sum_slices (d := 2) (Finset.empty_subset _)
        (by change M.rank - M.rk ∅ = 2; rw [M.rk_empty, Nat.sub_zero, hrank])]
    simp only [Nat.sub_zero, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have s0 : ∑ F ∈ M.slice ∅ Finset.univ 0, (Polynomial.X ^ M.rk F * M.klPoly F Finset.univ).coeff 2 = 0 := by
      rw [M.slice_zero hF0 (Finset.empty_subset _), Finset.sum_singleton, M.rk_empty, pow_zero, one_mul]
      exact M.klPoly_coeff_eq_zero_of_ge_half hF0 hG
        (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.empty_subset _, fun h => by
          have h2 : M.rk Finset.univ = 2 := hrank
          rw [← h, M.rk_empty] at h2; omega⟩)
        (by change (M.rank - M.rk ∅ + 1) / 2 ≤ 2; rw [M.rk_empty, hrank]; decide)
    have s1 : ∑ F ∈ M.slice ∅ Finset.univ 1, (Polynomial.X ^ M.rk F * M.klPoly F Finset.univ).coeff 2 = 0 := by
      refine Finset.sum_eq_zero fun F hF => ?_
      have hh := (M.mem_slice_iff).mp hF
      have hr1 : M.rk F = 1 := by rw [hh.2.2.2, M.rk_empty]
      rw [hr1, pow_one, M.klPoly_rk1 hh.1 hG hh.2.2.1 (by change M.rank - M.rk F = 1; omega), mul_one]
      simp [Polynomial.coeff_X]
    have s2 : ∑ F ∈ M.slice ∅ Finset.univ 2, (Polynomial.X ^ M.rk F * M.klPoly F Finset.univ).coeff 2 = 1 := by
      rw [M.slice_top_of_eq hG (Finset.empty_subset _)
        (by change M.rank - M.rk ∅ = 2; rw [M.rk_empty, Nat.sub_zero, hrank]),
        Finset.sum_singleton, M.klPoly_self hG, mul_one]
      change (Polynomial.X ^ M.rank).coeff 2 = 1
      rw [hrank, Polynomial.coeff_X_pow]
      simp
    rw [s0, s1, s2]; ring
  have hc1 : M.zPoly.coeff 1 = 3 := by
    unfold zPoly
    rw [hbot, M.rk_empty, Polynomial.finsetSum_coeff,
      M.sum_interval_eq_sum_slices (d := 2) (Finset.empty_subset _)
        (by change M.rank - M.rk ∅ = 2; rw [M.rk_empty, Nat.sub_zero, hrank])]
    simp only [Nat.sub_zero, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have s0 : ∑ F ∈ M.slice ∅ Finset.univ 0, (Polynomial.X ^ M.rk F * M.klPoly F Finset.univ).coeff 1 = 0 := by
      rw [M.slice_zero hF0 (Finset.empty_subset _), Finset.sum_singleton, M.rk_empty, pow_zero, one_mul]
      exact M.klPoly_coeff_eq_zero_of_ge_half hF0 hG
        (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.empty_subset _, fun h => by
          have h2 : M.rk Finset.univ = 2 := hrank
          rw [← h, M.rk_empty] at h2; omega⟩)
        (by change (M.rank - M.rk ∅ + 1) / 2 ≤ 1; rw [M.rk_empty, hrank])
    have s2 : ∑ F ∈ M.slice ∅ Finset.univ 2, (Polynomial.X ^ M.rk F * M.klPoly F Finset.univ).coeff 1 = 0 := by
      rw [M.slice_top_of_eq hG (Finset.empty_subset _)
        (by change M.rank - M.rk ∅ = 2; rw [M.rk_empty, Nat.sub_zero, hrank]),
        Finset.sum_singleton, M.klPoly_self hG, mul_one]
      change (Polynomial.X ^ M.rank).coeff 1 = 0
      rw [hrank, Polynomial.coeff_X_pow]
      simp
    have hmem1 : ∀ F : Finset (Fin 3), F ∈ M.slice ∅ Finset.univ 1 ↔ F.card = 1 := by
      intro F
      rw [mem_slice_iff, M.rk_empty, zero_add]
      constructor
      · intro ⟨_, _, _, hrkF⟩
        have hle : F.card ≤ 1 := by
          by_contra hgt
          obtain ⟨S, hSF, hScard⟩ := Finset.exists_subset_card_eq (by omega : 2 ≤ F.card)
          have := M.rk_mono hSF
          rw [hrk S] at this
          omega
        have := M.rk_le_card F
        omega
      · intro hcard
        refine ⟨fun x hx => ?_, Finset.empty_subset _, Finset.subset_univ _, ?_⟩
        · rw [hrk F, hrk (insert x F), Finset.card_insert_of_notMem hx, hcard]; omega
        · rw [hrk F, hcard]; decide
    have s1_eq : (∑ F ∈ M.slice ∅ Finset.univ 1, (Polynomial.X ^ M.rk F * M.klPoly F Finset.univ).coeff 1) =
        ((M.slice ∅ Finset.univ 1).card : ℤ) := by
      calc ∑ F ∈ M.slice ∅ Finset.univ 1, (Polynomial.X ^ M.rk F * M.klPoly F Finset.univ).coeff 1
            = ∑ _F ∈ M.slice ∅ Finset.univ 1, (1 : ℤ) := by
              refine Finset.sum_congr rfl fun F hF => ?_
              have hh := (M.mem_slice_iff).mp hF
              have hr1 : M.rk F = 1 := by rw [hh.2.2.2, M.rk_empty]
              rw [hr1, pow_one, M.klPoly_rk1 hh.1 hG hh.2.2.1 (by change M.rank - M.rk F = 1; omega), mul_one,
                Polynomial.coeff_X]
              simp
        _ = ((M.slice ∅ Finset.univ 1).card : ℤ) := by simp
    have hcard1 : (M.slice ∅ Finset.univ 1).card = 3 := by
      have heq : M.slice ∅ Finset.univ 1 = (Finset.univ : Finset (Fin 3)).image (fun x => {x}) := by
        ext F
        rw [hmem1, Finset.mem_image]
        constructor
        · intro h1; obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1; exact ⟨x, Finset.mem_univ x, rfl⟩
        · rintro ⟨x, _, rfl⟩; simp
      rw [heq, Finset.card_image_of_injective _ (fun x y h => by simpa using h), Finset.card_fin]
    rw [s0, s2, s1_eq, hcard1]; norm_num
  have hc0 : M.zPoly.coeff 0 = 1 := by
    have := M.zPoly_coeff_symm hS (k := 0) (by omega)
    rw [hrank, Nat.sub_zero, hc2] at this
    exact this.symm
  have hpoly_eq : (1 + 3 * Polynomial.X + Polynomial.X ^ 2 : ℤ[X]) =
      Polynomial.C 1 + Polynomial.C 3 * Polynomial.X + Polynomial.C 1 * Polynomial.X ^ 2 := by
    simp only [map_one, map_ofNat, one_mul]
  rw [hpoly_eq]
  ext k
  rw [coeff_quad_add_ext]
  rcases k with _ | _ | _ | k
  · simp [hc0]
  · simp [hc1]
  · simp [hc2]
  · have hgt : M.zPoly.coeff (k + 3) = 0 := M.zPoly_coeff_eq_zero_of_gt hS (by omega)
    rw [hgt]
    simp

/-! ### Universal Rank-6 Formulas for `z_0, ..., z_6` -/

theorem zPoly_rk6_coeffs (M : FinMatroid α) (hS : M.IsSimple) (hrank : M.rank = 6) :
    M.zPoly.coeff 0 = 1 ∧
    M.zPoly.coeff 1 = M.c5 ∅ Finset.univ ∧
    M.zPoly.coeff 2 = M.c4 ∅ Finset.univ - M.c34 ∅ Finset.univ + M.c35 ∅ Finset.univ ∧
    M.zPoly.coeff 3 =
      M.c3 ∅ Finset.univ - M.c13 ∅ Finset.univ - M.c23 ∅ Finset.univ + M.c123 ∅ Finset.univ +
      M.c14 ∅ Finset.univ - M.c134 ∅ Finset.univ + M.c25 ∅ Finset.univ - M.c125 ∅ Finset.univ +
      M.c135 ∅ Finset.univ ∧
    M.zPoly.coeff 4 = M.c4 ∅ Finset.univ - M.c34 ∅ Finset.univ + M.c35 ∅ Finset.univ ∧
    M.zPoly.coeff 5 = M.c5 ∅ Finset.univ ∧
    M.zPoly.coeff 6 = 1 := by
  have hbot : M.botFlat = ∅ := M.botFlat_eq_empty_of_isSimple hS
  have hG : M.IsFlat Finset.univ := M.isFlat_univ
  have hd : M.rank - M.rk ∅ = 6 := by rw [hrank, M.rk_empty]
  have hz_sum : ∀ k, M.zPoly.coeff k =
      ∑ r ∈ Finset.range 7, ∑ F ∈ M.slice ∅ Finset.univ r,
        (Polynomial.X ^ M.rk F * M.klPoly F Finset.univ).coeff k := by
    intro k
    unfold zPoly
    rw [hbot, M.rk_empty, Polynomial.finsetSum_coeff]
    rw [M.sum_interval_eq_sum_slices (Finset.empty_subset Finset.univ) hd]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun F _ => by simp
  have hterm_coeff : ∀ (r k : ℕ) (F : Finset α), F ∈ M.slice ∅ Finset.univ r →
      (Polynomial.X ^ M.rk F * M.klPoly F Finset.univ).coeff k =
        if r ≤ k then (M.klPoly F Finset.univ).coeff (k - r) else 0 := by
    intro r k F hF
    have hh := (M.mem_slice_iff).mp hF
    have hrk : M.rk F = r := by rw [hh.2.2.2, M.rk_empty, zero_add]
    rw [hrk, Polynomial.coeff_X_pow_mul']
  have hz6 : M.zPoly.coeff 6 = 1 := by
    rw [hz_sum 6]
    have z_lt : ∀ r ≤ 5, ∑ F ∈ M.slice ∅ Finset.univ r,
        (Polynomial.X ^ M.rk F * M.klPoly F Finset.univ).coeff 6 = 0 := by
      intro r hr
      refine Finset.sum_eq_zero fun F hF => ?_
      rw [hterm_coeff r 6 F hF, if_pos (by omega)]
      have hh := (M.mem_slice_iff).mp hF
      have hrk : M.rk F = r := by rw [hh.2.2.2, M.rk_empty, zero_add]
      have hlt : F ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_univ _, fun heq => by rw [heq] at hrk; change M.rank = r at hrk; omega⟩
      exact M.klPoly_coeff_eq_zero_of_ge_half hh.1 hG hlt (by change (M.rank - M.rk F + 1) / 2 ≤ 6 - r; omega)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [z_lt 0 (by omega), z_lt 1 (by omega), z_lt 2 (by omega), z_lt 3 (by omega),
      z_lt 4 (by omega), z_lt 5 (by omega), M.slice_top_of_eq hG (Finset.empty_subset _) hd,
      Finset.sum_singleton, M.klPoly_self hG, mul_one]
    change 0 + 0 + 0 + 0 + 0 + 0 + (Polynomial.X ^ M.rank).coeff 6 = 1
    rw [hrank, Polynomial.coeff_X_pow]
    simp
  have hz5 : M.zPoly.coeff 5 = M.c5 ∅ Finset.univ := by
    rw [hz_sum 5]
    have z_lt : ∀ r ≤ 4, ∑ F ∈ M.slice ∅ Finset.univ r,
        (Polynomial.X ^ M.rk F * M.klPoly F Finset.univ).coeff 5 = 0 := by
      intro r hr
      refine Finset.sum_eq_zero fun F hF => ?_
      rw [hterm_coeff r 5 F hF, if_pos (by omega)]
      have hh := (M.mem_slice_iff).mp hF
      have hrk : M.rk F = r := by rw [hh.2.2.2, M.rk_empty, zero_add]
      have hlt : F ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_univ _, fun heq => by rw [heq] at hrk; change M.rank = r at hrk; omega⟩
      exact M.klPoly_coeff_eq_zero_of_ge_half hh.1 hG hlt (by change (M.rank - M.rk F + 1) / 2 ≤ 5 - r; omega)
    have z6 : ∑ F ∈ M.slice ∅ Finset.univ 6,
        (Polynomial.X ^ M.rk F * M.klPoly F Finset.univ).coeff 5 = 0 :=
      Finset.sum_eq_zero fun F hF => by simp [hterm_coeff 6 5 F hF]
    have z5 : ∑ F ∈ M.slice ∅ Finset.univ 5,
        (Polynomial.X ^ M.rk F * M.klPoly F Finset.univ).coeff 5 = M.c5 ∅ Finset.univ := by
      calc ∑ F ∈ M.slice ∅ Finset.univ 5, (Polynomial.X ^ M.rk F * M.klPoly F Finset.univ).coeff 5
            = ∑ _F ∈ M.slice ∅ Finset.univ 5, (1 : ℤ) := by
              refine Finset.sum_congr rfl fun F hF => ?_
              have hh := (M.mem_slice_iff).mp hF
              rw [hterm_coeff 5 5 F hF, if_pos (le_refl 5), Nat.sub_self,
                M.klPoly_rk1 hh.1 hG hh.2.2.1 (by change M.rank - M.rk F = 1; omega)]
              simp
        _ = M.c5 ∅ Finset.univ := by simp [c5]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [z_lt 0 (by omega), z_lt 1 (by omega), z_lt 2 (by omega), z_lt 3 (by omega),
      z_lt 4 (by omega), z5, z6]; ring
  have hz4 : M.zPoly.coeff 4 = M.c4 ∅ Finset.univ - M.c34 ∅ Finset.univ + M.c35 ∅ Finset.univ := by
    rw [hz_sum 4]
    have z_lt : ∀ r ≤ 2, ∑ F ∈ M.slice ∅ Finset.univ r,
        (Polynomial.X ^ M.rk F * M.klPoly F Finset.univ).coeff 4 = 0 := by
      intro r hr
      refine Finset.sum_eq_zero fun F hF => ?_
      rw [hterm_coeff r 4 F hF, if_pos (by omega)]
      have hh := (M.mem_slice_iff).mp hF
      have hrk : M.rk F = r := by rw [hh.2.2.2, M.rk_empty, zero_add]
      have hlt : F ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_univ _, fun heq => by rw [heq] at hrk; change M.rank = r at hrk; omega⟩
      exact M.klPoly_coeff_eq_zero_of_ge_half hh.1 hG hlt (by change (M.rank - M.rk F + 1) / 2 ≤ 4 - r; omega)
    have z5 : ∑ F ∈ M.slice ∅ Finset.univ 5,
        (Polynomial.X ^ M.rk F * M.klPoly F Finset.univ).coeff 4 = 0 :=
      Finset.sum_eq_zero fun F hF => by simp [hterm_coeff 5 4 F hF]
    have z6 : ∑ F ∈ M.slice ∅ Finset.univ 6,
        (Polynomial.X ^ M.rk F * M.klPoly F Finset.univ).coeff 4 = 0 :=
      Finset.sum_eq_zero fun F hF => by simp [hterm_coeff 6 4 F hF]
    have z3 : ∑ F ∈ M.slice ∅ Finset.univ 3,
        (Polynomial.X ^ M.rk F * M.klPoly F Finset.univ).coeff 4 =
        M.c35 ∅ Finset.univ - M.c34 ∅ Finset.univ := by
      calc ∑ F ∈ M.slice ∅ Finset.univ 3, (Polynomial.X ^ M.rk F * M.klPoly F Finset.univ).coeff 4
            = ∑ F ∈ M.slice ∅ Finset.univ 3, (M.c2 F Finset.univ - M.c1 F Finset.univ) := by
              refine Finset.sum_congr rfl fun F hF => ?_
              have hh := (M.mem_slice_iff).mp hF
              rw [hterm_coeff 3 4 F hF]
              simp only [show (3 : ℕ) ≤ 4 by decide, ↓reduceIte,
                M.klPoly_rk3 hh.1 hG hh.2.2.1 (by change M.rank - M.rk F = 3; omega),
                ← Polynomial.C_1]
              exact (coeff_lin_add 1 _).2.1
        _ = M.c35 ∅ Finset.univ - M.c34 ∅ Finset.univ := by
              simp only [Finset.sum_sub_distrib, M.sum_c2_slice3, M.sum_c1_slice3]
    have z4 : ∑ F ∈ M.slice ∅ Finset.univ 4,
        (Polynomial.X ^ M.rk F * M.klPoly F Finset.univ).coeff 4 = M.c4 ∅ Finset.univ := by
      calc ∑ F ∈ M.slice ∅ Finset.univ 4, (Polynomial.X ^ M.rk F * M.klPoly F Finset.univ).coeff 4
            = ∑ _F ∈ M.slice ∅ Finset.univ 4, (1 : ℤ) := by
              refine Finset.sum_congr rfl fun F hF => ?_
              have hh := (M.mem_slice_iff).mp hF
              rw [hterm_coeff 4 4 F hF]
              simp only [le_refl 4, ↓reduceIte, Nat.sub_self,
                M.klPoly_rk2 hh.1 hG hh.2.2.1 (by change M.rank - M.rk F = 2; omega)]
              simp [Polynomial.coeff_one]
        _ = M.c4 ∅ Finset.univ := by simp [c4]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [z_lt 0 (by omega), z_lt 1 (by omega), z_lt 2 (by omega), z3, z4, z5, z6]; ring
  have hz3 : M.zPoly.coeff 3 =
      M.c3 ∅ Finset.univ - M.c13 ∅ Finset.univ - M.c23 ∅ Finset.univ + M.c123 ∅ Finset.univ +
      M.c14 ∅ Finset.univ - M.c134 ∅ Finset.univ + M.c25 ∅ Finset.univ - M.c125 ∅ Finset.univ +
      M.c135 ∅ Finset.univ := by
    rw [hz_sum 3]
    have z0 : ∑ F ∈ M.slice ∅ Finset.univ 0,
        (Polynomial.X ^ M.rk F * M.klPoly F Finset.univ).coeff 3 = 0 := by
      refine Finset.sum_eq_zero fun F hF => ?_
      rw [hterm_coeff 0 3 F hF, if_pos (by omega)]
      have hh := (M.mem_slice_iff).mp hF
      have hrk : M.rk F = 0 := by rw [hh.2.2.2, M.rk_empty]
      have hlt : F ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_univ _, fun heq => by rw [heq] at hrk; change M.rank = 0 at hrk; omega⟩
      exact M.klPoly_coeff_eq_zero_of_ge_half hh.1 hG hlt (by change (M.rank - M.rk F + 1) / 2 ≤ 3 - 0; omega)
    have z1 : ∑ F ∈ M.slice ∅ Finset.univ 1,
        (Polynomial.X ^ M.rk F * M.klPoly F Finset.univ).coeff 3 =
        - M.c13 ∅ Finset.univ + M.c123 ∅ Finset.univ + M.c14 ∅ Finset.univ -
        M.c134 ∅ Finset.univ - M.c125 ∅ Finset.univ + M.c135 ∅ Finset.univ := by
      calc ∑ F ∈ M.slice ∅ Finset.univ 1, (Polynomial.X ^ M.rk F * M.klPoly F Finset.univ).coeff 3
            = ∑ F ∈ M.slice ∅ Finset.univ 1,
                (- M.c2 F Finset.univ + M.c12 F Finset.univ + M.c3 F Finset.univ -
                  M.c23 F Finset.univ - M.c14 F Finset.univ + M.c24 F Finset.univ) := by
              refine Finset.sum_congr rfl fun F hF => ?_
              have hh := (M.mem_slice_iff).mp hF
              rw [hterm_coeff 1 3 F hF, if_pos (by omega)]
              exact M.klPoly_rk5_coeff2 hh.1 hG hh.2.2.1 (by change M.rank - M.rk F = 5; omega)
        _ = _ := by
              simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
                M.sum_c2_slice1, M.sum_c12_slice1, M.sum_c3_slice1, M.sum_c23_slice1,
                M.sum_c14_slice1, M.sum_c24_slice1]
    have z2 : ∑ F ∈ M.slice ∅ Finset.univ 2,
        (Polynomial.X ^ M.rk F * M.klPoly F Finset.univ).coeff 3 =
        M.c25 ∅ Finset.univ - M.c23 ∅ Finset.univ := by
      calc ∑ F ∈ M.slice ∅ Finset.univ 2, (Polynomial.X ^ M.rk F * M.klPoly F Finset.univ).coeff 3
            = ∑ F ∈ M.slice ∅ Finset.univ 2, (M.c3 F Finset.univ - M.c1 F Finset.univ) := by
              refine Finset.sum_congr rfl fun F hF => ?_
              have hh := (M.mem_slice_iff).mp hF
              rw [hterm_coeff 2 3 F hF]
              simp only [show (2 : ℕ) ≤ 3 by decide, ↓reduceIte,
                M.klPoly_rk4 hh.1 hG hh.2.2.1 (by change M.rank - M.rk F = 4; omega),
                ← Polynomial.C_1]
              exact (coeff_lin_add 1 _).2.1
        _ = M.c25 ∅ Finset.univ - M.c23 ∅ Finset.univ := by
              simp only [Finset.sum_sub_distrib, M.sum_c3_slice2, M.sum_c1_slice2]
    have z3 : ∑ F ∈ M.slice ∅ Finset.univ 3,
        (Polynomial.X ^ M.rk F * M.klPoly F Finset.univ).coeff 3 = M.c3 ∅ Finset.univ := by
      calc ∑ F ∈ M.slice ∅ Finset.univ 3, (Polynomial.X ^ M.rk F * M.klPoly F Finset.univ).coeff 3
            = ∑ _F ∈ M.slice ∅ Finset.univ 3, (1 : ℤ) := by
              refine Finset.sum_congr rfl fun F hF => ?_
              have hh := (M.mem_slice_iff).mp hF
              rw [hterm_coeff 3 3 F hF]
              simp only [le_refl 3, ↓reduceIte, Nat.sub_self,
                M.klPoly_rk3 hh.1 hG hh.2.2.1 (by change M.rank - M.rk F = 3; omega)]
              simp [Polynomial.coeff_one]
        _ = M.c3 ∅ Finset.univ := by simp [c3]
    have z4 : ∑ F ∈ M.slice ∅ Finset.univ 4,
        (Polynomial.X ^ M.rk F * M.klPoly F Finset.univ).coeff 3 = 0 :=
      Finset.sum_eq_zero fun F hF => by simp [hterm_coeff 4 3 F hF]
    have z5 : ∑ F ∈ M.slice ∅ Finset.univ 5,
        (Polynomial.X ^ M.rk F * M.klPoly F Finset.univ).coeff 3 = 0 :=
      Finset.sum_eq_zero fun F hF => by simp [hterm_coeff 5 3 F hF]
    have z6 : ∑ F ∈ M.slice ∅ Finset.univ 6,
        (Polynomial.X ^ M.rk F * M.klPoly F Finset.univ).coeff 3 = 0 :=
      Finset.sum_eq_zero fun F hF => by simp [hterm_coeff 6 3 F hF]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [z0, z1, z2, z3, z4, z5, z6]; ring
  have hz0 : M.zPoly.coeff 0 = 1 := by
    have h := M.zPoly_coeff_symm hS (k := 0) (by omega)
    rw [hrank, Nat.sub_zero, hz6] at h
    exact h.symm
  have hz1 : M.zPoly.coeff 1 = M.c5 ∅ Finset.univ := by
    have h := M.zPoly_coeff_symm hS (k := 1) (by omega)
    rw [hrank, show 6 - 1 = 5 by decide, hz5] at h
    exact h.symm
  have hz2 : M.zPoly.coeff 2 = M.c4 ∅ Finset.univ - M.c34 ∅ Finset.univ + M.c35 ∅ Finset.univ := by
    have h := M.zPoly_coeff_symm hS (k := 2) (by omega)
    rw [hrank, show 6 - 2 = 4 by decide, hz4] at h
    exact h.symm
  exact ⟨hz0, hz1, hz2, hz3, hz4, hz5, hz6⟩

end ZmRank6.FinMatroid
