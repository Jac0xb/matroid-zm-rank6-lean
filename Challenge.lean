module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Powerset

/-!
# Disproof of Log-Concavity of Matroid Z-Polynomials at Rank 6

This challenge formalizes finite matroids via the standard Whitney–Oxley rank axioms, their
lattice of flats, Möbius function, characteristic polynomial, Kazhdan–Lusztig polynomial
`P_M(t)` (Elias–Proudfoot–Wakefield 2016), and `Z`-polynomial `Z_M(t)` (Proudfoot–Xu–Young 2018).

It states:
1. A non-degeneracy calibration on `U_{2, 3}` (`Z_{U_{2,3}}(t) = 1 + 3t + t^2`).
2. An explicit finite, simple, connected rank-6 matroid whose `Z`-polynomial has strictly positive
   coefficients `z_0, ..., z_6` satisfying `z_2^2 < z_1 * z_3`.
3. Infinitely many arbitrarily large finite, simple, connected rank-6 counterexamples.
-/

@[expose] public section

open scoped Polynomial BigOperators Classical

namespace ZmRank6

/-- A finite matroid on a finite ground set `α`, specified by the three standard Whitney–Oxley
rank axioms. -/
structure FinMatroid (α : Type*) [Fintype α] [DecidableEq α] where
  /-- The rank function on subsets of the ground set. -/
  rk : Finset α → ℕ
  /-- Subcardinality: the rank of any subset is at most its cardinality. -/
  rk_le_card : ∀ A : Finset α, rk A ≤ A.card
  /-- Monotonicity: larger subsets have at least as large rank. -/
  rk_mono : ∀ ⦃A B : Finset α⦄, A ⊆ B → rk A ≤ rk B
  /-- Submodularity: `rk(A ∪ B) + rk(A ∩ B) ≤ rk(A) + rk(B)`. -/
  rk_submod : ∀ A B : Finset α, rk (A ∪ B) + rk (A ∩ B) ≤ rk A + rk B

namespace FinMatroid

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The rank of the matroid `M`. -/
def rank (M : FinMatroid α) : ℕ := M.rk Finset.univ

/-- A finite matroid is simple iff it has no loops and no parallel elements (equivalently,
every subset of cardinality at most 2 has rank equal to its cardinality). -/
def IsSimple (M : FinMatroid α) : Prop :=
  ∀ A : Finset α, A.card ≤ 2 → M.rk A = A.card

/-- Standard Tutte 2-connectivity (matroid connectedness): `M` has no 1-separation. -/
def IsConnected (M : FinMatroid α) : Prop :=
  ∀ A : Finset α, 1 ≤ A.card → 1 ≤ Aᶜ.card → M.rank + 1 ≤ M.rk A + M.rk Aᶜ

/-- A subset `F` is a flat (closed set) of `M` iff adding any element outside `F` strictly
increases its rank. -/
def IsFlat (M : FinMatroid α) (F : Finset α) : Prop :=
  ∀ x : α, x ∉ F → M.rk F < M.rk (insert x F)

/-- The finite set of all flats of `M`. -/
noncomputable def flats (M : FinMatroid α) : Finset (Finset α) := by
  classical
  exact Finset.univ.filter M.IsFlat

/-- The bottom flat of `M` (the set of loops; empty when `M` is simple). -/
noncomputable def botFlat (M : FinMatroid α) : Finset α := by
  classical
  exact Finset.univ.filter (fun x => M.rk {x} = 0)

/-- The closed interval `[F, G]` in the lattice of flats of `M`. -/
noncomputable def interval (M : FinMatroid α) (F G : Finset α) : Finset (Finset α) :=
  M.flats.filter (fun H => F ⊆ H ∧ H ⊆ G)

/-- The Möbius function `μ(F, G)` on the lattice of flats of `M`, defined by the standard
poset recursion `∑_{F ≤ H ≤ G} μ(F, H) = δ_{F, G}`. -/
noncomputable def mu (M : FinMatroid α) (F G : Finset α) : ℤ :=
  if M.IsFlat F ∧ M.IsFlat G ∧ F ⊆ G then
    if F = G then 1
    else - ∑ H ∈ (M.interval F G).erase G,
      if M.rk H - M.rk F < M.rk G - M.rk F then mu M F H else 0
  else 0
termination_by M.rk G - M.rk F

/-- The characteristic polynomial `χ_{[F, G]}(t) = ∑_{H ∈ [F, G]} μ(F, H) t^{rk(G) - rk(H)}`
of the interval `[F, G]` in the lattice of flats of `M`. -/
noncomputable def charPoly (M : FinMatroid α) (F G : Finset α) : ℤ[X] :=
  ∑ H ∈ M.interval F G, Polynomial.C (M.mu F H) * Polynomial.X ^ (M.rk G - M.rk H)

/-- Truncate a polynomial to its terms of degree strictly less than `n`. -/
noncomputable def lowTrunc (n : ℕ) (p : ℤ[X]) : ℤ[X] :=
  ∑ k ∈ Finset.range n, Polynomial.C (p.coeff k) * Polynomial.X ^ k

/-- The Kazhdan–Lusztig polynomial `P_{[F, G]}(t)` (Elias–Proudfoot–Wakefield 2016). -/
noncomputable def klPoly (M : FinMatroid α) (F G : Finset α) : ℤ[X] :=
  if M.IsFlat F ∧ M.IsFlat G ∧ F ⊆ G then
    if F = G then 1
    else
      let rhs : ℤ[X] :=
        ∑ H ∈ (M.interval F G).erase F,
          if M.rk G - M.rk H < M.rk G - M.rk F then
            M.charPoly F H * klPoly M H G
          else 0;
      - lowTrunc ((M.rk G - M.rk F + 1) / 2) rhs
  else 0
termination_by M.rk G - M.rk F

/-- The `Z`-polynomial `Z_M(t) = ∑_{F ∈ L(M)} t^{rk(F)} P_{M/F}(t)` (Proudfoot–Xu–Young 2018). -/
noncomputable def zPoly (M : FinMatroid α) : ℤ[X] :=
  ∑ F ∈ M.interval M.botFlat Finset.univ,
    Polynomial.X ^ (M.rk F - M.rk M.botFlat) * M.klPoly F Finset.univ

end FinMatroid

/-- **Calibration Check:** On `U_{2, 3}`, `Z_M(t) = 1 + 3t + t^2`. -/
theorem zPoly_u23_calibration :
    ∀ (M : FinMatroid (Fin 3)),
      (∀ A : Finset (Fin 3), M.rk A = min 2 A.card) →
      M.zPoly = 1 + 3 * Polynomial.X + Polynomial.X ^ 2 := by
  sorry

/-- **Main Theorem 1 (Disproof of `Z`-polynomial log-concavity at rank 6):**
There exists a finite, simple, connected matroid `M` of rank 6 whose `Z`-polynomial has strictly
positive coefficients `z_0, ..., z_6` satisfying `z_2(M)^2 < z_1(M) * z_3(M)`. -/
theorem exists_simple_connected_rank6_zPoly_not_logConcave :
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (M : FinMatroid α),
      M.IsSimple ∧ M.IsConnected ∧ M.rank = 6 ∧
      (∀ k ≤ 6, 0 < M.zPoly.coeff k) ∧
      (M.zPoly.coeff 2) ^ 2 < M.zPoly.coeff 1 * M.zPoly.coeff 3 := by
  sorry

/-- **Main Theorem 2 (Infinitely many rank-6 counterexamples):**
For every `N : ℕ`, there exists a finite, simple, connected matroid `M` of rank 6 on at least `N`
elements whose `Z`-polynomial has strictly positive coefficients `z_0, ..., z_6` violating
log-concavity at index `2` (`z_2(M)^2 < z_1(M) * z_3(M)`). -/
theorem infinitely_many_simple_connected_rank6_zPoly_not_logConcave :
    ∀ N : ℕ, ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (M : FinMatroid α),
      N ≤ Fintype.card α ∧ M.IsSimple ∧ M.IsConnected ∧ M.rank = 6 ∧
      (∀ k ≤ 6, 0 < M.zPoly.coeff k) ∧
      (M.zPoly.coeff 2) ^ 2 < M.zPoly.coeff 1 * M.zPoly.coeff 3 := by
  sorry

end ZmRank6
