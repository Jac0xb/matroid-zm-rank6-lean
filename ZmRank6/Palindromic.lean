module

public import ZmRank6.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Lattice-of-Flats Machinery and Z-Polynomial Palindromicity

Proves directly from `ZmRank6.Defs` (identical to `Challenge.lean`):
1. Basic lattice-of-flats, rank slice, and double-counting lemmas.
2. Incidence-algebra Möbius inversion (`mu_sum_right`, `mu_sum_left`).
3. Kazhdan–Lusztig palindromicity (`klPoly_rev_eq_sum`) and Proudfoot–Xu–Young (2018)
   `Z`-polynomial palindromicity (`zPoly_rev_eq_self`: `z_k = z_{r - k}` for any simple matroid).
-/

@[expose] public section

open scoped Polynomial BigOperators

namespace ZmRank6.FinMatroid

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ### 1. Basic Lattice-of-Flats Lemmas -/

lemma rk_empty (M : FinMatroid α) : M.rk ∅ = 0 :=
  Nat.eq_zero_of_le_zero (by simpa using M.rk_le_card ∅)

lemma rk_lt_of_ssubset (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (hFG : F ⊂ G) : M.rk F < M.rk G := by
  obtain ⟨x, hxG, hxF⟩ := Finset.exists_of_ssubset hFG
  exact lt_of_lt_of_le (hF x hxF) (M.rk_mono (Finset.insert_subset hxG hFG.subset))

lemma eq_of_subset_of_rk_eq (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (hFG : F ⊆ G) (hrk : M.rk F = M.rk G) : F = G := by
  by_contra hne
  have hlt := M.rk_lt_of_ssubset hF (Finset.ssubset_iff_subset_ne.mpr ⟨hFG, hne⟩)
  omega

lemma isFlat_univ (M : FinMatroid α) : M.IsFlat Finset.univ :=
  fun x hx => (hx (Finset.mem_univ x)).elim

lemma botFlat_eq_empty_of_isSimple (M : FinMatroid α) (hS : M.IsSimple) :
    M.botFlat = ∅ := by
  classical
  ext x
  simp only [botFlat, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  have h1 : M.rk {x} = 1 := by simpa using hS {x} (by simp)
  omega

lemma isFlat_empty_of_isSimple (M : FinMatroid α) (hS : M.IsSimple) :
    M.IsFlat ∅ := by
  intro x _
  rw [M.rk_empty]
  have h1 : M.rk {x} = 1 := by simp [hS {x} (by simp)]
  simp [h1]

lemma mem_flats_iff (M : FinMatroid α) {H : Finset α} :
    H ∈ M.flats ↔ M.IsFlat H := by
  classical
  simp [flats]

lemma mem_interval_iff (M : FinMatroid α) {F G H : Finset α} :
    H ∈ M.interval F G ↔ M.IsFlat H ∧ F ⊆ H ∧ H ⊆ G := by
  simp [interval, mem_flats_iff]

/-! ### 2. Unfolding Lemmas for `mu`, `charPoly`, `lowTrunc`, `klPoly` -/

lemma mu_self (M : FinMatroid α) {F : Finset α} (hF : M.IsFlat F) :
    M.mu F F = 1 := by
  rw [mu]
  simp [hF]

lemma mu_of_lt (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (hG : M.IsFlat G) (hFG : F ⊂ G) :
    M.mu F G = - ∑ H ∈ (M.interval F G).erase G, M.mu F H := by
  rw [mu]
  have hne : F ≠ G := hFG.ne
  simp only [hF, hG, hFG.subset, and_self, ↓reduceIte, hne]
  congr 1
  refine Finset.sum_congr rfl fun H hH => ?_
  rw [Finset.mem_erase, mem_interval_iff] at hH
  have hHG : H ⊂ G := Finset.ssubset_iff_subset_ne.mpr ⟨hH.2.2.2, hH.1⟩
  have h1 : M.rk F ≤ M.rk H := M.rk_mono hH.2.2.1
  have h2 : M.rk H < M.rk G := M.rk_lt_of_ssubset hH.2.1 hHG
  have hlt : M.rk H - M.rk F < M.rk G - M.rk F := by omega
  simp [hlt]

lemma coeff_lowTrunc (n : ℕ) (p : ℤ[X]) (k : ℕ) :
    (lowTrunc n p).coeff k = if k < n then p.coeff k else 0 := by
  unfold lowTrunc
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hk : k < n
  · simp [hk]
  · rw [ite_eq_right_iff.mpr (fun h => (hk h).elim)]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hbn : b < n := Finset.mem_range.mp hb
    have hkb : k ≠ b := by omega
    simp [hkb]

lemma klPoly_self (M : FinMatroid α) {F : Finset α} (hF : M.IsFlat F) :
    M.klPoly F F = 1 := by
  rw [klPoly]
  simp [hF]

lemma klPoly_of_lt (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (hG : M.IsFlat G) (hFG : F ⊂ G) :
    M.klPoly F G =
      - lowTrunc ((M.rk G - M.rk F + 1) / 2)
          (∑ H ∈ (M.interval F G).erase F, M.charPoly F H * M.klPoly H G) := by
  rw [klPoly]
  have hne : F ≠ G := hFG.ne
  simp only [hF, hG, hFG.subset, and_self, ↓reduceIte, hne]
  congr 2
  refine Finset.sum_congr rfl fun H hH => ?_
  rw [Finset.mem_erase, mem_interval_iff] at hH
  have hFH : F ⊂ H := Finset.ssubset_iff_subset_ne.mpr ⟨hH.2.2.1, Ne.symm hH.1⟩
  have h1 : M.rk F < M.rk H := M.rk_lt_of_ssubset hF hFH
  have h2 : M.rk H ≤ M.rk G := M.rk_mono hH.2.2.2
  have hlt : M.rk G - M.rk H < M.rk G - M.rk F := by omega
  simp [hlt]

lemma charPoly_self (M : FinMatroid α) {F : Finset α} (hF : M.IsFlat F) :
    M.charPoly F F = 1 := by
  unfold charPoly
  have hint : M.interval F F = {F} := by
    ext H
    simp only [mem_interval_iff, Finset.mem_singleton]
    exact ⟨fun ⟨_, h1, h2⟩ => Finset.Subset.antisymm h2 h1,
      fun h => by subst h; exact ⟨hF, Finset.Subset.rfl, Finset.Subset.rfl⟩⟩
  rw [hint, Finset.sum_singleton, M.mu_self hF, Nat.sub_self]
  simp

lemma charPoly_coeff (M : FinMatroid α) (F G : Finset α) (k : ℕ) :
    (M.charPoly F G).coeff k =
      ∑ H ∈ M.interval F G, if M.rk G - M.rk H = k then M.mu F H else 0 := by
  unfold charPoly
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hk : M.rk G - M.rk H = k
  · simp [hk]
  · simp [hk, Ne.symm hk]

/-! ### 3. Rank Slices & Double Counting -/

/-- Flats in `[F, G]` of relative rank `k` (`rk H = rk F + k`). -/
noncomputable def slice (M : FinMatroid α) (F G : Finset α) (k : ℕ) : Finset (Finset α) :=
  (M.interval F G).filter (fun H => M.rk H = M.rk F + k)

lemma mem_slice_iff (M : FinMatroid α) {F G H : Finset α} {k : ℕ} :
    H ∈ M.slice F G k ↔ M.IsFlat H ∧ F ⊆ H ∧ H ⊆ G ∧ M.rk H = M.rk F + k := by
  simp [slice, mem_interval_iff, and_assoc]

lemma slice_zero (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (hFG : F ⊆ G) :
    M.slice F G 0 = {F} := by
  ext H
  simp only [mem_slice_iff, add_zero, Finset.mem_singleton]
  constructor
  · rintro ⟨_, hFH, _, hrk⟩
    exact (M.eq_of_subset_of_rk_eq hF hFH hrk.symm).symm
  · rintro rfl
    exact ⟨hF, Finset.Subset.rfl, hFG, rfl⟩

lemma slice_top (M : FinMatroid α) {F G : Finset α}
    (hG : M.IsFlat G) (hFG : F ⊆ G) :
    M.slice F G (M.rk G - M.rk F) = {G} := by
  ext H
  simp only [mem_slice_iff, Finset.mem_singleton]
  have hle : M.rk F ≤ M.rk G := M.rk_mono hFG
  constructor
  · rintro ⟨hH, _, hHG, hrk⟩
    exact M.eq_of_subset_of_rk_eq hH hHG (by omega)
  · rintro rfl
    exact ⟨hG, hFG, Finset.Subset.rfl, by omega⟩

lemma slice_top_of_eq (M : FinMatroid α) {F G : Finset α} {d : ℕ}
    (hG : M.IsFlat G) (hFG : F ⊆ G) (hd : M.rk G - M.rk F = d) :
    M.slice F G d = {G} :=
  hd ▸ M.slice_top hG hFG

lemma sum_interval_eq_sum_slices {β : Type*} [AddCommMonoid β]
    (M : FinMatroid α) {F G : Finset α} {d : ℕ}
    (hFG : F ⊆ G) (hd : M.rk G - M.rk F = d) (g : Finset α → β) :
    ∑ H ∈ M.interval F G, g H =
      ∑ k ∈ Finset.range (d + 1), ∑ H ∈ M.slice F G k, g H := by
  have hle : M.rk F ≤ M.rk G := M.rk_mono hFG
  rw [← Finset.sum_fiberwise_of_maps_to (s := M.interval F G) (t := Finset.range (d + 1))
      (g := fun H => M.rk H - M.rk F)]
  · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr ?_ fun _ _ => rfl
    ext H
    simp only [Finset.mem_filter, mem_slice_iff, mem_interval_iff, and_assoc]
    constructor
    · rintro ⟨hH, hFH, hHG, hk⟩
      have := M.rk_mono hFH
      exact ⟨hH, hFH, hHG, by omega⟩
    · rintro ⟨hH, hFH, hHG, hk⟩
      exact ⟨hH, hFH, hHG, by omega⟩
  · intro H hH
    rw [mem_interval_iff] at hH
    have h1 := M.rk_mono hH.2.1
    have h2 := M.rk_mono hH.2.2
    rw [Finset.mem_range]
    omega

lemma sum_interval_erase_top {β : Type*} [AddCommMonoid β]
    (M : FinMatroid α) {F G : Finset α} {d : ℕ}
    (hG : M.IsFlat G) (hFG : F ⊆ G) (hd : M.rk G - M.rk F = d) (g : Finset α → β) :
    ∑ H ∈ (M.interval F G).erase G, g H =
      ∑ k ∈ Finset.range d, ∑ H ∈ M.slice F G k, g H := by
  have hle : M.rk F ≤ M.rk G := M.rk_mono hFG
  rw [← Finset.sum_fiberwise_of_maps_to (s := (M.interval F G).erase G) (t := Finset.range d)
      (g := fun H => M.rk H - M.rk F)]
  · refine Finset.sum_congr rfl fun k hk => Finset.sum_congr ?_ fun _ _ => rfl
    have hkd : k < d := Finset.mem_range.mp hk
    ext H
    simp only [Finset.mem_filter, Finset.mem_erase, mem_slice_iff, mem_interval_iff, and_assoc]
    constructor
    · rintro ⟨_, hH, hFH, hHG, hsub⟩
      have := M.rk_mono hFH
      exact ⟨hH, hFH, hHG, by omega⟩
    · rintro ⟨hH, hFH, hHG, hrk⟩
      have hne : H ≠ G := by intro heq; subst heq; omega
      exact ⟨hne, hH, hFH, hHG, by omega⟩
  · intro H hH
    rw [Finset.mem_erase, mem_interval_iff] at hH
    have h1 := M.rk_mono hH.2.2.1
    have h2 := M.rk_lt_of_ssubset hH.2.1 (Finset.ssubset_iff_subset_ne.mpr ⟨hH.2.2.2, hH.1⟩)
    rw [Finset.mem_range]
    omega

lemma sum_interval_erase_bot {β : Type*} [AddCommMonoid β]
    (M : FinMatroid α) {F G : Finset α} {d : ℕ}
    (hF : M.IsFlat F) (hFG : F ⊆ G) (hd : M.rk G - M.rk F = d) (g : Finset α → β) :
    ∑ H ∈ (M.interval F G).erase F, g H =
      ∑ k ∈ Finset.Ico 1 (d + 1), ∑ H ∈ M.slice F G k, g H := by
  have hle : M.rk F ≤ M.rk G := M.rk_mono hFG
  rw [← Finset.sum_fiberwise_of_maps_to (s := (M.interval F G).erase F) (t := Finset.Ico 1 (d + 1))
      (g := fun H => M.rk H - M.rk F)]
  · refine Finset.sum_congr rfl fun k hk => Finset.sum_congr ?_ fun _ _ => rfl
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    ext H
    simp only [Finset.mem_filter, Finset.mem_erase, mem_slice_iff, mem_interval_iff, and_assoc]
    constructor
    · rintro ⟨_, hH, hFH, hHG, hsub⟩
      have := M.rk_mono hFH
      exact ⟨hH, hFH, hHG, by omega⟩
    · rintro ⟨hH, hFH, hHG, hrk⟩
      have hne : H ≠ F := by intro heq; subst heq; omega
      exact ⟨hne, hH, hFH, hHG, by omega⟩
  · intro H hH
    rw [Finset.mem_erase, mem_interval_iff] at hH
    have h1 := M.rk_lt_of_ssubset hF (Finset.ssubset_iff_subset_ne.mpr ⟨hH.2.2.1, Ne.symm hH.1⟩)
    have h2 := M.rk_mono hH.2.2.2
    rw [Finset.mem_Ico]
    omega

lemma sum_slice_swap {β : Type*} [AddCommMonoid β]
    (M : FinMatroid α) (F G : Finset α) (a b : ℕ) (hab : a ≤ b)
    (g : Finset α → Finset α → β) :
    ∑ H₂ ∈ M.slice F G b, ∑ H₁ ∈ M.slice F H₂ a, g H₁ H₂ =
      ∑ H₁ ∈ M.slice F G a, ∑ H₂ ∈ M.slice H₁ G (b - a), g H₁ H₂ := by
  classical
  have hL : ∑ H₂ ∈ M.slice F G b, ∑ H₁ ∈ M.slice F H₂ a, g H₁ H₂ =
      ∑ H₂ ∈ M.slice F G b, ∑ H₁ ∈ M.slice F G a, if H₁ ⊆ H₂ then g H₁ H₂ else 0 := by
    refine Finset.sum_congr rfl fun H₂ hH₂ => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    rw [mem_slice_iff] at hH₂
    ext H₁
    simp only [Finset.mem_filter, mem_slice_iff]
    exact ⟨fun ⟨h1, hF1, h12, hr1⟩ => ⟨⟨h1, hF1, h12.trans hH₂.2.2.1, hr1⟩, h12⟩,
      fun ⟨⟨h1, hF1, _, hr1⟩, h12⟩ => ⟨h1, hF1, h12, hr1⟩⟩
  have hR : ∑ H₁ ∈ M.slice F G a, ∑ H₂ ∈ M.slice H₁ G (b - a), g H₁ H₂ =
      ∑ H₁ ∈ M.slice F G a, ∑ H₂ ∈ M.slice F G b, if H₁ ⊆ H₂ then g H₁ H₂ else 0 := by
    refine Finset.sum_congr rfl fun H₁ hH₁ => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    rw [mem_slice_iff] at hH₁
    ext H₂
    simp only [Finset.mem_filter, mem_slice_iff]
    constructor
    · rintro ⟨h2, h12, h2G, hr2⟩
      exact ⟨⟨h2, hH₁.2.1.trans h12, h2G, by omega⟩, h12⟩
    · rintro ⟨⟨h2, _, h2G, hr2⟩, h12⟩
      exact ⟨h2, h12, h2G, by omega⟩
  rw [hL, hR, Finset.sum_comm]

/-! ### 4. Incidence Algebra Palindromicity (`klPoly` and `zPoly`) -/

private lemma mu_sum_right_aux (M : FinMatroid α) :
    ∀ (d : ℕ) {F G : Finset α}, M.IsFlat F → M.IsFlat G → F ⊆ G → M.rk G - M.rk F = d →
      ∑ H ∈ M.interval F G, M.mu F H = if F = G then 1 else 0
  | 0, F, G, hF, _, hFG, hd => by
    have hfeq : F = G := M.eq_of_subset_of_rk_eq hF hFG (by have := M.rk_mono hFG; omega)
    subst hfeq
    have hint : M.interval F F = {F} := by
      ext H; simp only [mem_interval_iff, Finset.mem_singleton]
      exact ⟨fun ⟨_, h1, h2⟩ => Finset.Subset.antisymm h2 h1,
        fun h => by subst h; exact ⟨hF, Finset.Subset.rfl, Finset.Subset.rfl⟩⟩
    simp [hint, M.mu_self hF]
  | d + 1, F, G, hF, hG, hFG, hd => by
    have hlt : F ⊂ G := Finset.ssubset_iff_subset_ne.mpr ⟨hFG, fun h => by subst h; omega⟩
    have hmem : G ∈ M.interval F G := (M.mem_interval_iff).mpr ⟨hG, hFG, Finset.Subset.rfl⟩
    rw [← Finset.add_sum_erase _ _ hmem, M.mu_of_lt hF hG hlt]
    simp [hlt.ne]

lemma mu_sum_right (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (hG : M.IsFlat G) (hFG : F ⊆ G) :
    ∑ H ∈ M.interval F G, M.mu F H = if F = G then 1 else 0 :=
  M.mu_sum_right_aux (M.rk G - M.rk F) hF hG hFG rfl

private lemma mu_sum_left_aux (M : FinMatroid α) :
    ∀ (d : ℕ) {F G : Finset α}, M.IsFlat F → M.IsFlat G → F ⊆ G → M.rk G - M.rk F = d →
      ∑ K ∈ M.interval F G, M.mu K G = if F = G then 1 else 0
  | 0, F, G, hF, _, hFG, hd => by
    have hfeq : F = G := M.eq_of_subset_of_rk_eq hF hFG (by have := M.rk_mono hFG; omega)
    subst hfeq
    have hint : M.interval F F = {F} := by
      ext H; simp only [mem_interval_iff, Finset.mem_singleton]
      exact ⟨fun ⟨_, h1, h2⟩ => Finset.Subset.antisymm h2 h1,
        fun h => by subst h; exact ⟨hF, Finset.Subset.rfl, Finset.Subset.rfl⟩⟩
    simp [hint, M.mu_self hF]
  | d + 1, F, G, hF, hG, hFG, hd => by
    have hlt : F ⊂ G := Finset.ssubset_iff_subset_ne.mpr ⟨hFG, fun h => by subst h; omega⟩
    have ih : ∀ H ∈ (M.interval F G).erase F,
        ∑ K ∈ M.interval H G, M.mu K G = if H = G then 1 else 0 := by
      intro H hH
      rw [Finset.mem_erase, mem_interval_iff] at hH
      have hFH : F ⊂ H := Finset.ssubset_iff_subset_ne.mpr ⟨hH.2.2.1, Ne.symm hH.1⟩
      have hltH : M.rk F < M.rk H := M.rk_lt_of_ssubset hF hFH
      have hleH : M.rk H ≤ M.rk G := M.rk_mono hH.2.2.2
      exact M.mu_sum_left_aux (M.rk G - M.rk H) hH.2.1 hG hH.2.2.2 rfl
    have hswap :
        ∑ H ∈ M.interval F G, ∑ K ∈ M.interval H G, M.mu F H * M.mu K G =
          ∑ K ∈ M.interval F G, (∑ H ∈ M.interval F K, M.mu F H) * M.mu K G := by
      have hL :
          ∑ H ∈ M.interval F G, ∑ K ∈ M.interval H G, M.mu F H * M.mu K G =
            ∑ H ∈ M.interval F G, ∑ K ∈ M.interval F G,
              if H ⊆ K then M.mu F H * M.mu K G else 0 := by
        refine Finset.sum_congr rfl fun H hH => ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        rw [mem_interval_iff] at hH
        ext K
        simp only [Finset.mem_filter, mem_interval_iff]
        exact ⟨fun ⟨hK, hHK, hKG⟩ => ⟨⟨hK, hH.2.1.trans hHK, hKG⟩, hHK⟩,
          fun ⟨⟨hK, _, hKG⟩, hHK⟩ => ⟨hK, hHK, hKG⟩⟩
      have hR :
          ∑ K ∈ M.interval F G, (∑ H ∈ M.interval F K, M.mu F H) * M.mu K G =
            ∑ K ∈ M.interval F G, ∑ H ∈ M.interval F G,
              if H ⊆ K then M.mu F H * M.mu K G else 0 := by
        refine Finset.sum_congr rfl fun K hK => ?_
        rw [Finset.sum_mul, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        rw [mem_interval_iff] at hK
        ext H
        simp only [Finset.mem_filter, mem_interval_iff]
        exact ⟨fun ⟨hH, hFH, hHK⟩ => ⟨⟨hH, hFH, hHK.trans hK.2.2⟩, hHK⟩,
          fun ⟨⟨hH, hFH, _⟩, hHK⟩ => ⟨hH, hFH, hHK⟩⟩
      rw [hL, hR, Finset.sum_comm]
    have hLHS :
        ∑ H ∈ M.interval F G, ∑ K ∈ M.interval H G, M.mu F H * M.mu K G =
          (∑ K ∈ M.interval F G, M.mu K G) + M.mu F G := by
      have hmemF : F ∈ M.interval F G := (M.mem_interval_iff).mpr ⟨hF, Finset.Subset.rfl, hFG⟩
      rw [← Finset.add_sum_erase _ _ hmemF]
      have hFterm : ∑ K ∈ M.interval F G, M.mu F F * M.mu K G = ∑ K ∈ M.interval F G, M.mu K G := by
        simp [M.mu_self hF]
      have hrest :
          ∑ H ∈ (M.interval F G).erase F, ∑ K ∈ M.interval H G, M.mu F H * M.mu K G = M.mu F G := by
        have h1 : ∀ H ∈ (M.interval F G).erase F,
            ∑ K ∈ M.interval H G, M.mu F H * M.mu K G = if H = G then M.mu F G else 0 := by
          intro H hH
          rw [← Finset.mul_sum, ih H hH]
          split_ifs with heq <;> simp [heq]
        have hmemG : G ∈ (M.interval F G).erase F :=
          Finset.mem_erase.mpr ⟨hlt.ne.symm, (M.mem_interval_iff).mpr ⟨hG, hFG, Finset.Subset.rfl⟩⟩
        rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq']
        simp only [hmemG, ↓reduceIte]
      rw [hFterm, hrest]
    have hRHS :
        ∑ K ∈ M.interval F G, (∑ H ∈ M.interval F K, M.mu F H) * M.mu K G = M.mu F G := by
      have h1 : ∀ K ∈ M.interval F G,
          (∑ H ∈ M.interval F K, M.mu F H) * M.mu K G = if K = F then M.mu F G else 0 := by
        intro K hK
        rw [mem_interval_iff] at hK
        rw [M.mu_sum_right hF hK.1 hK.2.1]
        by_cases heq : K = F
        · subst heq; simp
        · simp [heq, Ne.symm heq]
      rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq']
      have hmemF : F ∈ M.interval F G := (M.mem_interval_iff).mpr ⟨hF, Finset.Subset.rfl, hFG⟩
      simp [hmemF]
    rw [hLHS, hRHS] at hswap
    simp [hlt.ne]
    linarith
termination_by d _ _ _ _ _ _ => d
decreasing_by omega

lemma mu_sum_left (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (hG : M.IsFlat G) (hFG : F ⊆ G) :
    ∑ K ∈ M.interval F G, M.mu K G = if F = G then 1 else 0 :=
  M.mu_sum_left_aux (M.rk G - M.rk F) hF hG hFG rfl

lemma sum_charPoly_left (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (_hG : M.IsFlat G) (hFG : F ⊆ G) :
    ∑ H ∈ M.interval F G, M.charPoly H G = Polynomial.X ^ (M.rk G - M.rk F) := by
  unfold charPoly
  have hL :
      ∑ H ∈ M.interval F G, ∑ J ∈ M.interval H G,
          Polynomial.C (M.mu H J) * Polynomial.X ^ (M.rk G - M.rk J) =
        ∑ H ∈ M.interval F G, ∑ J ∈ M.interval F G,
          if H ⊆ J then Polynomial.C (M.mu H J) * Polynomial.X ^ (M.rk G - M.rk J) else 0 := by
    refine Finset.sum_congr rfl fun H hH => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    rw [mem_interval_iff] at hH
    ext J
    simp only [Finset.mem_filter, mem_interval_iff]
    exact ⟨fun ⟨hJ, hHJ, hJG⟩ => ⟨⟨hJ, hH.2.1.trans hHJ, hJG⟩, hHJ⟩,
      fun ⟨⟨hJ, _, hJG⟩, hHJ⟩ => ⟨hJ, hHJ, hJG⟩⟩
  rw [hL, Finset.sum_comm]
  have hR :
      ∀ J ∈ M.interval F G,
        (∑ H ∈ M.interval F G,
            if H ⊆ J then Polynomial.C (M.mu H J) * Polynomial.X ^ (M.rk G - M.rk J) else 0) =
          if J = F then Polynomial.X ^ (M.rk G - M.rk F) else 0 := by
    intro J hJ
    rw [mem_interval_iff] at hJ
    have hfilt : (M.interval F G).filter (· ⊆ J) = M.interval F J := by
      ext H
      simp only [Finset.mem_filter, mem_interval_iff]
      exact ⟨fun ⟨⟨hH, hFH, _⟩, hHJ⟩ => ⟨hH, hFH, hHJ⟩,
        fun ⟨hH, hFH, hHJ⟩ => ⟨⟨hH, hFH, hHJ.trans hJ.2.2⟩, hHJ⟩⟩
    rw [← Finset.sum_filter, hfilt, ← Finset.sum_mul, ← map_sum,
      M.mu_sum_left hF hJ.1 hJ.2.1]
    by_cases heq : J = F
    · subst heq; simp
    · simp [heq, Ne.symm heq]
  rw [Finset.sum_congr rfl hR, Finset.sum_ite_eq']
  have hmemF : F ∈ M.interval F G := (M.mem_interval_iff).mpr ⟨hF, Finset.Subset.rfl, hFG⟩
  simp [hmemF]

/-- Reversed polynomial `t^d * p(t^{-1})` for a polynomial `p` supported in degrees `≤ d`. -/
noncomputable def revPoly (d : ℕ) (p : ℤ[X]) : ℤ[X] :=
  ∑ k ∈ Finset.range (d + 1), Polynomial.C (p.coeff (d - k)) * Polynomial.X ^ k

lemma coeff_revPoly (d : ℕ) (p : ℤ[X]) (k : ℕ) :
    (revPoly d p).coeff k = if k ≤ d then p.coeff (d - k) else 0 := by
  unfold revPoly
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hk : k ≤ d
  · simp only [hk, ↓reduceIte]
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hbk; simp [Ne.symm hbk]
    · intro hkmem; exact (hkmem (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).elim
  · simp only [hk, ↓reduceIte]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hbd : b ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    simp [show k ≠ b by omega]

lemma revPoly_sum {ι : Type*} (s : Finset ι) (d : ℕ) (f : ι → ℤ[X]) :
    revPoly d (∑ i ∈ s, f i) = ∑ i ∈ s, revPoly d (f i) := by
  ext k
  simp only [Polynomial.finsetSum_coeff, coeff_revPoly]
  split_ifs
  · rfl
  · simp

lemma revPoly_mul (a b : ℕ) {p q : ℤ[X]}
    (hp : ∀ k, a < k → p.coeff k = 0) (hq : ∀ k, b < k → q.coeff k = 0) :
    revPoly (a + b) (p * q) = revPoly a p * revPoly b q := by
  ext k
  rw [coeff_revPoly, Polynomial.coeff_mul]
  by_cases hk : k ≤ a + b
  · simp only [hk, ↓reduceIte]
    rw [Polynomial.coeff_mul]
    have hL :
        ∑ x ∈ Finset.antidiagonal (a + b - k), p.coeff x.1 * q.coeff x.2 =
          ∑ x ∈ (Finset.antidiagonal (a + b - k)).filter (fun x => x.1 ≤ a ∧ x.2 ≤ b),
            p.coeff x.1 * q.coeff x.2 := by
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.antidiagonal (a + b - k))
          (p := fun x => x.1 ≤ a ∧ x.2 ≤ b)]
      have hzero :
          ∑ x ∈ (Finset.antidiagonal (a + b - k)).filter (fun x => ¬(x.1 ≤ a ∧ x.2 ≤ b)),
              p.coeff x.1 * q.coeff x.2 = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        rw [Finset.mem_filter] at hx
        rcases not_and_or.mp hx.2 with h1 | h2
        · rw [hp x.1 (by omega), zero_mul]
        · rw [hq x.2 (by omega), mul_zero]
      rw [hzero, add_zero]
    have hR :
        ∑ y ∈ Finset.antidiagonal k, (revPoly a p).coeff y.1 * (revPoly b q).coeff y.2 =
          ∑ y ∈ (Finset.antidiagonal k).filter (fun y => y.1 ≤ a ∧ y.2 ≤ b),
            p.coeff (a - y.1) * q.coeff (b - y.2) := by
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.antidiagonal k)
          (p := fun y => y.1 ≤ a ∧ y.2 ≤ b)]
      have hzero :
          ∑ y ∈ (Finset.antidiagonal k).filter (fun y => ¬(y.1 ≤ a ∧ y.2 ≤ b)),
              (revPoly a p).coeff y.1 * (revPoly b q).coeff y.2 = 0 := by
        refine Finset.sum_eq_zero fun y hy => ?_
        rw [Finset.mem_filter] at hy
        rcases not_and_or.mp hy.2 with h1 | h2
        · rw [coeff_revPoly a p y.1]; simp only [h1, ↓reduceIte, zero_mul]
        · rw [coeff_revPoly b q y.2]; simp only [h2, ↓reduceIte, mul_zero]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [Finset.mem_filter] at hy
      rw [coeff_revPoly a p y.1, coeff_revPoly b q y.2]
      simp only [hy.2.1, hy.2.2, ↓reduceIte]
    rw [hL, hR]
    refine Finset.sum_bij' (fun x _ => (a - x.1, b - x.2)) (fun y _ => (a - y.1, b - y.2))
      ?_ ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter, Finset.mem_antidiagonal] at hx ⊢
      exact ⟨by omega, by omega, by omega⟩
    · intro y hy
      rw [Finset.mem_filter, Finset.mem_antidiagonal] at hy ⊢
      exact ⟨by omega, by omega, by omega⟩
    · intro x hx
      rw [Finset.mem_filter] at hx
      ext <;> dsimp <;> omega
    · intro y hy
      rw [Finset.mem_filter] at hy
      ext <;> dsimp <;> omega
    · intro x hx
      rw [Finset.mem_filter] at hx
      dsimp
      rw [show a - (a - x.1) = x.1 by omega, show b - (b - x.2) = x.2 by omega]
  · simp only [hk, ↓reduceIte]
    symm
    rw [Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun y hy => ?_
    rw [Finset.mem_antidiagonal] at hy
    by_cases h1 : y.1 ≤ a
    · have h2 : ¬(y.2 ≤ b) := by omega
      rw [coeff_revPoly b q y.2]; simp only [h2, ↓reduceIte, mul_zero]
    · rw [coeff_revPoly a p y.1]; simp only [h1, ↓reduceIte, zero_mul]

lemma revPoly_X_pow_mul (m d : ℕ) {q : ℤ[X]} (_hq : ∀ k, d < k → q.coeff k = 0) :
    revPoly (m + d) (Polynomial.X ^ m * q) = revPoly d q := by
  ext k
  rw [coeff_revPoly, coeff_revPoly]
  by_cases hkd : k ≤ d
  · have hkmd : k ≤ m + d := by omega
    simp only [hkd, hkmd, ↓reduceIte]
    rw [show m + d - k = m + (d - k) by omega, Polynomial.coeff_X_pow_mul']
    simp
  · by_cases hkmd : k ≤ m + d
    · simp only [hkmd, hkd, ↓reduceIte]
      rw [Polynomial.coeff_X_pow_mul']
      simp [show ¬(m ≤ m + d - k) by omega]
    · simp [hkmd, hkd]

lemma charPoly_coeff_eq_zero_of_gt (M : FinMatroid α) {F G : Finset α}
    (_hFG : F ⊆ G) {k : ℕ} (hk : M.rk G - M.rk F < k) :
    (M.charPoly F G).coeff k = 0 := by
  rw [charPoly_coeff]
  refine Finset.sum_eq_zero fun H hH => ?_
  rw [mem_interval_iff] at hH
  have h1 := M.rk_mono hH.2.1
  simp only [show ¬(M.rk G - M.rk H = k) by omega, ↓reduceIte]

lemma revPoly_charPoly (M : FinMatroid α) {F G : Finset α}
    (hFG : F ⊆ G) :
    revPoly (M.rk G - M.rk F) (M.charPoly F G) =
      ∑ H ∈ M.interval F G, Polynomial.C (M.mu F H) * Polynomial.X ^ (M.rk H - M.rk F) := by
  ext k
  rw [coeff_revPoly, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hk : k ≤ M.rk G - M.rk F
  · simp only [hk, ↓reduceIte, M.charPoly_coeff]
    refine Finset.sum_congr rfl fun H hH => ?_
    rw [mem_interval_iff] at hH
    have h1 := M.rk_mono hH.2.1
    have h2 := M.rk_mono hH.2.2
    split_ifs with ha hb
    · rfl
    · omega
    · omega
    · rfl
  · simp only [hk, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun H hH => ?_
    rw [mem_interval_iff] at hH
    have h1 := M.rk_mono hH.2.1
    have h2 := M.rk_mono hH.2.2
    simp [show k ≠ M.rk H - M.rk F by omega]

lemma klPoly_coeff_eq_zero_of_gt (M : FinMatroid α) (F G : Finset α) {k : ℕ}
    (hk : M.rk G - M.rk F < k) :
    (M.klPoly F G).coeff k = 0 := by
  rw [klPoly]
  split_ifs with hcond hfeq
  · rw [Polynomial.coeff_one]; simp [show k ≠ 0 by omega]
  · rw [Polynomial.coeff_neg, coeff_lowTrunc]
    have hnot : ¬(k < (M.rk G - M.rk F + 1) / 2) := by omega
    simp [hnot]
  · simp

lemma klPoly_coeff_eq_zero_of_ge_half (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (hG : M.IsFlat G) (hFG : F ⊂ G) {k : ℕ}
    (hk : (M.rk G - M.rk F + 1) / 2 ≤ k) :
    (M.klPoly F G).coeff k = 0 := by
  rw [M.klPoly_of_lt hF hG hFG, Polynomial.coeff_neg, coeff_lowTrunc]
  simp [show ¬(k < (M.rk G - M.rk F + 1) / 2) by omega]

private lemma sum_interval_sub_filter {β : Type*} [AddCommMonoid β]
    (M : FinMatroid α) {F G H : Finset α} (hHG : H ⊆ G) (g : Finset α → β) :
    ∑ K ∈ M.interval F H, g K = ∑ K ∈ M.interval F G, if K ⊆ H then g K else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext K
  simp only [Finset.mem_filter, mem_interval_iff]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2, h3.trans hHG⟩, h3⟩,
    fun ⟨⟨h1, h2, _⟩, h3⟩ => ⟨h1, h2, h3⟩⟩

private lemma sum_interval_super_filter {β : Type*} [AddCommMonoid β]
    (M : FinMatroid α) {F G H : Finset α} (hFH : F ⊆ H) (g : Finset α → β) :
    ∑ J ∈ M.interval H G, g J = ∑ J ∈ M.interval F G, if H ⊆ J then g J else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext J
  simp only [Finset.mem_filter, mem_interval_iff]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, hFH.trans h2, h3⟩, h2⟩,
    fun ⟨⟨h1, _, h3⟩, h2⟩ => ⟨h1, h2, h3⟩⟩

private lemma sum_interval_mid_filter {β : Type*} [AddCommMonoid β]
    (M : FinMatroid α) {F G K J : Finset α} (hFK : F ⊆ K) (hJG : J ⊆ G)
    (g : Finset α → β) :
    ∑ H ∈ M.interval K J, g H =
      ∑ H ∈ M.interval F G, if K ⊆ H ∧ H ⊆ J then g H else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext H
  simp only [Finset.mem_filter, mem_interval_iff]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, hFK.trans h2, h3.trans hJG⟩, h2, h3⟩,
    fun ⟨⟨h1, _, _⟩, h2, h3⟩ => ⟨h1, h2, h3⟩⟩

private lemma klPoly_rev_sub_self_aux (M : FinMatroid α) :
    ∀ (d : ℕ) {F G : Finset α}, M.IsFlat F → M.IsFlat G → F ⊆ G → M.rk G - M.rk F = d →
      revPoly d (M.klPoly F G) = ∑ H ∈ M.interval F G, M.charPoly F H * M.klPoly H G
  | 0, F, G, hF, _, hFG, hd => by
    have hfeq : F = G := M.eq_of_subset_of_rk_eq hF hFG (by have := M.rk_mono hFG; omega)
    subst hfeq
    have hint : M.interval F F = {F} := by
      ext H; simp only [mem_interval_iff, Finset.mem_singleton]
      exact ⟨fun ⟨_, h1, h2⟩ => Finset.Subset.antisymm h2 h1,
        fun h => by subst h; exact ⟨hF, Finset.Subset.rfl, Finset.Subset.rfl⟩⟩
    rw [hint, Finset.sum_singleton, M.charPoly_self hF, M.klPoly_self hF, mul_one]
    ext k
    rw [coeff_revPoly, Polynomial.coeff_one]
    cases k <;> simp [Polynomial.coeff_one]
  | d + 1, F, G, hF, hG, hFG, hd => by
    have hlt : F ⊂ G := Finset.ssubset_iff_subset_ne.mpr ⟨hFG, fun h => by subst h; omega⟩
    let rhs : ℤ[X] := ∑ H ∈ (M.interval F G).erase F, M.charPoly F H * M.klPoly H G
    have hrhs_deg : ∀ k, d + 1 < k → rhs.coeff k = 0 := by
      intro k hk
      dsimp [rhs]
      rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun H hH => ?_
      rw [Finset.mem_erase, mem_interval_iff] at hH
      have h1 := M.rk_mono hH.2.2.1
      have h2 := M.rk_mono hH.2.2.2
      rw [Polynomial.coeff_mul]
      refine Finset.sum_eq_zero fun ij hij => ?_
      rw [Finset.mem_antidiagonal] at hij
      by_cases hi : M.rk H - M.rk F < ij.1
      · rw [M.charPoly_coeff_eq_zero_of_gt hH.2.2.1 hi, zero_mul]
      · rw [M.klPoly_coeff_eq_zero_of_gt H G (by omega), mul_zero]
    have h_antisym : revPoly (d + 1) rhs = -rhs := by
      let term (K H J : Finset α) : ℤ[X] :=
        Polynomial.C (M.mu F K) * Polynomial.X ^ (M.rk K - M.rk F) * (M.charPoly H J * M.klPoly J G)
      have hS_flat1 :
          (∑ H ∈ M.interval F G,
              revPoly (M.rk H - M.rk F) (M.charPoly F H) *
                (∑ J ∈ M.interval H G, M.charPoly H J * M.klPoly J G)) =
            ∑ H ∈ M.interval F G, ∑ K ∈ M.interval F G, ∑ J ∈ M.interval F G,
              if K ⊆ H ∧ H ⊆ J then term K H J else 0 := by
        refine Finset.sum_congr rfl fun H hH => ?_
        rw [mem_interval_iff] at hH
        rw [M.revPoly_charPoly hH.2.1, Finset.sum_mul, M.sum_interval_sub_filter hH.2.2]
        refine Finset.sum_congr rfl fun K _ => ?_
        by_cases hKH : K ⊆ H
        · simp only [hKH, ↓reduceIte, true_and]
          rw [Finset.mul_sum, M.sum_interval_super_filter hH.2.1]
        · simp only [hKH, ↓reduceIte, false_and, Finset.sum_const_zero]
      have hS_flat2 :
          (∑ J ∈ M.interval F G, ∑ K ∈ M.interval F J,
              Polynomial.C (M.mu F K) * Polynomial.X ^ (M.rk K - M.rk F) *
                (∑ H ∈ M.interval K J, M.charPoly H J) * M.klPoly J G) =
            ∑ H ∈ M.interval F G, ∑ K ∈ M.interval F G, ∑ J ∈ M.interval F G,
              if K ⊆ H ∧ H ⊆ J then term K H J else 0 := by
        calc
          (∑ J ∈ M.interval F G, ∑ K ∈ M.interval F J,
              Polynomial.C (M.mu F K) * Polynomial.X ^ (M.rk K - M.rk F) *
                (∑ H ∈ M.interval K J, M.charPoly H J) * M.klPoly J G)
              = ∑ J ∈ M.interval F G, ∑ K ∈ M.interval F G, ∑ H ∈ M.interval F G,
                  if K ⊆ H ∧ H ⊆ J then term K H J else 0 := by
                refine Finset.sum_congr rfl fun J hJ => ?_
                rw [mem_interval_iff] at hJ
                rw [M.sum_interval_sub_filter hJ.2.2]
                refine Finset.sum_congr rfl fun K hK => ?_
                rw [mem_interval_iff] at hK
                split_ifs with hKJ
                · rw [M.sum_interval_mid_filter hK.2.1 hJ.2.2, Finset.mul_sum, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun H _ => ?_
                  split_ifs with hcond
                  · simp [term]; ring
                  · simp
                · symm
                  refine Finset.sum_eq_zero fun H _ => ?_
                  simp [show ¬(K ⊆ H ∧ H ⊆ J) from fun ⟨h1, h2⟩ => hKJ (h1.trans h2)]
          _ = ∑ J ∈ M.interval F G, ∑ H ∈ M.interval F G, ∑ K ∈ M.interval F G,
                if K ⊆ H ∧ H ⊆ J then term K H J else 0 :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ H ∈ M.interval F G, ∑ J ∈ M.interval F G, ∑ K ∈ M.interval F G,
                if K ⊆ H ∧ H ⊆ J then term K H J else 0 := Finset.sum_comm
          _ = ∑ H ∈ M.interval F G, ∑ K ∈ M.interval F G, ∑ J ∈ M.interval F G,
                if K ⊆ H ∧ H ⊆ J then term K H J else 0 :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      have hS_eval :
          (∑ J ∈ M.interval F G, ∑ K ∈ M.interval F J,
              Polynomial.C (M.mu F K) * Polynomial.X ^ (M.rk K - M.rk F) *
                (∑ H ∈ M.interval K J, M.charPoly H J) * M.klPoly J G) =
            M.klPoly F G := by
        have hinner : ∀ J ∈ M.interval F G,
            (∑ K ∈ M.interval F J,
                Polynomial.C (M.mu F K) * Polynomial.X ^ (M.rk K - M.rk F) *
                  (∑ H ∈ M.interval K J, M.charPoly H J) * M.klPoly J G) =
              if J = F then M.klPoly F G else 0 := by
          intro J hJ
          rw [mem_interval_iff] at hJ
          have hpow : ∀ K ∈ M.interval F J,
              Polynomial.C (M.mu F K) * Polynomial.X ^ (M.rk K - M.rk F) *
                  (∑ H ∈ M.interval K J, M.charPoly H J) =
                Polynomial.C (M.mu F K) * Polynomial.X ^ (M.rk J - M.rk F) := by
            intro K hK
            rw [mem_interval_iff] at hK
            rw [M.sum_charPoly_left hK.1 hJ.1 hK.2.2, mul_assoc, ← pow_add]
            have h1 := M.rk_mono hK.2.1
            have h2 := M.rk_mono hK.2.2
            rw [show M.rk K - M.rk F + (M.rk J - M.rk K) = M.rk J - M.rk F by omega]
          rw [← Finset.sum_mul, Finset.sum_congr rfl hpow, ← Finset.sum_mul, ← map_sum,
            M.mu_sum_right hF hJ.1 hJ.2.1]
          by_cases heq : J = F
          · subst heq; simp
          · simp [heq, Ne.symm heq]
        rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
        have hmemF : F ∈ M.interval F G := (M.mem_interval_iff).mpr ⟨hF, Finset.Subset.rfl, hFG⟩
        simp [hmemF]
      have hS_split :
          (∑ H ∈ M.interval F G,
              revPoly (M.rk H - M.rk F) (M.charPoly F H) *
                (∑ J ∈ M.interval H G, M.charPoly H J * M.klPoly J G)) =
            M.klPoly F G + rhs + revPoly (d + 1) rhs := by
        have hmemF : F ∈ M.interval F G := (M.mem_interval_iff).mpr ⟨hF, Finset.Subset.rfl, hFG⟩
        rw [← Finset.add_sum_erase _ _ hmemF]
        have hF_term :
            revPoly (M.rk F - M.rk F) (M.charPoly F F) *
                (∑ J ∈ M.interval F G, M.charPoly F J * M.klPoly J G) =
              M.klPoly F G + rhs := by
          rw [Nat.sub_self, M.charPoly_self hF]
          have hrev1 : revPoly 0 (1 : ℤ[X]) = 1 := by
            ext k; rw [coeff_revPoly, Polynomial.coeff_one]; cases k <;> simp [Polynomial.coeff_one]
          rw [hrev1, one_mul, ← Finset.add_sum_erase _ _ hmemF, M.charPoly_self hF, one_mul]
        have hrest_term :
            (∑ H ∈ (M.interval F G).erase F,
                revPoly (M.rk H - M.rk F) (M.charPoly F H) *
                  (∑ J ∈ M.interval H G, M.charPoly H J * M.klPoly J G)) =
              revPoly (d + 1) rhs := by
          dsimp [rhs]
          rw [revPoly_sum]
          refine Finset.sum_congr rfl fun H hH => ?_
          rw [Finset.mem_erase, mem_interval_iff] at hH
          have hFH : F ⊂ H := Finset.ssubset_iff_subset_ne.mpr ⟨hH.2.2.1, Ne.symm hH.1⟩
          have h1 : M.rk F < M.rk H := M.rk_lt_of_ssubset hF hFH
          have h2 : M.rk H ≤ M.rk G := M.rk_mono hH.2.2.2
          have hd_eq : (M.rk H - M.rk F) + (M.rk G - M.rk H) = d + 1 := by omega
          have hdec : M.rk G - M.rk H < d + 1 := by omega
          have ih := M.klPoly_rev_sub_self_aux (M.rk G - M.rk H) hH.2.1 hG hH.2.2.2 rfl
          rw [← ih, ← hd_eq, revPoly_mul (M.rk H - M.rk F) (M.rk G - M.rk H)
            (fun k hk => M.charPoly_coeff_eq_zero_of_gt hH.2.2.1 hk)
            (fun k hk => M.klPoly_coeff_eq_zero_of_gt H G hk)]
        rw [hF_term, hrest_term]
      have h_eq : M.klPoly F G + rhs + revPoly (d + 1) rhs = M.klPoly F G := by
        rw [← hS_split, hS_flat1, ← hS_flat2, hS_eval]
      have h_zero : rhs + revPoly (d + 1) rhs = 0 := by
        apply add_left_cancel (a := M.klPoly F G)
        simpa [add_assoc] using h_eq
      exact eq_neg_of_add_eq_zero_right h_zero
    have hmemF : F ∈ M.interval F G := (M.mem_interval_iff).mpr ⟨hF, Finset.Subset.rfl, hFG⟩
    rw [← Finset.add_sum_erase _ _ hmemF, M.charPoly_self hF, one_mul]
    change revPoly (d + 1) (M.klPoly F G) = M.klPoly F G + rhs
    have hP_def : M.klPoly F G = -lowTrunc ((d + 1 + 1) / 2) rhs := by
      have h := M.klPoly_of_lt hF hG hlt
      rwa [hd] at h
    ext k
    rw [coeff_revPoly, Polynomial.coeff_add, hP_def, Polynomial.coeff_neg, coeff_lowTrunc]
    have hanti_k : ∀ m ≤ d + 1, rhs.coeff (d + 1 - m) = -rhs.coeff m := fun m hm => by
      have h := congrArg (fun p : ℤ[X] => p.coeff m) h_antisym
      rw [coeff_revPoly, if_pos hm, Polynomial.coeff_neg] at h
      exact h
    by_cases hk_le : k ≤ d + 1
    · simp only [hk_le, ↓reduceIte, Polynomial.coeff_neg, coeff_lowTrunc]
      by_cases hk_lo : k < (d + 1 + 1) / 2
      · have hdk_not : ¬(d + 1 - k < (d + 1 + 1) / 2) := by omega
        simp only [hk_lo, hdk_not, ↓reduceIte]; ring
      · have hdk_le : d + 1 - k ≤ d + 1 := by omega
        by_cases hdk_lo : d + 1 - k < (d + 1 + 1) / 2
        · simp only [hk_lo, hdk_lo, ↓reduceIte, hanti_k k hk_le]; ring
        · have hmid : d + 1 - k = k := by omega
          have hanti_mid := hanti_k k hk_le
          rw [hmid] at hanti_mid
          have hrhs0 : rhs.coeff k = 0 := by omega
          simp only [hk_lo, hdk_lo, ↓reduceIte, hrhs0]; ring
    · simp only [hk_le, ↓reduceIte, Polynomial.coeff_neg, coeff_lowTrunc,
        show ¬(k < (d + 1 + 1) / 2) by omega, hrhs_deg k (by omega)]; ring
termination_by d _ _ _ _ _ _ => d
decreasing_by omega

lemma klPoly_rev_eq_sum (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (hG : M.IsFlat G) (hFG : F ⊆ G) :
    revPoly (M.rk G - M.rk F) (M.klPoly F G) =
      ∑ H ∈ M.interval F G, M.charPoly F H * M.klPoly H G :=
  M.klPoly_rev_sub_self_aux (M.rk G - M.rk F) hF hG hFG rfl

/-- **Proudfoot–Xu–Young (2018) Palindromicity Theorem:** For every simple finite matroid `M`,
`t^{rank M} Z_M(t^{-1}) = Z_M(t)`. -/
theorem zPoly_rev_eq_self (M : FinMatroid α) (hS : M.IsSimple) :
    revPoly M.rank M.zPoly = M.zPoly := by
  have hbot : M.botFlat = ∅ := M.botFlat_eq_empty_of_isSimple hS
  have hF0 : M.IsFlat ∅ := M.isFlat_empty_of_isSimple hS
  have hG : M.IsFlat Finset.univ := M.isFlat_univ
  unfold zPoly
  rw [hbot, M.rk_empty, revPoly_sum]
  have hterm : ∀ F ∈ M.interval ∅ Finset.univ,
      revPoly M.rank (Polynomial.X ^ (M.rk F - 0) * M.klPoly F Finset.univ) =
        ∑ H ∈ M.interval F Finset.univ, M.charPoly F H * M.klPoly H Finset.univ := by
    intro F hF
    rw [mem_interval_iff] at hF
    have hle : M.rk F ≤ M.rank := M.rk_mono (Finset.subset_univ F)
    rw [Nat.sub_zero, ← show M.rk F + (M.rank - M.rk F) = M.rank by omega,
      revPoly_X_pow_mul (M.rk F) (M.rank - M.rk F)
        (fun k hk => M.klPoly_coeff_eq_zero_of_gt F Finset.univ hk)]
    exact M.klPoly_rev_eq_sum hF.1 hG hF.2.2
  rw [Finset.sum_congr rfl hterm]
  have hflat :
      ∑ F ∈ M.interval ∅ Finset.univ,
          ∑ H ∈ M.interval F Finset.univ, M.charPoly F H * M.klPoly H Finset.univ =
        ∑ F ∈ M.interval ∅ Finset.univ, ∑ H ∈ M.interval ∅ Finset.univ,
          if F ⊆ H then M.charPoly F H * M.klPoly H Finset.univ else 0 := by
    refine Finset.sum_congr rfl fun F hF => ?_
    rw [mem_interval_iff] at hF
    exact M.sum_interval_super_filter hF.2.1 (fun H => M.charPoly F H * M.klPoly H Finset.univ)
  rw [hflat, Finset.sum_comm]
  refine Finset.sum_congr rfl fun H hH => ?_
  rw [mem_interval_iff] at hH
  rw [← M.sum_interval_sub_filter hH.2.2 (fun F => M.charPoly F H * M.klPoly H Finset.univ),
    ← Finset.sum_mul, M.sum_charPoly_left hF0 hH.1 hH.2.1, M.rk_empty, Nat.sub_zero]

lemma zPoly_coeff_symm (M : FinMatroid α) (hS : M.IsSimple) {k : ℕ} (hk : k ≤ M.rank) :
    M.zPoly.coeff (M.rank - k) = M.zPoly.coeff k := by
  have h := congrArg (fun p : ℤ[X] => p.coeff k) (M.zPoly_rev_eq_self hS)
  rw [coeff_revPoly] at h
  simpa [hk] using h

lemma zPoly_coeff_eq_zero_of_gt (M : FinMatroid α) (hS : M.IsSimple) {k : ℕ}
    (hk : M.rank < k) : M.zPoly.coeff k = 0 := by
  have h := congrArg (fun p : ℤ[X] => p.coeff k) (M.zPoly_rev_eq_self hS)
  rw [coeff_revPoly] at h
  have hnot : ¬(k ≤ M.rank) := by omega
  simpa [hnot] using h.symm

end ZmRank6.FinMatroid
