module

public import ZmRank6.Defs
public import ZmRank6.Palindromic
public import ZmRank6.UniversalRank6
public import ZmRank6.ExactPolyZ

/-!
# Truncated Direct Sum `T(M₁ ⊕ U_{3, n})` (`rank M₁ = 4`, `3 ≤ n`)

Defines:
- `uniformMatroid r n : FinMatroid (Fin n)` with `rk A = min r A.card`.
- `truncSum M₁ M₂ : FinMatroid (α₁ ⊕ α₂)` with
  `rk A = min (M₁.rank + M₂.rank - 1) (M₁.rk (leftPts A) + M₂.rk (rightPts A))`.

For simple rank-4 `M₁` and `3 ≤ n`, proves:
- `truncSum_u3_isSimple`
- `truncSum_u3_rank` (`= 6`)
- `truncSum_u3_isConnected`
- `truncSum_u3_zPoly_coeffs`: exact `12`-scaled coefficients `12 * M.zPoly.coeff {1,2,3}` in
  terms of `6`-scaled rank-`≤ 3` flags of `M₁` and `n`.
-/

@[expose] public section

open scoped BigOperators Classical

namespace ZmRank6.TruncSum

open ZmRank6.FinMatroid
open ZmRank6.ExactPolyZ

/-! ### 1. Uniform Matroid `U_{r, n}` -/

/-- The uniform matroid `U_{r, n}` on `Fin n`. -/
noncomputable def uniformMatroid (r n : ℕ) : FinMatroid (Fin n) where
  rk A := min r A.card
  rk_le_card _ := min_le_right _ _
  rk_mono _ _ h := min_le_min_left r (Finset.card_le_card h)
  rk_submod A B := by
    have hcard := Finset.card_union_add_card_inter A B
    have hleA : (A ∩ B).card ≤ A.card := Finset.card_le_card Finset.inter_subset_left
    have hleB : (A ∩ B).card ≤ B.card := Finset.card_le_card Finset.inter_subset_right
    omega

lemma uniformMatroid_rank (r n : ℕ) (hr : r ≤ n) : (uniformMatroid r n).rank = r := by
  change min r (Finset.univ : Finset (Fin n)).card = r
  rw [Finset.card_univ, Fintype.card_fin]
  exact min_eq_left hr

lemma uniformMatroid_isSimple (r n : ℕ) (hr : 2 ≤ r) : (uniformMatroid r n).IsSimple := by
  intro A hA
  change min r A.card = A.card
  exact min_eq_right (by omega)

/-! ### 2. Generic Truncated Direct Sum `truncSum M₁ M₂` -/

section GenericTruncSum

variable {α₁ α₂ : Type*} [Fintype α₁] [DecidableEq α₁] [Fintype α₂] [DecidableEq α₂]

/-- Left projection of a subset of `α₁ ⊕ α₂`. -/
noncomputable def leftPts (A : Finset (α₁ ⊕ α₂)) : Finset α₁ :=
  Finset.univ.filter (fun x => Sum.inl x ∈ A)

/-- Right projection of a subset of `α₁ ⊕ α₂`. -/
noncomputable def rightPts (A : Finset (α₁ ⊕ α₂)) : Finset α₂ :=
  Finset.univ.filter (fun y => Sum.inr y ∈ A)

/-- Rectangular box `{inl x | x ∈ A₁} ∪ {inr y | y ∈ A₂}`. -/
noncomputable def box (A₁ : Finset α₁) (A₂ : Finset α₂) : Finset (α₁ ⊕ α₂) :=
  Finset.univ.filter (Sum.elim (fun x => x ∈ A₁) (fun y => y ∈ A₂))

@[simp] lemma mem_leftPts {A : Finset (α₁ ⊕ α₂)} {x : α₁} :
    x ∈ leftPts A ↔ Sum.inl x ∈ A := by
  simp [leftPts]

@[simp] lemma mem_rightPts {A : Finset (α₁ ⊕ α₂)} {y : α₂} :
    y ∈ rightPts A ↔ Sum.inr y ∈ A := by
  simp [rightPts]

@[simp] lemma mem_box_inl {A₁ : Finset α₁} {A₂ : Finset α₂} {x : α₁} :
    Sum.inl x ∈ box A₁ A₂ ↔ x ∈ A₁ := by
  simp [box]

@[simp] lemma mem_box_inr {A₁ : Finset α₁} {A₂ : Finset α₂} {y : α₂} :
    Sum.inr y ∈ box A₁ A₂ ↔ y ∈ A₂ := by
  simp [box]

lemma leftPts_box (A₁ : Finset α₁) (A₂ : Finset α₂) :
    leftPts (box A₁ A₂) = A₁ := by ext x; simp

lemma rightPts_box (A₁ : Finset α₁) (A₂ : Finset α₂) :
    rightPts (box A₁ A₂) = A₂ := by ext y; simp

lemma box_leftPts_rightPts (A : Finset (α₁ ⊕ α₂)) :
    box (leftPts A) (rightPts A) = A := by
  ext z; cases z <;> simp

lemma box_inj {A₁ B₁ : Finset α₁} {A₂ B₂ : Finset α₂} :
    box A₁ A₂ = box B₁ B₂ ↔ A₁ = B₁ ∧ A₂ = B₂ := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have := congrArg leftPts h; simpa [leftPts_box] using this
    · have := congrArg rightPts h; simpa [rightPts_box] using this
  · rintro ⟨rfl, rfl⟩; rfl

lemma box_subset_iff {A₁ B₁ : Finset α₁} {A₂ B₂ : Finset α₂} :
    box A₁ A₂ ⊆ box B₁ B₂ ↔ A₁ ⊆ B₁ ∧ A₂ ⊆ B₂ := by
  constructor
  · intro h
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · have := h (mem_box_inl.mpr hx); simpa using this
    · have := h (mem_box_inr.mpr hy); simpa using this
  · rintro ⟨h1, h2⟩ z hz
    cases z with
    | inl x => rw [mem_box_inl] at hz ⊢; exact h1 hz
    | inr y => rw [mem_box_inr] at hz ⊢; exact h2 hz

lemma box_empty_empty : (box ∅ ∅ : Finset (α₁ ⊕ α₂)) = ∅ := by
  ext z; cases z <;> simp

lemma box_univ_univ : (box Finset.univ Finset.univ : Finset (α₁ ⊕ α₂)) = Finset.univ := by
  ext z; cases z <;> simp

lemma leftPts_univ : (leftPts (Finset.univ : Finset (α₁ ⊕ α₂))) = Finset.univ := by ext x; simp
lemma rightPts_univ : (rightPts (Finset.univ : Finset (α₁ ⊕ α₂))) = Finset.univ := by ext y; simp

lemma leftPts_mono {A B : Finset (α₁ ⊕ α₂)} (h : A ⊆ B) : leftPts A ⊆ leftPts B := by
  intro x hx; simp only [mem_leftPts] at hx ⊢; exact h hx

lemma rightPts_mono {A B : Finset (α₁ ⊕ α₂)} (h : A ⊆ B) : rightPts A ⊆ rightPts B := by
  intro y hy; simp only [mem_rightPts] at hy ⊢; exact h hy

lemma leftPts_union (A B : Finset (α₁ ⊕ α₂)) : leftPts (A ∪ B) = leftPts A ∪ leftPts B := by
  ext x; simp [Finset.mem_union]

lemma leftPts_inter (A B : Finset (α₁ ⊕ α₂)) : leftPts (A ∩ B) = leftPts A ∩ leftPts B := by
  ext x; simp [Finset.mem_inter]

lemma rightPts_union (A B : Finset (α₁ ⊕ α₂)) : rightPts (A ∪ B) = rightPts A ∪ rightPts B := by
  ext y; simp [Finset.mem_union]

lemma rightPts_inter (A B : Finset (α₁ ⊕ α₂)) : rightPts (A ∩ B) = rightPts A ∩ rightPts B := by
  ext y; simp [Finset.mem_inter]

lemma card_sum_eq (A : Finset (α₁ ⊕ α₂)) :
    A.card = (leftPts A).card + (rightPts A).card := by
  have him : A = (leftPts A).image Sum.inl ∪ (rightPts A).image Sum.inr := by
    ext z; cases z <;> simp
  have hdisj : Disjoint ((leftPts A).image Sum.inl) ((rightPts A).image Sum.inr) := by
    rw [Finset.disjoint_left]
    simp only [Finset.mem_image, not_exists, not_and]
    rintro _ ⟨_, _, rfl⟩ _ _ h
    cases h
  conv_lhs => rw [him]
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_image_of_injective _ Sum.inr_injective]

lemma leftPts_sdiff_univ (S : Finset (α₁ ⊕ α₂)) :
    leftPts (Finset.univ \ S) = Finset.univ \ leftPts S := by
  ext x; simp [Finset.mem_sdiff]

lemma rightPts_sdiff_univ (S : Finset (α₁ ⊕ α₂)) :
    rightPts (Finset.univ \ S) = Finset.univ \ rightPts S := by
  ext y; simp [Finset.mem_sdiff]

/-- Truncated direct sum `T(M₁ ⊕ M₂)` with truncation rank `rank M₁ + rank M₂ - 1`. -/
noncomputable def truncSum (M₁ : FinMatroid α₁) (M₂ : FinMatroid α₂) : FinMatroid (α₁ ⊕ α₂) where
  rk A := min (M₁.rank + M₂.rank - 1) (M₁.rk (leftPts A) + M₂.rk (rightPts A))
  rk_le_card A := by
    refine (min_le_right _ _).trans ?_
    rw [card_sum_eq]
    exact Nat.add_le_add (M₁.rk_le_card (leftPts A)) (M₂.rk_le_card (rightPts A))
  rk_mono A B h := min_le_min_left _
    (Nat.add_le_add (M₁.rk_mono (leftPts_mono h)) (M₂.rk_mono (rightPts_mono h)))
  rk_submod A B := by
    have hs1 := M₁.rk_submod (leftPts A) (leftPts B)
    have hs2 := M₂.rk_submod (rightPts A) (rightPts B)
    rw [← leftPts_union, ← leftPts_inter] at hs1
    rw [← rightPts_union, ← rightPts_inter] at hs2
    have hma1 := M₁.rk_mono (leftPts_mono (Finset.inter_subset_left : A ∩ B ⊆ A))
    have hmb1 := M₁.rk_mono (leftPts_mono (Finset.inter_subset_right : A ∩ B ⊆ B))
    have hma2 := M₂.rk_mono (rightPts_mono (Finset.inter_subset_left : A ∩ B ⊆ A))
    have hmb2 := M₂.rk_mono (rightPts_mono (Finset.inter_subset_right : A ∩ B ⊆ B))
    omega

end GenericTruncSum

/-! ### 3. Exact Flats, Structural Properties, and Flag Sums for `T(M₁ ⊕ U_{3, n})` -/

section U3TruncSum

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma truncSum_u3_rank (M₁ : FinMatroid α) (h4 : M₁.rank = 4) {n : ℕ} (hn : 3 ≤ n) :
    (truncSum M₁ (uniformMatroid 3 n)).rank = 6 := by
  have h4' : M₁.rk Finset.univ = 4 := h4
  change min (M₁.rank + (uniformMatroid 3 n).rank - 1)
    (M₁.rk (leftPts Finset.univ) + (uniformMatroid 3 n).rk (rightPts Finset.univ)) = 6
  rw [leftPts_univ, rightPts_univ, uniformMatroid_rank 3 n hn, h4, h4']
  change min (4 + 3 - 1) (4 + min 3 (Finset.univ : Finset (Fin n)).card) = 6
  rw [Finset.card_univ, Fintype.card_fin, min_eq_left hn]
  decide

lemma truncSum_u3_isSimple (M₁ : FinMatroid α) (hS : M₁.IsSimple) (h4 : M₁.rank = 4)
    {n : ℕ} (hn : 3 ≤ n) :
    (truncSum M₁ (uniformMatroid 3 n)).IsSimple := by
  intro A hA
  change min (M₁.rank + (uniformMatroid 3 n).rank - 1)
    (M₁.rk (leftPts A) + min 3 (rightPts A).card) = A.card
  rw [uniformMatroid_rank 3 n hn, h4]
  rw [card_sum_eq] at hA ⊢
  have h1 : M₁.rk (leftPts A) = (leftPts A).card := hS (leftPts A) (by omega)
  have h2 : min 3 (rightPts A).card = (rightPts A).card := min_eq_right (by omega)
  rw [h1, h2]
  exact min_eq_right (by omega)

lemma truncSum_u3_isConnected (M₁ : FinMatroid α) (hS : M₁.IsSimple) (h4 : M₁.rank = 4)
    {n : ℕ} (hn : 3 ≤ n) :
    (truncSum M₁ (uniformMatroid 3 n)).IsConnected := by
  set T := truncSum M₁ (uniformMatroid 3 n)
  have hT6 : T.rank = 6 := truncSum_u3_rank M₁ h4 hn
  have hTs : T.IsSimple := truncSum_u3_isSimple M₁ hS h4 hn
  intro S hS1 hSc1
  rw [hT6]
  have hrk_ge1 : ∀ A : Finset (α ⊕ Fin n), 1 ≤ A.card → 1 ≤ T.rk A := fun A hA1 => by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    have hx1 : T.rk {x} = 1 := by simpa using hTs {x} (by simp)
    have hle := T.rk_mono (Finset.singleton_subset_iff.mpr hx)
    omega
  have hgeS := hrk_ge1 S hS1
  have hgeC := hrk_ge1 Sᶜ hSc1
  by_cases h6S : 6 ≤ T.rk S
  · omega
  · by_cases h6C : 6 ≤ T.rk Sᶜ
    · omega
    · have hT_eq : ∀ A : Finset (α ⊕ Fin n), ¬ 6 ≤ T.rk A →
          T.rk A = M₁.rk (leftPts A) + min 3 (rightPts A).card := fun A hnot => by
        change ¬ 6 ≤ min (M₁.rank + (uniformMatroid 3 n).rank - 1)
          (M₁.rk (leftPts A) + min 3 (rightPts A).card) at hnot
        change min (M₁.rank + (uniformMatroid 3 n).rank - 1)
          (M₁.rk (leftPts A) + min 3 (rightPts A).card) = _
        rw [uniformMatroid_rank 3 n hn, h4] at hnot ⊢
        omega
      rw [hT_eq S h6S, hT_eq Sᶜ h6C]
      have hsc_eq : Sᶜ = Finset.univ \ S := by ext x; simp
      rw [hsc_eq]
      have hsub1 := M₁.rk_submod (leftPts S) (leftPts (Finset.univ \ S))
      have hun1 : leftPts S ∪ leftPts (Finset.univ \ S) = Finset.univ := by
        rw [leftPts_sdiff_univ]; ext x; simp [or_comm, Classical.em]
      have hin1 : leftPts S ∩ leftPts (Finset.univ \ S) = ∅ := by
        rw [leftPts_sdiff_univ]; ext x; simp
      rw [hun1, hin1, M₁.rk_empty, add_zero] at hsub1
      change M₁.rank ≤ _ at hsub1
      rw [h4] at hsub1
      have hr_sum : (rightPts S).card + (rightPts (Finset.univ \ S)).card = n := by
        rw [rightPts_sdiff_univ]
        have hdisj : Disjoint (rightPts S) (Finset.univ \ rightPts S) := disjoint_sdiff_self_right
        have hun : rightPts S ∪ (Finset.univ \ rightPts S) = Finset.univ := by
          ext y; simp [or_comm, Classical.em]
        have hcu := congrArg Finset.card hun
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, Fintype.card_fin] at hcu
        exact hcu
      omega

private lemma truncSum_rk_box_le_five (M₁ : FinMatroid α) (h4 : M₁.rank = 4)
    {n : ℕ} (hn : 3 ≤ n) (L : Finset α) (R : Finset (Fin n))
    (hsum : M₁.rk L + min 3 R.card ≤ 5) :
    (truncSum M₁ (uniformMatroid 3 n)).rk (box L R) = M₁.rk L + min 3 R.card := by
  change min (M₁.rank + (uniformMatroid 3 n).rank - 1)
    (M₁.rk (leftPts (box L R)) + min 3 (rightPts (box L R)).card) = _
  rw [leftPts_box, rightPts_box, uniformMatroid_rank 3 n hn, h4]
  exact min_eq_right (by omega)

private lemma truncSum_isFlat_box_of_le (M₁ : FinMatroid α) (h4 : M₁.rank = 4)
    {n : ℕ} (hn : 3 ≤ n) {L : Finset α} {R : Finset (Fin n)}
    (hflatL : M₁.IsFlat L) (hR : R.card ≤ 2) (hsum : M₁.rk L + R.card ≤ 5) :
    (truncSum M₁ (uniformMatroid 3 n)).IsFlat (box L R) := by
  intro z hz
  have hR3 : R.card ≤ 3 := by omega
  have hrkH : (truncSum M₁ (uniformMatroid 3 n)).rk (box L R) = M₁.rk L + R.card := by
    rw [truncSum_rk_box_le_five M₁ h4 hn L R (by omega), min_eq_right hR3]
  rw [hrkH]
  cases z with
  | inl e =>
    have he : e ∉ L := by simpa using hz
    have hlt := hflatL e he
    have hins : insert (Sum.inl e) (box L R) = box (insert e L) R := by
      ext x; cases x <;> simp [Finset.mem_insert]
    rw [hins]
    change M₁.rk L + R.card < min (M₁.rank + (uniformMatroid 3 n).rank - 1)
      (M₁.rk (leftPts (box (insert e L) R)) + min 3 (rightPts (box (insert e L) R)).card)
    rw [leftPts_box, rightPts_box, uniformMatroid_rank 3 n hn, h4, min_eq_right hR3]
    omega
  | inr j =>
    have hj : j ∉ R := by simpa using hz
    have hins : insert (Sum.inr j) (box L R) = box L (insert j R) := by
      ext x; cases x <;> simp [Finset.mem_insert]
    rw [hins]
    change M₁.rk L + R.card < min (M₁.rank + (uniformMatroid 3 n).rank - 1)
      (M₁.rk (leftPts (box L (insert j R))) + min 3 (rightPts (box L (insert j R))).card)
    rw [leftPts_box, rightPts_box, uniformMatroid_rank 3 n hn, h4,
      Finset.card_insert_of_notMem hj, min_eq_right (by omega)]
    omega

private lemma truncSum_isFlat_box_univ (M₁ : FinMatroid α) (h4 : M₁.rank = 4)
    {n : ℕ} (hn : 3 ≤ n) {L : Finset α}
    (hflatL : M₁.IsFlat L) (hL : M₁.rk L ≤ 2) :
    (truncSum M₁ (uniformMatroid 3 n)).IsFlat (box L Finset.univ) := by
  intro z hz
  have hrkH : (truncSum M₁ (uniformMatroid 3 n)).rk (box L Finset.univ) = M₁.rk L + 3 := by
    rw [truncSum_rk_box_le_five M₁ h4 hn L Finset.univ
      (by rw [Finset.card_univ, Fintype.card_fin, min_eq_left hn]; omega),
      Finset.card_univ, Fintype.card_fin, min_eq_left hn]
  rw [hrkH]
  cases z with
  | inl e =>
    have he : e ∉ L := by simpa using hz
    have hlt := hflatL e he
    have hins : insert (Sum.inl e : α ⊕ Fin n) (box L (Finset.univ : Finset (Fin n))) =
        box (insert e L) Finset.univ := by
      ext x; cases x <;> simp [Finset.mem_insert]
    rw [hins]
    change M₁.rk L + 3 < min (M₁.rank + (uniformMatroid 3 n).rank - 1)
      (M₁.rk (leftPts (box (insert e L) Finset.univ)) +
        min 3 (rightPts (box (insert e L) Finset.univ)).card)
    rw [leftPts_box, rightPts_box, uniformMatroid_rank 3 n hn, h4,
      Finset.card_univ, Fintype.card_fin, min_eq_left hn]
    omega
  | inr j =>
    exact False.elim (hz (mem_box_inr.mpr (Finset.mem_univ j)))

private lemma eq_box_of_truncSum_isFlat_le_five (M₁ : FinMatroid α) (h4 : M₁.rank = 4)
    {n : ℕ} (hn : 3 ≤ n) {H : Finset (α ⊕ Fin n)}
    (hflat : (truncSum M₁ (uniformMatroid 3 n)).IsFlat H)
    (hrk : (truncSum M₁ (uniformMatroid 3 n)).rk H ≤ 5) :
    M₁.IsFlat (leftPts H) ∧
      ((rightPts H).card ≤ 2 ∧
          M₁.rk (leftPts H) + (rightPts H).card = (truncSum M₁ (uniformMatroid 3 n)).rk H ∨
       rightPts H = Finset.univ ∧
          M₁.rk (leftPts H) + 3 = (truncSum M₁ (uniformMatroid 3 n)).rk H) := by
  have hT_eq : (truncSum M₁ (uniformMatroid 3 n)).rk H =
      M₁.rk (leftPts H) + min 3 (rightPts H).card := by
    change min (M₁.rank + (uniformMatroid 3 n).rank - 1)
      (M₁.rk (leftPts H) + min 3 (rightPts H).card) ≤ 5 at hrk
    change min (M₁.rank + (uniformMatroid 3 n).rank - 1)
      (M₁.rk (leftPts H) + min 3 (rightPts H).card) = _
    rw [uniformMatroid_rank 3 n hn, h4] at hrk ⊢
    omega
  have hflatL : M₁.IsFlat (leftPts H) := by
    intro e he
    have hze : Sum.inl e ∉ H := by simpa using he
    have hlt := hflat (Sum.inl e) hze
    rw [hT_eq] at hlt
    have hinsL : leftPts (insert (Sum.inl e) H) = insert e (leftPts H) := by
      ext x; simp [Finset.mem_insert]
    have hinsR : rightPts (insert (Sum.inl e) H) = rightPts H := by
      ext y; simp
    have hle : (truncSum M₁ (uniformMatroid 3 n)).rk (insert (Sum.inl e) H) ≤
        M₁.rk (insert e (leftPts H)) + min 3 (rightPts H).card := by
      change min _ (M₁.rk (leftPts _) + (uniformMatroid 3 n).rk (rightPts _)) ≤ _
      rw [hinsL, hinsR]
      exact min_le_right _ _
    omega
  refine ⟨hflatL, ?_⟩
  by_cases hR2 : (rightPts H).card ≤ 2
  · left
    refine ⟨hR2, ?_⟩
    rw [hT_eq, min_eq_right (by omega : (rightPts H).card ≤ 3)]
  · right
    have hR3 : 3 ≤ (rightPts H).card := by omega
    have hRuniv : rightPts H = Finset.univ := by
      rw [Finset.eq_univ_iff_forall]
      intro j
      by_contra hj
      have hzj : Sum.inr j ∉ H := by simpa using hj
      have hlt := hflat (Sum.inr j) hzj
      rw [hT_eq] at hlt
      have hinsL : leftPts (insert (Sum.inr j) H) = leftPts H := by
        ext x; simp
      have hinsR : rightPts (insert (Sum.inr j) H) = insert j (rightPts H) := by
        ext y; simp [Finset.mem_insert]
      have hle : (truncSum M₁ (uniformMatroid 3 n)).rk (insert (Sum.inr j) H) ≤
          M₁.rk (leftPts H) + 3 := by
        change min _ (M₁.rk (leftPts _) + min 3 (rightPts _).card) ≤ _
        rw [hinsL, hinsR]
        exact (min_le_right _ _).trans (Nat.add_le_add_left (min_le_left _ _) _)
      have hmin3 : min 3 (rightPts H).card = 3 := min_eq_left hR3
      omega
    refine ⟨hRuniv, ?_⟩
    rw [hT_eq, hRuniv, Finset.card_univ, Fintype.card_fin, min_eq_left hn]

/-- Exact characterization of `T.slice ∅ (box L R) k` when `R.card ≤ 2` (`M₁.IsFlat L`). -/
lemma slice_box_of_le (M₁ : FinMatroid α) (h4 : M₁.rank = 4) {n : ℕ} (hn : 3 ≤ n)
    {L : Finset α} {R : Finset (Fin n)} (hflatL : M₁.IsFlat L) (hR : R.card ≤ 2)
    (hsum : M₁.rk L + R.card ≤ 5) {k : ℕ} (hk : k ≤ M₁.rk L + R.card) :
    ∀ H' : Finset (α ⊕ Fin n),
      H' ∈ (truncSum M₁ (uniformMatroid 3 n)).slice ∅ (box L R) k ↔
        ∃ L' : Finset α, ∃ R' : Finset (Fin n),
          L' ⊆ L ∧ R' ⊆ R ∧ M₁.IsFlat L' ∧ M₁.rk L' + R'.card = k ∧ H' = box L' R' := by
  intro H'
  set T := truncSum M₁ (uniformMatroid 3 n)
  rw [FinMatroid.mem_slice_iff, T.rk_empty, zero_add]
  constructor
  · rintro ⟨hflat, _, hsub, hrk⟩
    have hL'sub : leftPts H' ⊆ L := by
      have := leftPts_mono hsub; simpa [leftPts_box] using this
    have hR'sub : rightPts H' ⊆ R := by
      have := rightPts_mono hsub; simpa [rightPts_box] using this
    have hR'le2 : (rightPts H').card ≤ 2 := (Finset.card_le_card hR'sub).trans hR
    obtain ⟨hflatL', hcases⟩ := eq_box_of_truncSum_isFlat_le_five M₁ h4 hn hflat
      (by change T.rk H' ≤ 5; omega)
    rcases hcases with ⟨_, hdim⟩ | ⟨hRuniv, _⟩
    · exact ⟨leftPts H', rightPts H', hL'sub, hR'sub, hflatL', hdim.trans hrk,
        (box_leftPts_rightPts H').symm⟩
    · have hcard := Finset.card_le_card hR'sub
      rw [hRuniv, Finset.card_univ, Fintype.card_fin] at hcard
      omega
  · rintro ⟨L', R', hL', hR', hflatL', hdim, rfl⟩
    have hR'le2 : R'.card ≤ 2 := (Finset.card_le_card hR').trans hR
    have hR'le3 : R'.card ≤ 3 := by omega
    refine ⟨truncSum_isFlat_box_of_le M₁ h4 hn hflatL' hR'le2 (by omega),
      Finset.empty_subset _, (box_subset_iff).mpr ⟨hL', hR'⟩, ?_⟩
    rw [truncSum_rk_box_le_five M₁ h4 hn L' R' (by rw [min_eq_right hR'le3]; omega),
      min_eq_right hR'le3, hdim]

/-- Exact characterization of `T.slice ∅ (box L univ) k` (`M₁.IsFlat L`, `k ≤ 5`). -/
lemma slice_box_univ (M₁ : FinMatroid α) (h4 : M₁.rank = 4) {n : ℕ} (hn : 3 ≤ n)
    {L : Finset α} (hflatL : M₁.IsFlat L) {k : ℕ} (hk : k ≤ 5) (hk' : k ≤ M₁.rk L + 3) :
    ∀ H' : Finset (α ⊕ Fin n),
      H' ∈ (truncSum M₁ (uniformMatroid 3 n)).slice ∅ (box L Finset.univ) k ↔
        ∃ L' : Finset α, ∃ R' : Finset (Fin n),
          L' ⊆ L ∧ M₁.IsFlat L' ∧
          ((R'.card ≤ 2 ∧ M₁.rk L' + R'.card = k) ∨
           (R' = Finset.univ ∧ M₁.rk L' + 3 = k)) ∧ H' = box L' R' := by
  intro H'
  set T := truncSum M₁ (uniformMatroid 3 n)
  rw [FinMatroid.mem_slice_iff, T.rk_empty, zero_add]
  constructor
  · rintro ⟨hflat, _, hsub, hrk⟩
    have hL'sub : leftPts H' ⊆ L := by
      have := leftPts_mono hsub; simpa [leftPts_box] using this
    obtain ⟨hflatL', hcases⟩ := eq_box_of_truncSum_isFlat_le_five M₁ h4 hn hflat
      (by change T.rk H' ≤ 5; omega)
    rw [hrk] at hcases
    exact ⟨leftPts H', rightPts H', hL'sub, hflatL', hcases, (box_leftPts_rightPts H').symm⟩
  · rintro ⟨L', R', hL', hflatL', (⟨hR'2, hdim⟩ | ⟨rfl, hdim⟩), rfl⟩
    · have hR'3 : R'.card ≤ 3 := by omega
      refine ⟨truncSum_isFlat_box_of_le M₁ h4 hn hflatL' hR'2 (by omega),
        Finset.empty_subset _, (box_subset_iff).mpr ⟨hL', Finset.subset_univ _⟩, ?_⟩
      rw [truncSum_rk_box_le_five M₁ h4 hn L' R' (by rw [min_eq_right hR'3]; omega),
        min_eq_right hR'3, hdim]
    · refine ⟨truncSum_isFlat_box_univ M₁ h4 hn hflatL' (by omega),
        Finset.empty_subset _, (box_subset_iff).mpr ⟨hL', Finset.subset_univ _⟩, ?_⟩
      rw [truncSum_rk_box_le_five M₁ h4 hn L' Finset.univ
        (by rw [Finset.card_univ, Fintype.card_fin, min_eq_left hn]; omega),
        Finset.card_univ, Fintype.card_fin, min_eq_left hn, hdim]

/-! ### 4. Clean Slice-Sum Partition Lemmas (`sum_slice_box_le` and `sum_slice_box_univ`) -/

private lemma slice_left_mem_iff (M₁ : FinMatroid α) {L L' : Finset α} (i : ℕ) :
    L' ∈ M₁.slice ∅ L i ↔ L' ⊆ L ∧ M₁.IsFlat L' ∧ M₁.rk L' = i := by
  rw [FinMatroid.mem_slice_iff, M₁.rk_empty, zero_add]
  exact ⟨fun ⟨h1, _, h3, h4⟩ => ⟨h3, h1, h4⟩, fun ⟨h1, h2, h3⟩ => ⟨h2, Finset.empty_subset _, h1, h3⟩⟩

private lemma slice_card_disjoint {n j₁ j₂ : ℕ} (hne : j₁ ≠ j₂)
    (A₁ A₂ : Finset (Finset (α ⊕ Fin n)))
    (h1 : ∀ H ∈ A₁, (rightPts H).card = j₁) (h2 : ∀ H ∈ A₂, (rightPts H).card = j₂) :
    Disjoint A₁ A₂ := by
  rw [Finset.disjoint_left]
  intro H hx1 hx2
  have c1 := h1 H hx1
  have c2 := h2 H hx2
  omega

private lemma slice_univ_disjoint {n j : ℕ} (hj : j < n)
    (A₁ A₂ : Finset (Finset (α ⊕ Fin n)))
    (h1 : ∀ H ∈ A₁, (rightPts H).card = j) (h2 : ∀ H ∈ A₂, rightPts H = Finset.univ) :
    Disjoint A₁ A₂ := by
  rw [Finset.disjoint_left]
  intro H hx1 hx2
  have c1 := h1 H hx1
  have c2 := h2 H hx2
  rw [c2, Finset.card_univ, Fintype.card_fin] at c1
  omega

private lemma sum_slice_box_le (M₁ : FinMatroid α) (h4 : M₁.rank = 4) {n : ℕ} (hn : 3 ≤ n)
    {L : Finset α} {R : Finset (Fin n)} (hflatL : M₁.IsFlat L) (hR : R.card ≤ 2)
    (hsum : M₁.rk L + R.card ≤ 5) {k : ℕ} (hk : k ≤ M₁.rk L + R.card)
    (g : Finset (α ⊕ Fin n) → ℤ) :
    ∑ H' ∈ (truncSum M₁ (uniformMatroid 3 n)).slice ∅ (box L R) k, g H' =
      (∑ L' ∈ M₁.slice ∅ L k, g (box L' ∅)) +
      (if 1 ≤ k then ∑ p ∈ (M₁.slice ∅ L (k - 1) ×ˢ R.powersetCard 1), g (box p.1 p.2) else 0) +
      (if 2 ≤ k then ∑ p ∈ (M₁.slice ∅ L (k - 2) ×ˢ R.powersetCard 2), g (box p.1 p.2) else 0) := by
  let S0 := (M₁.slice ∅ L k).image (fun L' => box L' (∅ : Finset (Fin n)))
  let S1 := if 1 ≤ k then (M₁.slice ∅ L (k - 1) ×ˢ R.powersetCard 1).image
      (fun p => box p.1 p.2) else ∅
  let S2 := if 2 ≤ k then (M₁.slice ∅ L (k - 2) ×ˢ R.powersetCard 2).image
      (fun p => box p.1 p.2) else ∅
  have heq : (truncSum M₁ (uniformMatroid 3 n)).slice ∅ (box L R) k = S0 ∪ S1 ∪ S2 := by
    ext H'
    rw [slice_box_of_le M₁ h4 hn hflatL hR hsum hk]
    simp only [Finset.mem_union, S0, S1, S2]
    constructor
    · rintro ⟨L', R', hL', hR', hflatL', hdim, rfl⟩
      have hR'2 : R'.card ≤ 2 := (Finset.card_le_card hR').trans hR
      have hcases : R'.card = 0 ∨ R'.card = 1 ∨ R'.card = 2 := by omega
      rcases hcases with h0 | h1 | h2
      · left; left
        rw [Finset.card_eq_zero.mp h0]
        exact Finset.mem_image.mpr ⟨L', (slice_left_mem_iff M₁ k).mpr ⟨hL', hflatL', by omega⟩, rfl⟩
      · left; right
        have hk1 : 1 ≤ k := by omega
        rw [if_pos hk1, Finset.mem_image]
        exact ⟨⟨L', R'⟩, Finset.mem_product.mpr
          ⟨(slice_left_mem_iff M₁ (k - 1)).mpr ⟨hL', hflatL', by dsimp; omega⟩,
            Finset.mem_powersetCard.mpr ⟨hR', h1⟩⟩, rfl⟩
      · right
        have hk2 : 2 ≤ k := by omega
        rw [if_pos hk2, Finset.mem_image]
        exact ⟨⟨L', R'⟩, Finset.mem_product.mpr
          ⟨(slice_left_mem_iff M₁ (k - 2)).mpr ⟨hL', hflatL', by dsimp; omega⟩,
            Finset.mem_powersetCard.mpr ⟨hR', h2⟩⟩, rfl⟩
    · rintro ((h0 | h1) | h2)
      · obtain ⟨L', hL'm, rfl⟩ := Finset.mem_image.mp h0
        obtain ⟨hL's, hflatL', hrkL'⟩ := (slice_left_mem_iff M₁ k).mp hL'm
        exact ⟨L', ∅, hL's, Finset.empty_subset R, hflatL', by simp [hrkL'], rfl⟩
      · by_cases hk1 : 1 ≤ k
        · rw [if_pos hk1, Finset.mem_image] at h1
          obtain ⟨⟨L', R'⟩, hmem, rfl⟩ := h1
          obtain ⟨hL'm, hR'm⟩ := Finset.mem_product.mp hmem
          dsimp only at hL'm hR'm
          obtain ⟨hL's, hflatL', hrkL'⟩ := (slice_left_mem_iff M₁ (k - 1)).mp hL'm
          obtain ⟨hR's, hR'c⟩ := Finset.mem_powersetCard.mp hR'm
          exact ⟨L', R', hL's, hR's, hflatL', by omega, rfl⟩
        · rw [if_neg hk1] at h1; simp at h1
      · by_cases hk2 : 2 ≤ k
        · rw [if_pos hk2, Finset.mem_image] at h2
          obtain ⟨⟨L', R'⟩, hmem, rfl⟩ := h2
          obtain ⟨hL'm, hR'm⟩ := Finset.mem_product.mp hmem
          dsimp only at hL'm hR'm
          obtain ⟨hL's, hflatL', hrkL'⟩ := (slice_left_mem_iff M₁ (k - 2)).mp hL'm
          obtain ⟨hR's, hR'c⟩ := Finset.mem_powersetCard.mp hR'm
          exact ⟨L', R', hL's, hR's, hflatL', by omega, rfl⟩
        · rw [if_neg hk2] at h2; simp at h2
  have hS0 : ∀ H ∈ S0, (rightPts H).card = 0 := fun H hH => by
    obtain ⟨L', _, rfl⟩ := Finset.mem_image.mp hH; simp [rightPts_box]
  have hS1 : ∀ H ∈ S1, (rightPts H).card = 1 := fun H hH => by
    by_cases hk1 : 1 ≤ k
    · simp only [S1, if_pos hk1, Finset.mem_image] at hH
      obtain ⟨⟨L', R'⟩, hmem, rfl⟩ := hH
      rw [rightPts_box]
      exact (Finset.mem_powersetCard.mp (Finset.mem_product.mp hmem).2).2
    · simp [S1, if_neg hk1] at hH
  have hS2 : ∀ H ∈ S2, (rightPts H).card = 2 := fun H hH => by
    by_cases hk2 : 2 ≤ k
    · simp only [S2, if_pos hk2, Finset.mem_image] at hH
      obtain ⟨⟨L', R'⟩, hmem, rfl⟩ := hH
      rw [rightPts_box]
      exact (Finset.mem_powersetCard.mp (Finset.mem_product.mp hmem).2).2
    · simp [S2, if_neg hk2] at hH
  have hd01 : Disjoint S0 S1 := slice_card_disjoint (by decide : (0 : ℕ) ≠ 1) S0 S1 hS0 hS1
  have hd02 : Disjoint S0 S2 := slice_card_disjoint (by decide : (0 : ℕ) ≠ 2) S0 S2 hS0 hS2
  have hd12 : Disjoint S1 S2 := slice_card_disjoint (by decide : (1 : ℕ) ≠ 2) S1 S2 hS1 hS2
  have hd01_2 : Disjoint (S0 ∪ S1) S2 := Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩
  rw [heq, Finset.sum_union hd01_2, Finset.sum_union hd01]
  have hinj0 : Function.Injective (fun L' : Finset α => box L' (∅ : Finset (Fin n))) :=
    fun _ _ h => (box_inj.mp h).1
  have hinjP : Function.Injective (fun p : Finset α × Finset (Fin n) => box p.1 p.2) :=
    fun ⟨_, _⟩ ⟨_, _⟩ h => Prod.ext (box_inj.mp h).1 (box_inj.mp h).2
  have s0_eq : ∑ H ∈ S0, g H = ∑ L' ∈ M₁.slice ∅ L k, g (box L' ∅) :=
    Finset.sum_image (fun x _ y _ h => hinj0 h)
  have s1_eq : ∑ H ∈ S1, g H =
      if 1 ≤ k then ∑ p ∈ (M₁.slice ∅ L (k - 1) ×ˢ R.powersetCard 1), g (box p.1 p.2) else 0 := by
    by_cases hk1 : 1 ≤ k
    · simp only [S1, if_pos hk1]
      exact Finset.sum_image (fun x _ y _ h => hinjP h)
    · simp [S1, hk1]
  have s2_eq : ∑ H ∈ S2, g H =
      if 2 ≤ k then ∑ p ∈ (M₁.slice ∅ L (k - 2) ×ˢ R.powersetCard 2), g (box p.1 p.2) else 0 := by
    by_cases hk2 : 2 ≤ k
    · simp only [S2, if_pos hk2]
      exact Finset.sum_image (fun x _ y _ h => hinjP h)
    · simp [S2, hk2]
  rw [s0_eq, s1_eq, s2_eq]

private lemma sum_slice_box_univ (M₁ : FinMatroid α) (h4 : M₁.rank = 4) {n : ℕ} (hn : 3 ≤ n)
    {L : Finset α} (hflatL : M₁.IsFlat L) {k : ℕ} (hk : k ≤ 5) (hk' : k ≤ M₁.rk L + 3)
    (g : Finset (α ⊕ Fin n) → ℤ) :
    ∑ H' ∈ (truncSum M₁ (uniformMatroid 3 n)).slice ∅ (box L Finset.univ) k, g H' =
      (∑ L' ∈ M₁.slice ∅ L k, g (box L' ∅)) +
      (if 1 ≤ k then ∑ p ∈ (M₁.slice ∅ L (k - 1) ×ˢ (Finset.univ : Finset (Fin n)).powersetCard 1),
        g (box p.1 p.2) else 0) +
      (if 2 ≤ k then ∑ p ∈ (M₁.slice ∅ L (k - 2) ×ˢ (Finset.univ : Finset (Fin n)).powersetCard 2),
        g (box p.1 p.2) else 0) +
      (if 3 ≤ k then ∑ L' ∈ M₁.slice ∅ L (k - 3), g (box L' Finset.univ) else 0) := by
  let S0 := (M₁.slice ∅ L k).image (fun L' => box L' (∅ : Finset (Fin n)))
  let S1 := if 1 ≤ k then (M₁.slice ∅ L (k - 1) ×ˢ (Finset.univ : Finset (Fin n)).powersetCard 1).image
      (fun p => box p.1 p.2) else ∅
  let S2 := if 2 ≤ k then (M₁.slice ∅ L (k - 2) ×ˢ (Finset.univ : Finset (Fin n)).powersetCard 2).image
      (fun p => box p.1 p.2) else ∅
  let SU := if 3 ≤ k then (M₁.slice ∅ L (k - 3)).image
      (fun L' => box L' (Finset.univ : Finset (Fin n))) else ∅
  have heq : (truncSum M₁ (uniformMatroid 3 n)).slice ∅ (box L Finset.univ) k = S0 ∪ S1 ∪ S2 ∪ SU := by
    ext H'
    rw [slice_box_univ M₁ h4 hn hflatL hk hk']
    simp only [Finset.mem_union, S0, S1, S2, SU]
    constructor
    · rintro ⟨L', R', hL', hflatL', (⟨hR'2, hdim⟩ | ⟨rfl, hdim⟩), rfl⟩
      · have hcases : R'.card = 0 ∨ R'.card = 1 ∨ R'.card = 2 := by omega
        rcases hcases with h0 | h1 | h2
        · left; left; left
          rw [Finset.card_eq_zero.mp h0]
          exact Finset.mem_image.mpr ⟨L', (slice_left_mem_iff M₁ k).mpr ⟨hL', hflatL', by omega⟩, rfl⟩
        · left; left; right
          have hk1 : 1 ≤ k := by omega
          rw [if_pos hk1, Finset.mem_image]
          exact ⟨⟨L', R'⟩, Finset.mem_product.mpr
            ⟨(slice_left_mem_iff M₁ (k - 1)).mpr ⟨hL', hflatL', by dsimp; omega⟩,
              Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h1⟩⟩, rfl⟩
        · left; right
          have hk2 : 2 ≤ k := by omega
          rw [if_pos hk2, Finset.mem_image]
          exact ⟨⟨L', R'⟩, Finset.mem_product.mpr
            ⟨(slice_left_mem_iff M₁ (k - 2)).mpr ⟨hL', hflatL', by dsimp; omega⟩,
              Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h2⟩⟩, rfl⟩
      · right
        have hk3 : 3 ≤ k := by omega
        rw [if_pos hk3, Finset.mem_image]
        exact ⟨L', (slice_left_mem_iff M₁ (k - 3)).mpr ⟨hL', hflatL', by omega⟩, rfl⟩
    · rintro (((h0 | h1) | h2) | hU)
      · obtain ⟨L', hL'm, rfl⟩ := Finset.mem_image.mp h0
        obtain ⟨hL's, hflatL', hrkL'⟩ := (slice_left_mem_iff M₁ k).mp hL'm
        exact ⟨L', ∅, hL's, hflatL', Or.inl ⟨by simp, by simp [hrkL']⟩, rfl⟩
      · by_cases hk1 : 1 ≤ k
        · rw [if_pos hk1, Finset.mem_image] at h1
          obtain ⟨⟨L', R'⟩, hmem, rfl⟩ := h1
          obtain ⟨hL'm, hR'm⟩ := Finset.mem_product.mp hmem
          dsimp only at hL'm hR'm
          obtain ⟨hL's, hflatL', hrkL'⟩ := (slice_left_mem_iff M₁ (k - 1)).mp hL'm
          obtain ⟨_, hR'c⟩ := Finset.mem_powersetCard.mp hR'm
          exact ⟨L', R', hL's, hflatL', Or.inl ⟨by omega, by omega⟩, rfl⟩
        · rw [if_neg hk1] at h1; simp at h1
      · by_cases hk2 : 2 ≤ k
        · rw [if_pos hk2, Finset.mem_image] at h2
          obtain ⟨⟨L', R'⟩, hmem, rfl⟩ := h2
          obtain ⟨hL'm, hR'm⟩ := Finset.mem_product.mp hmem
          dsimp only at hL'm hR'm
          obtain ⟨hL's, hflatL', hrkL'⟩ := (slice_left_mem_iff M₁ (k - 2)).mp hL'm
          obtain ⟨_, hR'c⟩ := Finset.mem_powersetCard.mp hR'm
          exact ⟨L', R', hL's, hflatL', Or.inl ⟨by omega, by omega⟩, rfl⟩
        · rw [if_neg hk2] at h2; simp at h2
      · by_cases hk3 : 3 ≤ k
        · rw [if_pos hk3, Finset.mem_image] at hU
          obtain ⟨L', hL'm, rfl⟩ := hU
          obtain ⟨hL's, hflatL', hrkL'⟩ := (slice_left_mem_iff M₁ (k - 3)).mp hL'm
          exact ⟨L', Finset.univ, hL's, hflatL', Or.inr ⟨rfl, by omega⟩, rfl⟩
        · rw [if_neg hk3] at hU; simp at hU
  have hS0 : ∀ H ∈ S0, (rightPts H).card = 0 := fun H hH => by
    obtain ⟨L', _, rfl⟩ := Finset.mem_image.mp hH; simp [rightPts_box]
  have hS1 : ∀ H ∈ S1, (rightPts H).card = 1 := fun H hH => by
    by_cases hk1 : 1 ≤ k
    · simp only [S1, if_pos hk1, Finset.mem_image] at hH
      obtain ⟨⟨L', R'⟩, hmem, rfl⟩ := hH
      rw [rightPts_box]
      exact (Finset.mem_powersetCard.mp (Finset.mem_product.mp hmem).2).2
    · simp [S1, if_neg hk1] at hH
  have hS2 : ∀ H ∈ S2, (rightPts H).card = 2 := fun H hH => by
    by_cases hk2 : 2 ≤ k
    · simp only [S2, if_pos hk2, Finset.mem_image] at hH
      obtain ⟨⟨L', R'⟩, hmem, rfl⟩ := hH
      rw [rightPts_box]
      exact (Finset.mem_powersetCard.mp (Finset.mem_product.mp hmem).2).2
    · simp [S2, if_neg hk2] at hH
  have hSU : ∀ H ∈ SU, rightPts H = Finset.univ := fun H hH => by
    by_cases hk3 : 3 ≤ k
    · simp only [SU, if_pos hk3, Finset.mem_image] at hH
      obtain ⟨L', _, rfl⟩ := hH
      simp [rightPts_box]
    · simp [SU, if_neg hk3] at hH
  have hd01 : Disjoint S0 S1 := slice_card_disjoint (by decide : (0 : ℕ) ≠ 1) S0 S1 hS0 hS1
  have hd02 : Disjoint S0 S2 := slice_card_disjoint (by decide : (0 : ℕ) ≠ 2) S0 S2 hS0 hS2
  have hd12 : Disjoint S1 S2 := slice_card_disjoint (by decide : (1 : ℕ) ≠ 2) S1 S2 hS1 hS2
  have hd0U : Disjoint S0 SU := slice_univ_disjoint (by omega) S0 SU hS0 hSU
  have hd1U : Disjoint S1 SU := slice_univ_disjoint (by omega) S1 SU hS1 hSU
  have hd2U : Disjoint S2 SU := slice_univ_disjoint (by omega) S2 SU hS2 hSU
  have hd01_2 : Disjoint (S0 ∪ S1) S2 := Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩
  have hd012_U : Disjoint (S0 ∪ S1 ∪ S2) SU :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hd0U, hd1U⟩, hd2U⟩
  rw [heq, Finset.sum_union hd012_U, Finset.sum_union hd01_2, Finset.sum_union hd01]
  have hinj0 : Function.Injective (fun L' : Finset α => box L' (∅ : Finset (Fin n))) :=
    fun _ _ h => (box_inj.mp h).1
  have hinjU : Function.Injective (fun L' : Finset α => box L' (Finset.univ : Finset (Fin n))) :=
    fun _ _ h => (box_inj.mp h).1
  have hinjP : Function.Injective (fun p : Finset α × Finset (Fin n) => box p.1 p.2) :=
    fun ⟨_, _⟩ ⟨_, _⟩ h => Prod.ext (box_inj.mp h).1 (box_inj.mp h).2
  have s0_eq : ∑ H ∈ S0, g H = ∑ L' ∈ M₁.slice ∅ L k, g (box L' ∅) :=
    Finset.sum_image (fun x _ y _ h => hinj0 h)
  have s1_eq : ∑ H ∈ S1, g H =
      if 1 ≤ k then ∑ p ∈ (M₁.slice ∅ L (k - 1) ×ˢ (Finset.univ : Finset (Fin n)).powersetCard 1),
        g (box p.1 p.2) else 0 := by
    by_cases hk1 : 1 ≤ k
    · simp only [S1, if_pos hk1]
      exact Finset.sum_image (fun x _ y _ h => hinjP h)
    · simp [S1, hk1]
  have s2_eq : ∑ H ∈ S2, g H =
      if 2 ≤ k then ∑ p ∈ (M₁.slice ∅ L (k - 2) ×ˢ (Finset.univ : Finset (Fin n)).powersetCard 2),
        g (box p.1 p.2) else 0 := by
    by_cases hk2 : 2 ≤ k
    · simp only [S2, if_pos hk2]
      exact Finset.sum_image (fun x _ y _ h => hinjP h)
    · simp [S2, hk2]
  have sU_eq : ∑ H ∈ SU, g H =
      if 3 ≤ k then ∑ L' ∈ M₁.slice ∅ L (k - 3), g (box L' Finset.univ) else 0 := by
    by_cases hk3 : 3 ≤ k
    · simp only [SU, if_pos hk3]
      exact Finset.sum_image (fun x _ y _ h => hinjU h)
    · simp [SU, hk3]
  rw [s0_eq, s1_eq, s2_eq, sU_eq]

/-! ### 5. Local Flag Formulas (`c1, c2, c12, c3, c13`) -/

private lemma card_slice_zero_eq_one (M₁ : FinMatroid α) (hS : M₁.IsSimple)
    {L : Finset α} : (M₁.slice ∅ L 0).card = 1 := by
  rw [M₁.slice_zero (M₁.isFlat_empty_of_isSimple hS) (Finset.empty_subset _), Finset.card_singleton]

private lemma sum_slice_zero (M₁ : FinMatroid α) (hS : M₁.IsSimple)
    {L : Finset α} (h : Finset α → ℤ) :
    ∑ L' ∈ M₁.slice ∅ L 0, h L' = h ∅ := by
  rw [M₁.slice_zero (M₁.isFlat_empty_of_isSimple hS) (Finset.empty_subset _), Finset.sum_singleton]

private lemma choose_zero_two : Nat.choose 0 2 = 0 := by decide
private lemma choose_one_two : Nat.choose 1 2 = 0 := by decide
private lemma choose_two_two : Nat.choose 2 2 = 1 := by decide

private lemma slice_rk_gt_eq_empty (M₁ : FinMatroid α) {L : Finset α} {i : ℕ}
    (hgt : M₁.rk L < i) : M₁.slice ∅ L i = ∅ := by
  ext L'
  simp only [slice_left_mem_iff, Finset.notMem_empty, iff_false, not_and]
  intro hL' _ hrkL'
  have hle := M₁.rk_mono hL'
  omega

private lemma card_powerset_one {n : ℕ} (R : Finset (Fin n)) :
    (R.powersetCard 1).card = R.card := by
  rw [Finset.card_powersetCard, Nat.choose_one_right]

private lemma card_powerset_two {n : ℕ} (R : Finset (Fin n)) :
    (R.powersetCard 2).card = Nat.choose R.card 2 :=
  Finset.card_powersetCard 2 R

private lemma sum_prod_left_const {β γ : Type*} (s : Finset β) (t : Finset γ) (f : β → ℤ) :
    ∑ p ∈ s ×ˢ t, f p.1 = (t.card : ℤ) * ∑ x ∈ s, f x := by
  rw [Finset.sum_product]
  simp_rw [Finset.sum_const, nsmul_eq_mul]
  rw [← Finset.mul_sum]

private lemma c1_of_rk_eq_one (M₁ : FinMatroid α) (hS : M₁.IsSimple) {L' : Finset α}
    (hL' : M₁.IsFlat L') (hrk : M₁.rk L' = 1) : M₁.c1 ∅ L' = 1 := by
  rw [FinMatroid.c1]
  have hd : M₁.rk L' - M₁.rk ∅ = 1 := by rw [hrk, M₁.rk_empty]
  rw [M₁.slice_top_of_eq hL' (Finset.empty_subset _) hd, Finset.card_singleton]
  rfl

private lemma c2_of_rk_eq_two (M₁ : FinMatroid α) {L' : Finset α}
    (hL' : M₁.IsFlat L') (hrk : M₁.rk L' = 2) : M₁.c2 ∅ L' = 1 := by
  rw [FinMatroid.c2]
  have hd : M₁.rk L' - M₁.rk ∅ = 2 := by rw [hrk, M₁.rk_empty]
  rw [M₁.slice_top_of_eq hL' (Finset.empty_subset _) hd, Finset.card_singleton]
  rfl

private lemma c12_of_rk_eq_two (M₁ : FinMatroid α) {L' : Finset α}
    (hL' : M₁.IsFlat L') (hrk : M₁.rk L' = 2) : M₁.c12 ∅ L' = M₁.c1 ∅ L' := by
  rw [FinMatroid.c12]
  have hd : M₁.rk L' - M₁.rk ∅ = 2 := by rw [hrk, M₁.rk_empty]
  rw [M₁.slice_top_of_eq hL' (Finset.empty_subset _) hd, Finset.sum_singleton]

private lemma c3_of_rk_eq_three (M₁ : FinMatroid α) {L' : Finset α}
    (hL' : M₁.IsFlat L') (hrk : M₁.rk L' = 3) : M₁.c3 ∅ L' = 1 := by
  rw [FinMatroid.c3]
  have hd : M₁.rk L' - M₁.rk ∅ = 3 := by rw [hrk, M₁.rk_empty]
  rw [M₁.slice_top_of_eq hL' (Finset.empty_subset _) hd, Finset.card_singleton]
  rfl

private lemma c13_of_rk_eq_three (M₁ : FinMatroid α) {L' : Finset α}
    (hL' : M₁.IsFlat L') (hrk : M₁.rk L' = 3) : M₁.c13 ∅ L' = M₁.c1 ∅ L' := by
  rw [FinMatroid.c13]
  have hd : M₁.rk L' - M₁.rk ∅ = 3 := by rw [hrk, M₁.rk_empty]
  rw [M₁.slice_top_of_eq hL' (Finset.empty_subset _) hd, Finset.sum_singleton]

private lemma c23_of_rk_eq_three (M₁ : FinMatroid α) {L' : Finset α}
    (hL' : M₁.IsFlat L') (hrk : M₁.rk L' = 3) : M₁.c23 ∅ L' = M₁.c2 ∅ L' := by
  rw [FinMatroid.c23]
  have hd : M₁.rk L' - M₁.rk ∅ = 3 := by rw [hrk, M₁.rk_empty]
  rw [M₁.slice_top_of_eq hL' (Finset.empty_subset _) hd, Finset.sum_singleton]

private lemma c123_of_rk_eq_three (M₁ : FinMatroid α) {L' : Finset α}
    (hL' : M₁.IsFlat L') (hrk : M₁.rk L' = 3) : M₁.c123 ∅ L' = M₁.c12 ∅ L' := by
  rw [FinMatroid.c123]
  have hd : M₁.rk L' - M₁.rk ∅ = 3 := by rw [hrk, M₁.rk_empty]
  rw [M₁.slice_top_of_eq hL' (Finset.empty_subset _) hd, Finset.sum_singleton]

private lemma c1_empty_left (M₁ : FinMatroid α) : M₁.c1 ∅ ∅ = 0 := by
  rw [FinMatroid.c1]
  have hem : M₁.slice ∅ ∅ 1 = ∅ := slice_rk_gt_eq_empty M₁ (by rw [M₁.rk_empty]; decide)
  rw [hem, Finset.card_empty]
  rfl

private lemma T_c1_box_le (M₁ : FinMatroid α) (hS : M₁.IsSimple) (h4 : M₁.rank = 4)
    {n : ℕ} (hn : 3 ≤ n) {L : Finset α} {R : Finset (Fin n)}
    (hflatL : M₁.IsFlat L) (hR : R.card ≤ 2) (hsum : M₁.rk L + R.card ≤ 5)
    (hne0 : 1 ≤ M₁.rk L + R.card) :
    (truncSum M₁ (uniformMatroid 3 n)).c1 ∅ (box L R) = M₁.c1 ∅ L + (R.card : ℤ) := by
  rw [FinMatroid.c1]
  have hs := sum_slice_box_le M₁ h4 hn hflatL hR hsum hne0 (fun _ => (1 : ℤ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_product,
    card_slice_zero_eq_one M₁ hS, card_powerset_one, one_mul, Nat.sub_self,
    if_pos (le_rfl), if_neg (by decide : ¬ (2 ≤ 1)), add_zero] at hs
  rw [hs]
  rfl

private lemma T_c2_box_le (M₁ : FinMatroid α) (hS : M₁.IsSimple) (h4 : M₁.rank = 4)
    {n : ℕ} (hn : 3 ≤ n) {L : Finset α} {R : Finset (Fin n)}
    (hflatL : M₁.IsFlat L) (hR : R.card ≤ 2) (hsum : M₁.rk L + R.card ≤ 5)
    (hge2 : 2 ≤ M₁.rk L + R.card) :
    (truncSum M₁ (uniformMatroid 3 n)).c2 ∅ (box L R) =
      M₁.c2 ∅ L + M₁.c1 ∅ L * (R.card : ℤ) + (Nat.choose R.card 2 : ℤ) := by
  rw [FinMatroid.c2]
  have hs := sum_slice_box_le M₁ h4 hn hflatL hR hsum hge2 (fun _ => (1 : ℤ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_product,
    card_slice_zero_eq_one M₁ hS, card_powerset_one, card_powerset_two, one_mul,
    Nat.sub_self, show (2 : ℕ) - 1 = 1 from rfl,
    if_pos (by decide : 1 ≤ 2), if_pos (le_rfl)] at hs
  rw [hs]
  push_cast
  rfl

private lemma T_c12_box_le (M₁ : FinMatroid α) (hS : M₁.IsSimple) (h4 : M₁.rank = 4)
    {n : ℕ} (hn : 3 ≤ n) {L : Finset α} {R : Finset (Fin n)}
    (hflatL : M₁.IsFlat L) (hR : R.card ≤ 2) (hsum : M₁.rk L + R.card ≤ 5)
    (hge2 : 2 ≤ M₁.rk L + R.card) :
    (truncSum M₁ (uniformMatroid 3 n)).c12 ∅ (box L R) =
      M₁.c12 ∅ L + 2 * M₁.c1 ∅ L * (R.card : ℤ) + 2 * (Nat.choose R.card 2 : ℤ) := by
  set T := truncSum M₁ (uniformMatroid 3 n)
  rw [FinMatroid.c12]
  have hs := sum_slice_box_le M₁ h4 hn hflatL hR hsum hge2 (fun H' => T.c1 ∅ H')
  simp only [show (2 : ℕ) - 1 = 1 from rfl, Nat.sub_self,
    if_pos (by decide : 1 ≤ 2), if_pos (le_rfl)] at hs
  have s0 : ∑ L' ∈ M₁.slice ∅ L 2, T.c1 ∅ (box L' (∅ : Finset (Fin n))) = M₁.c12 ∅ L := by
    rw [FinMatroid.c12]
    refine Finset.sum_congr rfl fun L' hL' => ?_
    obtain ⟨_, hfl, hrk⟩ := (slice_left_mem_iff M₁ 2).mp hL'
    rw [T_c1_box_le M₁ hS h4 hn hfl (by simp) (by rw [Finset.card_empty, hrk]; decide)
      (by rw [Finset.card_empty, hrk]; decide)]
    simp
  have s1 : ∑ p ∈ M₁.slice ∅ L 1 ×ˢ R.powersetCard 1, T.c1 ∅ (box p.1 p.2) =
      2 * (R.card : ℤ) * M₁.c1 ∅ L := by
    have hcongr : ∑ p ∈ M₁.slice ∅ L 1 ×ˢ R.powersetCard 1, T.c1 ∅ (box p.1 p.2) =
        ∑ _p ∈ M₁.slice ∅ L 1 ×ˢ R.powersetCard 1, (2 : ℤ) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      obtain ⟨h1m, h2m⟩ := Finset.mem_product.mp hp
      obtain ⟨_, hfl, hrk⟩ := (slice_left_mem_iff M₁ 1).mp h1m
      have hpc := (Finset.mem_powersetCard.mp h2m).2
      rw [T_c1_box_le M₁ hS h4 hn hfl (by omega) (by omega) (by omega),
        c1_of_rk_eq_one M₁ hS hfl hrk, hpc]
      norm_num
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, Finset.card_product, card_powerset_one]
    push_cast
    change _ * (2 : ℤ) = 2 * (R.card : ℤ) * M₁.c1 ∅ L
    rw [FinMatroid.c1]
    ring
  have s2 : ∑ p ∈ M₁.slice ∅ L 0 ×ˢ R.powersetCard 2, T.c1 ∅ (box p.1 p.2) =
      2 * (Nat.choose R.card 2 : ℤ) := by
    have hcongr : ∑ p ∈ M₁.slice ∅ L 0 ×ˢ R.powersetCard 2, T.c1 ∅ (box p.1 p.2) =
        ∑ _p ∈ M₁.slice ∅ L 0 ×ˢ R.powersetCard 2, (2 : ℤ) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      obtain ⟨h1m, h2m⟩ := Finset.mem_product.mp hp
      obtain ⟨_, hfl, hrk⟩ := (slice_left_mem_iff M₁ 0).mp h1m
      have hpc := (Finset.mem_powersetCard.mp h2m).2
      rw [T_c1_box_le M₁ hS h4 hn hfl (by omega) (by omega) (by omega)]
      have hL0 : p.1 = ∅ := (M₁.eq_of_subset_of_rk_eq (M₁.isFlat_empty_of_isSimple hS)
        (Finset.empty_subset _) (by rw [M₁.rk_empty, hrk])).symm
      rw [hL0, c1_empty_left, hpc]
      norm_num
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, Finset.card_product, card_slice_zero_eq_one M₁ hS,
      card_powerset_two, one_mul]
    push_cast; ring
  rw [hs, s0, s1, s2]
  ring

private lemma T_c3_box_le (M₁ : FinMatroid α) (hS : M₁.IsSimple) (h4 : M₁.rank = 4)
    {n : ℕ} (hn : 3 ≤ n) {L : Finset α} {R : Finset (Fin n)}
    (hflatL : M₁.IsFlat L) (hR : R.card ≤ 2) (hsum : M₁.rk L + R.card ≤ 5)
    (hge3 : 3 ≤ M₁.rk L + R.card) :
    (truncSum M₁ (uniformMatroid 3 n)).c3 ∅ (box L R) =
      M₁.c3 ∅ L + M₁.c2 ∅ L * (R.card : ℤ) + M₁.c1 ∅ L * (Nat.choose R.card 2 : ℤ) := by
  rw [FinMatroid.c3]
  have hs := sum_slice_box_le M₁ h4 hn hflatL hR hsum hge3 (fun _ => (1 : ℤ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_product,
    card_powerset_one, card_powerset_two,
    show (3 : ℕ) - 1 = 2 from rfl, show (3 : ℕ) - 2 = 1 from rfl,
    if_pos (by decide : 1 ≤ 3), if_pos (by decide : 2 ≤ 3)] at hs
  rw [hs]
  push_cast
  rfl

private lemma T_c13_box_le (M₁ : FinMatroid α) (hS : M₁.IsSimple) (h4 : M₁.rank = 4)
    {n : ℕ} (hn : 3 ≤ n) {L : Finset α} {R : Finset (Fin n)}
    (hflatL : M₁.IsFlat L) (hR : R.card ≤ 2) (hsum : M₁.rk L + R.card ≤ 5)
    (hge3 : 3 ≤ M₁.rk L + R.card) :
    (truncSum M₁ (uniformMatroid 3 n)).c13 ∅ (box L R) =
      M₁.c13 ∅ L + (M₁.c12 ∅ L + M₁.c2 ∅ L) * (R.card : ℤ) +
        3 * M₁.c1 ∅ L * (Nat.choose R.card 2 : ℤ) := by
  set T := truncSum M₁ (uniformMatroid 3 n)
  rw [FinMatroid.c13]
  have hs := sum_slice_box_le M₁ h4 hn hflatL hR hsum hge3 (fun H' => T.c1 ∅ H')
  simp only [show (3 : ℕ) - 1 = 2 from rfl, show (3 : ℕ) - 2 = 1 from rfl,
    if_pos (by decide : 1 ≤ 3), if_pos (by decide : 2 ≤ 3)] at hs
  have s0 : ∑ L' ∈ M₁.slice ∅ L 3, T.c1 ∅ (box L' (∅ : Finset (Fin n))) = M₁.c13 ∅ L := by
    rw [FinMatroid.c13]
    refine Finset.sum_congr rfl fun L' hL' => ?_
    obtain ⟨_, hfl, hrk⟩ := (slice_left_mem_iff M₁ 3).mp hL'
    rw [T_c1_box_le M₁ hS h4 hn hfl (by simp) (by rw [Finset.card_empty, hrk]; decide)
      (by rw [Finset.card_empty, hrk]; decide)]
    simp
  have s1 : ∑ p ∈ M₁.slice ∅ L 2 ×ˢ R.powersetCard 1, T.c1 ∅ (box p.1 p.2) =
      (M₁.c12 ∅ L + M₁.c2 ∅ L) * (R.card : ℤ) := by
    have hcongr : ∑ p ∈ M₁.slice ∅ L 2 ×ˢ R.powersetCard 1, T.c1 ∅ (box p.1 p.2) =
        ∑ p ∈ M₁.slice ∅ L 2 ×ˢ R.powersetCard 1, (M₁.c1 ∅ p.1 + 1) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      obtain ⟨h1m, h2m⟩ := Finset.mem_product.mp hp
      obtain ⟨_, hfl, hrk⟩ := (slice_left_mem_iff M₁ 2).mp h1m
      have hpc := (Finset.mem_powersetCard.mp h2m).2
      rw [T_c1_box_le M₁ hS h4 hn hfl (by omega) (by omega) (by omega), hpc]
      rfl
    rw [hcongr, sum_prod_left_const (f := fun L' => M₁.c1 ∅ L' + 1), card_powerset_one,
      Finset.sum_add_distrib]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [← FinMatroid.c12, ← FinMatroid.c2]
    ring
  have s2 : ∑ p ∈ M₁.slice ∅ L 1 ×ˢ R.powersetCard 2, T.c1 ∅ (box p.1 p.2) =
      3 * M₁.c1 ∅ L * (Nat.choose R.card 2 : ℤ) := by
    have hcongr : ∑ p ∈ M₁.slice ∅ L 1 ×ˢ R.powersetCard 2, T.c1 ∅ (box p.1 p.2) =
        ∑ _p ∈ M₁.slice ∅ L 1 ×ˢ R.powersetCard 2, (3 : ℤ) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      obtain ⟨h1m, h2m⟩ := Finset.mem_product.mp hp
      obtain ⟨_, hfl, hrk⟩ := (slice_left_mem_iff M₁ 1).mp h1m
      have hpc := (Finset.mem_powersetCard.mp h2m).2
      rw [T_c1_box_le M₁ hS h4 hn hfl (by omega) (by omega) (by omega),
        c1_of_rk_eq_one M₁ hS hfl hrk, hpc]
      norm_num
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, Finset.card_product, card_powerset_two]
    push_cast
    change _ * (3 : ℤ) = 3 * M₁.c1 ∅ L * (Nat.choose R.card 2 : ℤ)
    rw [FinMatroid.c1]
    ring
  rw [hs, s0, s1, s2]

private lemma T_c1_box_univ (M₁ : FinMatroid α) (hS : M₁.IsSimple) (h4 : M₁.rank = 4)
    {n : ℕ} (hn : 3 ≤ n) {L : Finset α} (hflatL : M₁.IsFlat L) :
    (truncSum M₁ (uniformMatroid 3 n)).c1 ∅ (box L Finset.univ) = M₁.c1 ∅ L + (n : ℤ) := by
  rw [FinMatroid.c1]
  have hs := sum_slice_box_univ M₁ h4 hn hflatL (by decide : 1 ≤ 5) (by omega) (fun _ => (1 : ℤ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_product,
    card_slice_zero_eq_one M₁ hS, card_powerset_one, Finset.card_univ, Fintype.card_fin,
    one_mul, Nat.sub_self, if_pos (le_rfl), if_neg (by decide : ¬ (2 ≤ 1)),
    if_neg (by decide : ¬ (3 ≤ 1)), add_zero] at hs
  rw [hs]
  rfl

private lemma T_c2_box_univ (M₁ : FinMatroid α) (hS : M₁.IsSimple) (h4 : M₁.rank = 4)
    {n : ℕ} (hn : 3 ≤ n) {L : Finset α} (hflatL : M₁.IsFlat L) :
    (truncSum M₁ (uniformMatroid 3 n)).c2 ∅ (box L Finset.univ) =
      M₁.c2 ∅ L + M₁.c1 ∅ L * (n : ℤ) + (Nat.choose n 2 : ℤ) := by
  rw [FinMatroid.c2]
  have hs := sum_slice_box_univ M₁ h4 hn hflatL (by decide : 2 ≤ 5) (by omega) (fun _ => (1 : ℤ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_product,
    card_slice_zero_eq_one M₁ hS, card_powerset_one, card_powerset_two,
    Finset.card_univ, Fintype.card_fin, one_mul, Nat.sub_self, show (2 : ℕ) - 1 = 1 from rfl,
    if_pos (by decide : 1 ≤ 2), if_pos (le_rfl), if_neg (by decide : ¬ (3 ≤ 2)), add_zero] at hs
  rw [hs]
  push_cast
  rfl

private lemma T_c12_box_univ (M₁ : FinMatroid α) (hS : M₁.IsSimple) (h4 : M₁.rank = 4)
    {n : ℕ} (hn : 3 ≤ n) {L : Finset α} (hflatL : M₁.IsFlat L) :
    (truncSum M₁ (uniformMatroid 3 n)).c12 ∅ (box L Finset.univ) =
      M₁.c12 ∅ L + 2 * M₁.c1 ∅ L * (n : ℤ) + 2 * (Nat.choose n 2 : ℤ) := by
  set T := truncSum M₁ (uniformMatroid 3 n)
  rw [FinMatroid.c12]
  have hs := sum_slice_box_univ M₁ h4 hn hflatL (by decide : 2 ≤ 5) (by omega) (fun H' => T.c1 ∅ H')
  simp only [show (2 : ℕ) - 1 = 1 from rfl, Nat.sub_self,
    if_pos (by decide : 1 ≤ 2), if_pos (le_rfl), if_neg (by decide : ¬ (3 ≤ 2)), add_zero] at hs
  have s0 : ∑ L' ∈ M₁.slice ∅ L 2, T.c1 ∅ (box L' (∅ : Finset (Fin n))) = M₁.c12 ∅ L := by
    rw [FinMatroid.c12]
    refine Finset.sum_congr rfl fun L' hL' => ?_
    obtain ⟨_, hfl, hrk⟩ := (slice_left_mem_iff M₁ 2).mp hL'
    rw [T_c1_box_le M₁ hS h4 hn hfl (by simp) (by rw [Finset.card_empty, hrk]; decide)
      (by rw [Finset.card_empty, hrk]; decide)]
    simp
  have s1 : ∑ p ∈ M₁.slice ∅ L 1 ×ˢ (Finset.univ : Finset (Fin n)).powersetCard 1,
      T.c1 ∅ (box p.1 p.2) = 2 * (n : ℤ) * M₁.c1 ∅ L := by
    have hcongr : ∑ p ∈ M₁.slice ∅ L 1 ×ˢ (Finset.univ : Finset (Fin n)).powersetCard 1,
        T.c1 ∅ (box p.1 p.2) =
        ∑ _p ∈ M₁.slice ∅ L 1 ×ˢ (Finset.univ : Finset (Fin n)).powersetCard 1, (2 : ℤ) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      obtain ⟨h1m, h2m⟩ := Finset.mem_product.mp hp
      obtain ⟨_, hfl, hrk⟩ := (slice_left_mem_iff M₁ 1).mp h1m
      have hpc := (Finset.mem_powersetCard.mp h2m).2
      rw [T_c1_box_le M₁ hS h4 hn hfl (by omega) (by omega) (by omega),
        c1_of_rk_eq_one M₁ hS hfl hrk, hpc]
      norm_num
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, Finset.card_product, card_powerset_one,
      Finset.card_univ, Fintype.card_fin]
    push_cast
    change _ * (2 : ℤ) = 2 * (n : ℤ) * M₁.c1 ∅ L
    rw [FinMatroid.c1]
    ring
  have s2 : ∑ p ∈ M₁.slice ∅ L 0 ×ˢ (Finset.univ : Finset (Fin n)).powersetCard 2,
      T.c1 ∅ (box p.1 p.2) = 2 * (Nat.choose n 2 : ℤ) := by
    have hcongr : ∑ p ∈ M₁.slice ∅ L 0 ×ˢ (Finset.univ : Finset (Fin n)).powersetCard 2,
        T.c1 ∅ (box p.1 p.2) =
        ∑ _p ∈ M₁.slice ∅ L 0 ×ˢ (Finset.univ : Finset (Fin n)).powersetCard 2, (2 : ℤ) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      obtain ⟨h1m, h2m⟩ := Finset.mem_product.mp hp
      obtain ⟨_, hfl, hrk⟩ := (slice_left_mem_iff M₁ 0).mp h1m
      have hpc := (Finset.mem_powersetCard.mp h2m).2
      rw [T_c1_box_le M₁ hS h4 hn hfl (by omega) (by omega) (by omega)]
      have hL0 : p.1 = ∅ := (M₁.eq_of_subset_of_rk_eq (M₁.isFlat_empty_of_isSimple hS)
        (Finset.empty_subset _) (by rw [M₁.rk_empty, hrk])).symm
      rw [hL0, c1_empty_left, hpc]
      norm_num
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, Finset.card_product, card_slice_zero_eq_one M₁ hS,
      card_powerset_two, Finset.card_univ, Fintype.card_fin, one_mul]
    push_cast; ring
  rw [hs, s0, s1, s2]
  ring

private lemma T_c3_box_univ (M₁ : FinMatroid α) (hS : M₁.IsSimple) (h4 : M₁.rank = 4)
    {n : ℕ} (hn : 3 ≤ n) {L : Finset α} (hflatL : M₁.IsFlat L) :
    (truncSum M₁ (uniformMatroid 3 n)).c3 ∅ (box L Finset.univ) =
      M₁.c3 ∅ L + M₁.c2 ∅ L * (n : ℤ) + M₁.c1 ∅ L * (Nat.choose n 2 : ℤ) + 1 := by
  rw [FinMatroid.c3]
  have hs := sum_slice_box_univ M₁ h4 hn hflatL (by decide : 3 ≤ 5) (by omega) (fun _ => (1 : ℤ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_product,
    card_slice_zero_eq_one M₁ hS, card_powerset_one, card_powerset_two,
    Finset.card_univ, Fintype.card_fin, Nat.sub_self, show (3 : ℕ) - 1 = 2 from rfl,
    show (3 : ℕ) - 2 = 1 from rfl,
    if_pos (by decide : 1 ≤ 3), if_pos (by decide : 2 ≤ 3), if_pos (le_rfl)] at hs
  rw [hs]
  push_cast
  rfl

private lemma T_c13_box_univ (M₁ : FinMatroid α) (hS : M₁.IsSimple) (h4 : M₁.rank = 4)
    {n : ℕ} (hn : 3 ≤ n) {L : Finset α} (hflatL : M₁.IsFlat L) :
    (truncSum M₁ (uniformMatroid 3 n)).c13 ∅ (box L Finset.univ) =
      M₁.c13 ∅ L + (M₁.c12 ∅ L + M₁.c2 ∅ L) * (n : ℤ) +
        3 * M₁.c1 ∅ L * (Nat.choose n 2 : ℤ) + (n : ℤ) := by
  set T := truncSum M₁ (uniformMatroid 3 n)
  rw [FinMatroid.c13]
  have hs := sum_slice_box_univ M₁ h4 hn hflatL (by decide : 3 ≤ 5) (by omega) (fun H' => T.c1 ∅ H')
  simp only [show (3 : ℕ) - 1 = 2 from rfl, show (3 : ℕ) - 2 = 1 from rfl, Nat.sub_self,
    if_pos (by decide : 1 ≤ 3), if_pos (by decide : 2 ≤ 3), if_pos (le_rfl)] at hs
  have s0 : ∑ L' ∈ M₁.slice ∅ L 3, T.c1 ∅ (box L' (∅ : Finset (Fin n))) = M₁.c13 ∅ L := by
    rw [FinMatroid.c13]
    refine Finset.sum_congr rfl fun L' hL' => ?_
    obtain ⟨_, hfl, hrk⟩ := (slice_left_mem_iff M₁ 3).mp hL'
    rw [T_c1_box_le M₁ hS h4 hn hfl (by simp) (by rw [Finset.card_empty, hrk]; decide)
      (by rw [Finset.card_empty, hrk]; decide)]
    simp
  have s1 : ∑ p ∈ M₁.slice ∅ L 2 ×ˢ (Finset.univ : Finset (Fin n)).powersetCard 1,
      T.c1 ∅ (box p.1 p.2) = (M₁.c12 ∅ L + M₁.c2 ∅ L) * (n : ℤ) := by
    have hcongr : ∑ p ∈ M₁.slice ∅ L 2 ×ˢ (Finset.univ : Finset (Fin n)).powersetCard 1,
        T.c1 ∅ (box p.1 p.2) =
        ∑ p ∈ M₁.slice ∅ L 2 ×ˢ (Finset.univ : Finset (Fin n)).powersetCard 1, (M₁.c1 ∅ p.1 + 1) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      obtain ⟨h1m, h2m⟩ := Finset.mem_product.mp hp
      obtain ⟨_, hfl, hrk⟩ := (slice_left_mem_iff M₁ 2).mp h1m
      have hpc := (Finset.mem_powersetCard.mp h2m).2
      rw [T_c1_box_le M₁ hS h4 hn hfl (by omega) (by omega) (by omega), hpc]
      rfl
    rw [hcongr, sum_prod_left_const (f := fun L' => M₁.c1 ∅ L' + 1), card_powerset_one,
      Finset.card_univ, Fintype.card_fin, Finset.sum_add_distrib]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [← FinMatroid.c12, ← FinMatroid.c2]
    ring
  have s2 : ∑ p ∈ M₁.slice ∅ L 1 ×ˢ (Finset.univ : Finset (Fin n)).powersetCard 2,
      T.c1 ∅ (box p.1 p.2) = 3 * M₁.c1 ∅ L * (Nat.choose n 2 : ℤ) := by
    have hcongr : ∑ p ∈ M₁.slice ∅ L 1 ×ˢ (Finset.univ : Finset (Fin n)).powersetCard 2,
        T.c1 ∅ (box p.1 p.2) =
        ∑ _p ∈ M₁.slice ∅ L 1 ×ˢ (Finset.univ : Finset (Fin n)).powersetCard 2, (3 : ℤ) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      obtain ⟨h1m, h2m⟩ := Finset.mem_product.mp hp
      obtain ⟨_, hfl, hrk⟩ := (slice_left_mem_iff M₁ 1).mp h1m
      have hpc := (Finset.mem_powersetCard.mp h2m).2
      rw [T_c1_box_le M₁ hS h4 hn hfl (by omega) (by omega) (by omega),
        c1_of_rk_eq_one M₁ hS hfl hrk, hpc]
      norm_num
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, Finset.card_product, card_powerset_two,
      Finset.card_univ, Fintype.card_fin]
    push_cast
    change _ * (3 : ℤ) = 3 * M₁.c1 ∅ L * (Nat.choose n 2 : ℤ)
    rw [FinMatroid.c1]
    ring
  have sU : ∑ L' ∈ M₁.slice ∅ L 0, T.c1 ∅ (box L' Finset.univ) = (n : ℤ) := by
    rw [sum_slice_zero M₁ hS]
    rw [T_c1_box_univ M₁ hS h4 hn (M₁.isFlat_empty_of_isSimple hS), c1_empty_left, zero_add]
  rw [hs, s0, s1, s2, sU]

/-! ### 6. All 13 `12`-Scaled Rank-6 Flag Equations for `T(M₁ ⊕ U_{3, n})` -/

private lemma two_mul_choose_two_int (n : ℕ) :
    (2 : ℤ) * (Nat.choose n 2 : ℤ) = c2n (n : ℤ) := by
  have hnat : 2 * Nat.choose n 2 = n * (n - 1) := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
      cases k with
      | zero => simp
      | succ j =>
        simp only [Nat.add_sub_cancel] at ih ⊢
        calc 2 * (j + 1 + Nat.choose (j + 1) 2)
            = 2 * Nat.choose (j + 1) 2 + 2 * (j + 1) := by ring
          _ = (j + 1) * j + 2 * (j + 1) := by rw [ih]
          _ = (j + 1 + 1) * (j + 1) := by ring
  have h := congrArg (fun x : ℕ => (x : ℤ)) hnat
  cases n with
  | zero => simp [c2n]
  | succ k =>
    have hk1 : 1 ≤ k + 1 := by omega
    push_cast [hk1] at h
    simpa [c2n] using h

private lemma sum_slice_univ_345 (M₁ : FinMatroid α) (h4 : M₁.rank = 4)
    {n : ℕ} (hn : 3 ≤ n) {k : ℕ} (hk : k ≤ 5) (g : Finset (α ⊕ Fin n) → ℤ) :
    ∑ H ∈ (truncSum M₁ (uniformMatroid 3 n)).slice ∅ Finset.univ k, g H =
      (∑ L' ∈ M₁.slice ∅ Finset.univ k, g (box L' ∅)) +
      (if 1 ≤ k then ∑ p ∈ (M₁.slice ∅ Finset.univ (k - 1) ×ˢ
        (Finset.univ : Finset (Fin n)).powersetCard 1), g (box p.1 p.2) else 0) +
      (if 2 ≤ k then ∑ p ∈ (M₁.slice ∅ Finset.univ (k - 2) ×ˢ
        (Finset.univ : Finset (Fin n)).powersetCard 2), g (box p.1 p.2) else 0) +
      (if 3 ≤ k then ∑ L' ∈ M₁.slice ∅ Finset.univ (k - 3), g (box L' Finset.univ) else 0) := by
  rw [← box_univ_univ]
  exact sum_slice_box_univ M₁ h4 hn M₁.isFlat_univ hk (by change k ≤ M₁.rank + 3; omega) g

private lemma card_slice_top_univ (M₁ : FinMatroid α) (h4 : M₁.rank = 4) :
    (M₁.slice ∅ Finset.univ 4).card = 1 := by
  have hd : M₁.rank - M₁.rk ∅ = 4 := by rw [h4, M₁.rk_empty]
  rw [M₁.slice_top_of_eq M₁.isFlat_univ (Finset.empty_subset _) hd, Finset.card_singleton]

private lemma sum_slice_top_univ (M₁ : FinMatroid α) (h4 : M₁.rank = 4)
    (h : Finset α → ℤ) :
    ∑ L ∈ M₁.slice ∅ Finset.univ 4, h L = h Finset.univ := by
  have hd : M₁.rank - M₁.rk ∅ = 4 := by rw [h4, M₁.rk_empty]
  rw [M₁.slice_top_of_eq M₁.isFlat_univ (Finset.empty_subset _) hd, Finset.sum_singleton]

/-- Exact `12`-scaled `Z1, Z2, Z3` polynomial coefficients of `T(M₁ ⊕ U_{3, n})`. -/
theorem truncSum_u3_zPoly_coeffs (M₁ : FinMatroid α) (hS : M₁.IsSimple) (h4 : M₁.rank = 4)
    {n : ℕ} (hn : 3 ≤ n) :
    let T := truncSum M₁ (uniformMatroid 3 n)
    12 * T.zPoly.coeff 1 =
      Z1_12_flags (6 * M₁.c1 ∅ Finset.univ) (6 * M₁.c2 ∅ Finset.univ) (6 * M₁.c12 ∅ Finset.univ)
        (6 * M₁.c3 ∅ Finset.univ) (6 * M₁.c13 ∅ Finset.univ) (6 * M₁.c23 ∅ Finset.univ)
        (6 * M₁.c123 ∅ Finset.univ) (n : ℤ) ∧
    12 * T.zPoly.coeff 2 =
      Z2_12_flags (6 * M₁.c1 ∅ Finset.univ) (6 * M₁.c2 ∅ Finset.univ) (6 * M₁.c12 ∅ Finset.univ)
        (6 * M₁.c3 ∅ Finset.univ) (6 * M₁.c13 ∅ Finset.univ) (6 * M₁.c23 ∅ Finset.univ)
        (6 * M₁.c123 ∅ Finset.univ) (n : ℤ) ∧
    12 * T.zPoly.coeff 3 =
      Z3_12_flags (6 * M₁.c1 ∅ Finset.univ) (6 * M₁.c2 ∅ Finset.univ) (6 * M₁.c12 ∅ Finset.univ)
        (6 * M₁.c3 ∅ Finset.univ) (6 * M₁.c13 ∅ Finset.univ) (6 * M₁.c23 ∅ Finset.univ)
        (6 * M₁.c123 ∅ Finset.univ) (n : ℤ) := by
  intro T
  have h4' : M₁.rk Finset.univ = 4 := h4
  have hTs := truncSum_u3_isSimple M₁ hS h4 hn
  have hT6 := truncSum_u3_rank M₁ h4 hn
  have hz := zPoly_rk6_coeffs T hTs hT6
  set f1 : ℤ := 6 * M₁.c1 ∅ Finset.univ
  set f2 : ℤ := 6 * M₁.c2 ∅ Finset.univ
  set f12 : ℤ := 6 * M₁.c12 ∅ Finset.univ
  set f3 : ℤ := 6 * M₁.c3 ∅ Finset.univ
  set f13 : ℤ := 6 * M₁.c13 ∅ Finset.univ
  set f23 : ℤ := 6 * M₁.c23 ∅ Finset.univ
  set f123 : ℤ := 6 * M₁.c123 ∅ Finset.univ
  have hc2n := two_mul_choose_two_int n
  have hM₁_c3_sum1 : ∑ L ∈ M₁.slice ∅ Finset.univ 3, M₁.c1 ∅ L = M₁.c13 ∅ Finset.univ := rfl
  have hM₁_c3_sum2 : ∑ L ∈ M₁.slice ∅ Finset.univ 3, M₁.c2 ∅ L = M₁.c23 ∅ Finset.univ := rfl
  have hM₁_c3_sum12 : ∑ L ∈ M₁.slice ∅ Finset.univ 3, M₁.c12 ∅ L = M₁.c123 ∅ Finset.univ := rfl
  have hM₁_c2_sum1 : ∑ L ∈ M₁.slice ∅ Finset.univ 2, M₁.c1 ∅ L = M₁.c12 ∅ Finset.univ := rfl
  -- Rank-3 flags: `c3, c13, c23, c123`
  have hs4 : 12 * T.c3 ∅ Finset.univ = s4_12 f1 f2 f12 f3 f13 f23 f123 n := by
    rw [FinMatroid.c3]
    have hs := sum_slice_univ_345 M₁ h4 hn (by decide : 3 ≤ 5) (fun _ => (1 : ℤ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_product,
      card_slice_zero_eq_one M₁ hS, card_powerset_one, card_powerset_two,
      Finset.card_univ, Fintype.card_fin, one_mul, Nat.sub_self, show (3 : ℕ) - 1 = 2 from rfl,
      show (3 : ℕ) - 2 = 1 from rfl,
      if_pos (by decide : 1 ≤ 3), if_pos (by decide : 2 ≤ 3), if_pos (le_rfl)] at hs
    rw [hs]
    push_cast
    unfold s4_12
    rw [← hc2n]
    dsimp only [f1, f2, f12, f3, f13, f23, f123]
    change 12 * (M₁.c3 ∅ Finset.univ + M₁.c2 ∅ Finset.univ * (n : ℤ) +
        M₁.c1 ∅ Finset.univ * (Nat.choose n 2 : ℤ) + 1) = _
    ring
  have hs5 : 12 * T.c13 ∅ Finset.univ = s5_12 f1 f2 f12 f3 f13 f23 f123 n := by
    rw [FinMatroid.c13]
    have hs := sum_slice_univ_345 M₁ h4 hn (by decide : 3 ≤ 5) (fun H => T.c1 ∅ H)
    simp only [show (3 : ℕ) - 1 = 2 from rfl, show (3 : ℕ) - 2 = 1 from rfl, Nat.sub_self,
      if_pos (by decide : 1 ≤ 3), if_pos (by decide : 2 ≤ 3), if_pos (le_rfl)] at hs
    have s0 : ∑ L ∈ M₁.slice ∅ Finset.univ 3, T.c1 ∅ (box L ∅) = M₁.c13 ∅ Finset.univ := by
      refine Finset.sum_congr rfl fun L hL => ?_
      obtain ⟨_, hfl, hrk⟩ := (slice_left_mem_iff M₁ 3).mp hL
      rw [T_c1_box_le M₁ hS h4 hn hfl (by simp) (by rw [Finset.card_empty, hrk]; decide)
        (by rw [Finset.card_empty, hrk]; decide)]; simp
    have s1 : ∑ p ∈ M₁.slice ∅ Finset.univ 2 ×ˢ (Finset.univ : Finset (Fin n)).powersetCard 1,
        T.c1 ∅ (box p.1 p.2) = (M₁.c12 ∅ Finset.univ + M₁.c2 ∅ Finset.univ) * (n : ℤ) := by
      have hc : ∑ p ∈ M₁.slice ∅ Finset.univ 2 ×ˢ (Finset.univ : Finset (Fin n)).powersetCard 1,
          T.c1 ∅ (box p.1 p.2) =
          ∑ p ∈ M₁.slice ∅ Finset.univ 2 ×ˢ (Finset.univ : Finset (Fin n)).powersetCard 1,
            (M₁.c1 ∅ p.1 + 1) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        obtain ⟨h1m, h2m⟩ := Finset.mem_product.mp hp
        obtain ⟨_, hfl, hrk⟩ := (slice_left_mem_iff M₁ 2).mp h1m
        rw [T_c1_box_le M₁ hS h4 hn hfl (by rw [(Finset.mem_powersetCard.mp h2m).2]; omega)
          (by rw [(Finset.mem_powersetCard.mp h2m).2, hrk]; decide)
          (by rw [(Finset.mem_powersetCard.mp h2m).2, hrk]; decide),
          (Finset.mem_powersetCard.mp h2m).2]; rfl
      rw [hc, sum_prod_left_const (f := fun L => M₁.c1 ∅ L + 1), card_powerset_one,
        Finset.card_univ, Fintype.card_fin, Finset.sum_add_distrib]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hM₁_c2_sum1]
      rw [← FinMatroid.c2]; ring
    have s2 : ∑ p ∈ M₁.slice ∅ Finset.univ 1 ×ˢ (Finset.univ : Finset (Fin n)).powersetCard 2,
        T.c1 ∅ (box p.1 p.2) = 3 * M₁.c1 ∅ Finset.univ * (Nat.choose n 2 : ℤ) := by
      have hc : ∑ p ∈ M₁.slice ∅ Finset.univ 1 ×ˢ (Finset.univ : Finset (Fin n)).powersetCard 2,
          T.c1 ∅ (box p.1 p.2) =
          ∑ _p ∈ M₁.slice ∅ Finset.univ 1 ×ˢ (Finset.univ : Finset (Fin n)).powersetCard 2, (3 : ℤ) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        obtain ⟨h1m, h2m⟩ := Finset.mem_product.mp hp
        obtain ⟨_, hfl, hrk⟩ := (slice_left_mem_iff M₁ 1).mp h1m
        rw [T_c1_box_le M₁ hS h4 hn hfl (by rw [(Finset.mem_powersetCard.mp h2m).2])
          (by rw [(Finset.mem_powersetCard.mp h2m).2, hrk]; decide)
          (by rw [(Finset.mem_powersetCard.mp h2m).2, hrk]; decide),
          c1_of_rk_eq_one M₁ hS hfl hrk, (Finset.mem_powersetCard.mp h2m).2]; norm_num
      rw [hc, Finset.sum_const, nsmul_eq_mul, Finset.card_product, card_powerset_two,
        Finset.card_univ, Fintype.card_fin]
      push_cast; change _ * (3 : ℤ) = _; rw [FinMatroid.c1]; ring
    have sU : ∑ L ∈ M₁.slice ∅ Finset.univ 0, T.c1 ∅ (box L Finset.univ) = (n : ℤ) := by
      rw [sum_slice_zero M₁ hS, T_c1_box_univ M₁ hS h4 hn (M₁.isFlat_empty_of_isSimple hS),
        c1_empty_left, zero_add]
    rw [hs, s0, s1, s2, sU]
    unfold s5_12
    rw [← hc2n]
    dsimp only [f1, f2, f12, f3, f13, f23, f123]
    ring
  have hs6 : 12 * T.c23 ∅ Finset.univ = s6_12 f1 f2 f12 f3 f13 f23 f123 n := by
    rw [FinMatroid.c23]
    have hs := sum_slice_univ_345 M₁ h4 hn (by decide : 3 ≤ 5) (fun H => T.c2 ∅ H)
    simp only [show (3 : ℕ) - 1 = 2 from rfl, show (3 : ℕ) - 2 = 1 from rfl, Nat.sub_self,
      if_pos (by decide : 1 ≤ 3), if_pos (by decide : 2 ≤ 3), if_pos (le_rfl)] at hs
    have s0 : ∑ L ∈ M₁.slice ∅ Finset.univ 3, T.c2 ∅ (box L ∅) = M₁.c23 ∅ Finset.univ := by
      refine Finset.sum_congr rfl fun L hL => ?_
      obtain ⟨_, hfl, hrk⟩ := (slice_left_mem_iff M₁ 3).mp hL
      rw [T_c2_box_le M₁ hS h4 hn hfl (by simp) (by rw [Finset.card_empty, hrk]; decide)
        (by rw [Finset.card_empty, hrk]; decide)]
      simp [Finset.card_empty, choose_zero_two]
    have s1 : ∑ p ∈ M₁.slice ∅ Finset.univ 2 ×ˢ (Finset.univ : Finset (Fin n)).powersetCard 1,
        T.c2 ∅ (box p.1 p.2) = (M₁.c2 ∅ Finset.univ + M₁.c12 ∅ Finset.univ) * (n : ℤ) := by
      have hc : ∑ p ∈ M₁.slice ∅ Finset.univ 2 ×ˢ (Finset.univ : Finset (Fin n)).powersetCard 1,
          T.c2 ∅ (box p.1 p.2) =
          ∑ p ∈ M₁.slice ∅ Finset.univ 2 ×ˢ (Finset.univ : Finset (Fin n)).powersetCard 1,
            (1 + M₁.c1 ∅ p.1) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        obtain ⟨h1m, h2m⟩ := Finset.mem_product.mp hp
        obtain ⟨_, hfl, hrk⟩ := (slice_left_mem_iff M₁ 2).mp h1m
        rw [T_c2_box_le M₁ hS h4 hn hfl (by rw [(Finset.mem_powersetCard.mp h2m).2]; omega)
          (by rw [(Finset.mem_powersetCard.mp h2m).2, hrk]; decide)
          (by rw [(Finset.mem_powersetCard.mp h2m).2, hrk]; decide),
          c2_of_rk_eq_two M₁ hfl hrk, (Finset.mem_powersetCard.mp h2m).2]
        simp [choose_one_two]
      rw [hc, sum_prod_left_const (f := fun L => 1 + M₁.c1 ∅ L), card_powerset_one,
        Finset.card_univ, Fintype.card_fin, Finset.sum_add_distrib]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hM₁_c2_sum1]
      rw [← FinMatroid.c2]; ring
    have s2 : ∑ p ∈ M₁.slice ∅ Finset.univ 1 ×ˢ (Finset.univ : Finset (Fin n)).powersetCard 2,
        T.c2 ∅ (box p.1 p.2) = 3 * M₁.c1 ∅ Finset.univ * (Nat.choose n 2 : ℤ) := by
      have hc : ∑ p ∈ M₁.slice ∅ Finset.univ 1 ×ˢ (Finset.univ : Finset (Fin n)).powersetCard 2,
          T.c2 ∅ (box p.1 p.2) =
          ∑ _p ∈ M₁.slice ∅ Finset.univ 1 ×ˢ (Finset.univ : Finset (Fin n)).powersetCard 2, (3 : ℤ) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        obtain ⟨h1m, h2m⟩ := Finset.mem_product.mp hp
        obtain ⟨_, hfl, hrk⟩ := (slice_left_mem_iff M₁ 1).mp h1m
        rw [T_c2_box_le M₁ hS h4 hn hfl (by rw [(Finset.mem_powersetCard.mp h2m).2])
          (by rw [(Finset.mem_powersetCard.mp h2m).2, hrk]; decide)
          (by rw [(Finset.mem_powersetCard.mp h2m).2, hrk]; decide),
          c1_of_rk_eq_one M₁ hS hfl hrk, (Finset.mem_powersetCard.mp h2m).2]
        have hc20 : M₁.c2 ∅ p.1 = 0 := by
          rw [FinMatroid.c2, slice_rk_gt_eq_empty M₁ (by rw [hrk]; decide), Finset.card_empty]; rfl
        rw [hc20, choose_two_two]; norm_num
      rw [hc, Finset.sum_const, nsmul_eq_mul, Finset.card_product, card_powerset_two,
        Finset.card_univ, Fintype.card_fin]
      push_cast; change _ * (3 : ℤ) = _; rw [FinMatroid.c1]; ring
    have sU : ∑ L ∈ M₁.slice ∅ Finset.univ 0, T.c2 ∅ (box L Finset.univ) = (Nat.choose n 2 : ℤ) := by
      rw [sum_slice_zero M₁ hS, T_c2_box_univ M₁ hS h4 hn (M₁.isFlat_empty_of_isSimple hS),
        c1_empty_left]
      have hc20 : M₁.c2 ∅ ∅ = 0 := by
        rw [FinMatroid.c2, slice_rk_gt_eq_empty M₁ (by rw [M₁.rk_empty]; decide), Finset.card_empty]; rfl
      rw [hc20]; ring
    rw [hs, s0, s1, s2, sU]
    unfold s6_12
    rw [← hc2n]
    dsimp only [f1, f2, f12, f3, f13, f23, f123]
    ring
  have hs7 : 12 * T.c123 ∅ Finset.univ = s7_12 f1 f2 f12 f3 f13 f23 f123 n := by
    rw [FinMatroid.c123]
    have hs := sum_slice_univ_345 M₁ h4 hn (by decide : 3 ≤ 5) (fun H => T.c12 ∅ H)
    simp only [show (3 : ℕ) - 1 = 2 from rfl, show (3 : ℕ) - 2 = 1 from rfl, Nat.sub_self,
      if_pos (by decide : 1 ≤ 3), if_pos (by decide : 2 ≤ 3), if_pos (le_rfl)] at hs
    have s0 : ∑ L ∈ M₁.slice ∅ Finset.univ 3, T.c12 ∅ (box L ∅) = M₁.c123 ∅ Finset.univ := by
      refine Finset.sum_congr rfl fun L hL => ?_
      obtain ⟨_, hfl, hrk⟩ := (slice_left_mem_iff M₁ 3).mp hL
      rw [T_c12_box_le M₁ hS h4 hn hfl (by simp) (by rw [Finset.card_empty, hrk]; decide)
        (by rw [Finset.card_empty, hrk]; decide)]
      simp [Finset.card_empty, choose_zero_two]
    have s1 : ∑ p ∈ M₁.slice ∅ Finset.univ 2 ×ˢ (Finset.univ : Finset (Fin n)).powersetCard 1,
        T.c12 ∅ (box p.1 p.2) = 3 * M₁.c12 ∅ Finset.univ * (n : ℤ) := by
      have hc : ∑ p ∈ M₁.slice ∅ Finset.univ 2 ×ˢ (Finset.univ : Finset (Fin n)).powersetCard 1,
          T.c12 ∅ (box p.1 p.2) =
          ∑ p ∈ M₁.slice ∅ Finset.univ 2 ×ˢ (Finset.univ : Finset (Fin n)).powersetCard 1,
            (3 * M₁.c1 ∅ p.1) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        obtain ⟨h1m, h2m⟩ := Finset.mem_product.mp hp
        obtain ⟨_, hfl, hrk⟩ := (slice_left_mem_iff M₁ 2).mp h1m
        rw [T_c12_box_le M₁ hS h4 hn hfl (by rw [(Finset.mem_powersetCard.mp h2m).2]; omega)
          (by rw [(Finset.mem_powersetCard.mp h2m).2, hrk]; decide)
          (by rw [(Finset.mem_powersetCard.mp h2m).2, hrk]; decide),
          c12_of_rk_eq_two M₁ hfl hrk, (Finset.mem_powersetCard.mp h2m).2]
        simp [choose_one_two]; ring
      rw [hc, sum_prod_left_const (f := fun L => 3 * M₁.c1 ∅ L), card_powerset_one,
        Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum, hM₁_c2_sum1]
      ring
    have s2 : ∑ p ∈ M₁.slice ∅ Finset.univ 1 ×ˢ (Finset.univ : Finset (Fin n)).powersetCard 2,
        T.c12 ∅ (box p.1 p.2) = 6 * M₁.c1 ∅ Finset.univ * (Nat.choose n 2 : ℤ) := by
      have hc : ∑ p ∈ M₁.slice ∅ Finset.univ 1 ×ˢ (Finset.univ : Finset (Fin n)).powersetCard 2,
          T.c12 ∅ (box p.1 p.2) =
          ∑ _p ∈ M₁.slice ∅ Finset.univ 1 ×ˢ (Finset.univ : Finset (Fin n)).powersetCard 2, (6 : ℤ) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        obtain ⟨h1m, h2m⟩ := Finset.mem_product.mp hp
        obtain ⟨_, hfl, hrk⟩ := (slice_left_mem_iff M₁ 1).mp h1m
        rw [T_c12_box_le M₁ hS h4 hn hfl (by rw [(Finset.mem_powersetCard.mp h2m).2])
          (by rw [(Finset.mem_powersetCard.mp h2m).2, hrk]; decide)
          (by rw [(Finset.mem_powersetCard.mp h2m).2, hrk]; decide),
          c1_of_rk_eq_one M₁ hS hfl hrk, (Finset.mem_powersetCard.mp h2m).2]
        have hc12_0 : M₁.c12 ∅ p.1 = 0 := by
          rw [FinMatroid.c12, slice_rk_gt_eq_empty M₁ (by rw [hrk]; decide), Finset.sum_empty]
        rw [hc12_0, choose_two_two]; norm_num
      rw [hc, Finset.sum_const, nsmul_eq_mul, Finset.card_product, card_powerset_two,
        Finset.card_univ, Fintype.card_fin]
      push_cast; change _ * (6 : ℤ) = _; rw [FinMatroid.c1]; ring
    have sU : ∑ L ∈ M₁.slice ∅ Finset.univ 0, T.c12 ∅ (box L Finset.univ) =
        2 * (Nat.choose n 2 : ℤ) := by
      rw [sum_slice_zero M₁ hS, T_c12_box_univ M₁ hS h4 hn (M₁.isFlat_empty_of_isSimple hS),
        c1_empty_left]
      have hc12_0 : M₁.c12 ∅ ∅ = 0 := by
        rw [FinMatroid.c12, slice_rk_gt_eq_empty M₁ (by rw [M₁.rk_empty]; decide), Finset.sum_empty]
      rw [hc12_0]; ring
    rw [hs, s0, s1, s2, sU]
    unfold s7_12
    rw [← hc2n]
    dsimp only [f1, f2, f12, f3, f13, f23, f123]
    ring
  -- Rank-4 flags: `c4, c14, c34, c134`
  have hs8 : 12 * T.c4 ∅ Finset.univ = s8_12 f1 f2 f12 f3 f13 f23 f123 n := by
    rw [FinMatroid.c4]
    have hs := sum_slice_univ_345 M₁ h4 hn (by decide : 4 ≤ 5) (fun _ => (1 : ℤ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_product,
      card_slice_top_univ M₁ h4, card_powerset_one, card_powerset_two,
      Finset.card_univ, Fintype.card_fin, one_mul,
      show (4 : ℕ) - 1 = 3 from rfl, show (4 : ℕ) - 2 = 2 from rfl, show (4 : ℕ) - 3 = 1 from rfl,
      if_pos (by decide : 1 ≤ 4), if_pos (by decide : 2 ≤ 4), if_pos (by decide : 3 ≤ 4)] at hs
    rw [hs]
    push_cast
    unfold s8_12
    rw [← hc2n]
    dsimp only [f1, f2, f12, f3, f13, f23, f123]
    change 12 * (1 + M₁.c3 ∅ Finset.univ * (n : ℤ) +
        M₁.c2 ∅ Finset.univ * (Nat.choose n 2 : ℤ) + M₁.c1 ∅ Finset.univ) = _
    ring
  have hs9 : 12 * T.c14 ∅ Finset.univ = s9_12 f1 f2 f12 f3 f13 f23 f123 n := by
    rw [FinMatroid.c14]
    have hs := sum_slice_univ_345 M₁ h4 hn (by decide : 4 ≤ 5) (fun H => T.c1 ∅ H)
    simp only [show (4 : ℕ) - 1 = 3 from rfl, show (4 : ℕ) - 2 = 2 from rfl,
      show (4 : ℕ) - 3 = 1 from rfl,
      if_pos (by decide : 1 ≤ 4), if_pos (by decide : 2 ≤ 4), if_pos (by decide : 3 ≤ 4)] at hs
    have s0 : ∑ L ∈ M₁.slice ∅ Finset.univ 4, T.c1 ∅ (box L ∅) = M₁.c1 ∅ Finset.univ := by
      rw [sum_slice_top_univ M₁ h4,
        T_c1_box_le M₁ hS h4 hn M₁.isFlat_univ (by simp)
          (by rw [Finset.card_empty, h4']; decide) (by rw [Finset.card_empty, h4']; decide)]
      simp
    have s1 : ∑ p ∈ M₁.slice ∅ Finset.univ 3 ×ˢ (Finset.univ : Finset (Fin n)).powersetCard 1,
        T.c1 ∅ (box p.1 p.2) = (M₁.c13 ∅ Finset.univ + M₁.c3 ∅ Finset.univ) * (n : ℤ) := by
      have hc : ∑ p ∈ M₁.slice ∅ Finset.univ 3 ×ˢ (Finset.univ : Finset (Fin n)).powersetCard 1,
          T.c1 ∅ (box p.1 p.2) =
          ∑ p ∈ M₁.slice ∅ Finset.univ 3 ×ˢ (Finset.univ : Finset (Fin n)).powersetCard 1,
            (M₁.c1 ∅ p.1 + 1) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        obtain ⟨h1m, h2m⟩ := Finset.mem_product.mp hp
        obtain ⟨_, hfl, hrk⟩ := (slice_left_mem_iff M₁ 3).mp h1m
        rw [T_c1_box_le M₁ hS h4 hn hfl (by rw [(Finset.mem_powersetCard.mp h2m).2]; omega)
          (by rw [(Finset.mem_powersetCard.mp h2m).2, hrk]; decide)
          (by rw [(Finset.mem_powersetCard.mp h2m).2, hrk]; decide),
          (Finset.mem_powersetCard.mp h2m).2]; rfl
      rw [hc, sum_prod_left_const (f := fun L => M₁.c1 ∅ L + 1), card_powerset_one,
        Finset.card_univ, Fintype.card_fin, Finset.sum_add_distrib]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hM₁_c3_sum1]
      rw [← FinMatroid.c3]; ring
    have s2 : ∑ p ∈ M₁.slice ∅ Finset.univ 2 ×ˢ (Finset.univ : Finset (Fin n)).powersetCard 2,
        T.c1 ∅ (box p.1 p.2) =
        (M₁.c12 ∅ Finset.univ + 2 * M₁.c2 ∅ Finset.univ) * (Nat.choose n 2 : ℤ) := by
      have hc : ∑ p ∈ M₁.slice ∅ Finset.univ 2 ×ˢ (Finset.univ : Finset (Fin n)).powersetCard 2,
          T.c1 ∅ (box p.1 p.2) =
          ∑ p ∈ M₁.slice ∅ Finset.univ 2 ×ˢ (Finset.univ : Finset (Fin n)).powersetCard 2,
            (M₁.c1 ∅ p.1 + 2) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        obtain ⟨h1m, h2m⟩ := Finset.mem_product.mp hp
        obtain ⟨_, hfl, hrk⟩ := (slice_left_mem_iff M₁ 2).mp h1m
        rw [T_c1_box_le M₁ hS h4 hn hfl (by rw [(Finset.mem_powersetCard.mp h2m).2])
          (by rw [(Finset.mem_powersetCard.mp h2m).2, hrk]; decide)
          (by rw [(Finset.mem_powersetCard.mp h2m).2, hrk]; decide),
          (Finset.mem_powersetCard.mp h2m).2]; rfl
      rw [hc, sum_prod_left_const (f := fun L => M₁.c1 ∅ L + 2), card_powerset_two,
        Finset.card_univ, Fintype.card_fin, Finset.sum_add_distrib]
      simp only [Finset.sum_const, nsmul_eq_mul, hM₁_c2_sum1]
      rw [← FinMatroid.c2]; ring
    have sU : ∑ L ∈ M₁.slice ∅ Finset.univ 1, T.c1 ∅ (box L Finset.univ) =
        M₁.c1 ∅ Finset.univ * (1 + (n : ℤ)) := by
      have hc : ∑ L ∈ M₁.slice ∅ Finset.univ 1, T.c1 ∅ (box L Finset.univ) =
          ∑ _L ∈ M₁.slice ∅ Finset.univ 1, (1 + (n : ℤ)) := by
        refine Finset.sum_congr rfl fun L hL => ?_
        obtain ⟨_, hfl, hrk⟩ := (slice_left_mem_iff M₁ 1).mp hL
        rw [T_c1_box_univ M₁ hS h4 hn hfl, c1_of_rk_eq_one M₁ hS hfl hrk]
      rw [hc, Finset.sum_const, nsmul_eq_mul]; change _ * _ = _; rw [FinMatroid.c1]
    rw [hs, s0, s1, s2, sU]
    unfold s9_12
    rw [← hc2n]
    dsimp only [f1, f2, f12, f3, f13, f23, f123]
    ring
  have hs12 : 12 * T.c34 ∅ Finset.univ = s12_12 f1 f2 f12 f3 f13 f23 f123 n := by
    rw [FinMatroid.c34]
    have hs := sum_slice_univ_345 M₁ h4 hn (by decide : 4 ≤ 5) (fun H => T.c3 ∅ H)
    simp only [show (4 : ℕ) - 1 = 3 from rfl, show (4 : ℕ) - 2 = 2 from rfl,
      show (4 : ℕ) - 3 = 1 from rfl,
      if_pos (by decide : 1 ≤ 4), if_pos (by decide : 2 ≤ 4), if_pos (by decide : 3 ≤ 4)] at hs
    have s0 : ∑ L ∈ M₁.slice ∅ Finset.univ 4, T.c3 ∅ (box L ∅) = M₁.c3 ∅ Finset.univ := by
      rw [sum_slice_top_univ M₁ h4,
        T_c3_box_le M₁ hS h4 hn M₁.isFlat_univ (by simp)
          (by rw [Finset.card_empty, h4']; decide) (by rw [Finset.card_empty, h4']; decide)]
      simp [Finset.card_empty, choose_zero_two]
    have s1 : ∑ p ∈ M₁.slice ∅ Finset.univ 3 ×ˢ (Finset.univ : Finset (Fin n)).powersetCard 1,
        T.c3 ∅ (box p.1 p.2) = (M₁.c3 ∅ Finset.univ + M₁.c23 ∅ Finset.univ) * (n : ℤ) := by
      have hc : ∑ p ∈ M₁.slice ∅ Finset.univ 3 ×ˢ (Finset.univ : Finset (Fin n)).powersetCard 1,
          T.c3 ∅ (box p.1 p.2) =
          ∑ p ∈ M₁.slice ∅ Finset.univ 3 ×ˢ (Finset.univ : Finset (Fin n)).powersetCard 1,
            (1 + M₁.c2 ∅ p.1) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        obtain ⟨h1m, h2m⟩ := Finset.mem_product.mp hp
        obtain ⟨_, hfl, hrk⟩ := (slice_left_mem_iff M₁ 3).mp h1m
        rw [T_c3_box_le M₁ hS h4 hn hfl (by rw [(Finset.mem_powersetCard.mp h2m).2]; omega)
          (by rw [(Finset.mem_powersetCard.mp h2m).2, hrk]; decide)
          (by rw [(Finset.mem_powersetCard.mp h2m).2, hrk]; decide),
          c3_of_rk_eq_three M₁ hfl hrk, (Finset.mem_powersetCard.mp h2m).2]
        simp [choose_one_two]
      rw [hc, sum_prod_left_const (f := fun L => 1 + M₁.c2 ∅ L), card_powerset_one,
        Finset.card_univ, Fintype.card_fin, Finset.sum_add_distrib]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hM₁_c3_sum2]
      rw [← FinMatroid.c3]; ring
    have s2 : ∑ p ∈ M₁.slice ∅ Finset.univ 2 ×ˢ (Finset.univ : Finset (Fin n)).powersetCard 2,
        T.c3 ∅ (box p.1 p.2) =
        (2 * M₁.c2 ∅ Finset.univ + M₁.c12 ∅ Finset.univ) * (Nat.choose n 2 : ℤ) := by
      have hc : ∑ p ∈ M₁.slice ∅ Finset.univ 2 ×ˢ (Finset.univ : Finset (Fin n)).powersetCard 2,
          T.c3 ∅ (box p.1 p.2) =
          ∑ p ∈ M₁.slice ∅ Finset.univ 2 ×ˢ (Finset.univ : Finset (Fin n)).powersetCard 2,
            (2 + M₁.c1 ∅ p.1) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        obtain ⟨h1m, h2m⟩ := Finset.mem_product.mp hp
        obtain ⟨_, hfl, hrk⟩ := (slice_left_mem_iff M₁ 2).mp h1m
        rw [T_c3_box_le M₁ hS h4 hn hfl (by rw [(Finset.mem_powersetCard.mp h2m).2])
          (by rw [(Finset.mem_powersetCard.mp h2m).2, hrk]; decide)
          (by rw [(Finset.mem_powersetCard.mp h2m).2, hrk]; decide),
          c2_of_rk_eq_two M₁ hfl hrk, (Finset.mem_powersetCard.mp h2m).2]
        have hc30 : M₁.c3 ∅ p.1 = 0 := by
          rw [FinMatroid.c3, slice_rk_gt_eq_empty M₁ (by rw [hrk]; decide), Finset.card_empty]; rfl
        rw [hc30, choose_two_two]; push_cast; ring
      rw [hc, sum_prod_left_const (f := fun L => 2 + M₁.c1 ∅ L), card_powerset_two,
        Finset.card_univ, Fintype.card_fin, Finset.sum_add_distrib]
      simp only [Finset.sum_const, nsmul_eq_mul, hM₁_c2_sum1]
      rw [← FinMatroid.c2]; ring
    have sU : ∑ L ∈ M₁.slice ∅ Finset.univ 1, T.c3 ∅ (box L Finset.univ) =
        M₁.c1 ∅ Finset.univ * ((Nat.choose n 2 : ℤ) + 1) := by
      have hc : ∑ L ∈ M₁.slice ∅ Finset.univ 1, T.c3 ∅ (box L Finset.univ) =
          ∑ _L ∈ M₁.slice ∅ Finset.univ 1, ((Nat.choose n 2 : ℤ) + 1) := by
        refine Finset.sum_congr rfl fun L hL => ?_
        obtain ⟨_, hfl, hrk⟩ := (slice_left_mem_iff M₁ 1).mp hL
        rw [T_c3_box_univ M₁ hS h4 hn hfl, c1_of_rk_eq_one M₁ hS hfl hrk]
        have hc30 : M₁.c3 ∅ L = 0 := by
          rw [FinMatroid.c3, slice_rk_gt_eq_empty M₁ (by rw [hrk]; decide), Finset.card_empty]; rfl
        have hc20 : M₁.c2 ∅ L = 0 := by
          rw [FinMatroid.c2, slice_rk_gt_eq_empty M₁ (by rw [hrk]; decide), Finset.card_empty]; rfl
        rw [hc30, hc20]; ring
      rw [hc, Finset.sum_const, nsmul_eq_mul]; change _ * _ = _; rw [FinMatroid.c1]
    rw [hs, s0, s1, s2, sU]
    unfold s12_12
    rw [← hc2n]
    dsimp only [f1, f2, f12, f3, f13, f23, f123]
    ring
  have hs13 : 12 * T.c134 ∅ Finset.univ = s13_12 f1 f2 f12 f3 f13 f23 f123 n := by
    rw [FinMatroid.c134]
    have hs := sum_slice_univ_345 M₁ h4 hn (by decide : 4 ≤ 5) (fun H => T.c13 ∅ H)
    simp only [show (4 : ℕ) - 1 = 3 from rfl, show (4 : ℕ) - 2 = 2 from rfl,
      show (4 : ℕ) - 3 = 1 from rfl,
      if_pos (by decide : 1 ≤ 4), if_pos (by decide : 2 ≤ 4), if_pos (by decide : 3 ≤ 4)] at hs
    have s0 : ∑ L ∈ M₁.slice ∅ Finset.univ 4, T.c13 ∅ (box L ∅) = M₁.c13 ∅ Finset.univ := by
      rw [sum_slice_top_univ M₁ h4,
        T_c13_box_le M₁ hS h4 hn M₁.isFlat_univ (by simp)
          (by rw [Finset.card_empty, h4']; decide) (by rw [Finset.card_empty, h4']; decide)]
      simp [Finset.card_empty, choose_zero_two]
    have s1 : ∑ p ∈ M₁.slice ∅ Finset.univ 3 ×ˢ (Finset.univ : Finset (Fin n)).powersetCard 1,
        T.c13 ∅ (box p.1 p.2) =
        (M₁.c13 ∅ Finset.univ + M₁.c123 ∅ Finset.univ + M₁.c23 ∅ Finset.univ) * (n : ℤ) := by
      have hc : ∑ p ∈ M₁.slice ∅ Finset.univ 3 ×ˢ (Finset.univ : Finset (Fin n)).powersetCard 1,
          T.c13 ∅ (box p.1 p.2) =
          ∑ p ∈ M₁.slice ∅ Finset.univ 3 ×ˢ (Finset.univ : Finset (Fin n)).powersetCard 1,
            (M₁.c1 ∅ p.1 + M₁.c12 ∅ p.1 + M₁.c2 ∅ p.1) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        obtain ⟨h1m, h2m⟩ := Finset.mem_product.mp hp
        obtain ⟨_, hfl, hrk⟩ := (slice_left_mem_iff M₁ 3).mp h1m
        rw [T_c13_box_le M₁ hS h4 hn hfl (by rw [(Finset.mem_powersetCard.mp h2m).2]; omega)
          (by rw [(Finset.mem_powersetCard.mp h2m).2, hrk]; decide)
          (by rw [(Finset.mem_powersetCard.mp h2m).2, hrk]; decide),
          c13_of_rk_eq_three M₁ hfl hrk, (Finset.mem_powersetCard.mp h2m).2]
        simp [choose_one_two]; ring
      rw [hc, sum_prod_left_const (f := fun L => M₁.c1 ∅ L + M₁.c12 ∅ L + M₁.c2 ∅ L),
        card_powerset_one, Finset.card_univ, Fintype.card_fin,
        Finset.sum_add_distrib, Finset.sum_add_distrib, hM₁_c3_sum1, hM₁_c3_sum12, hM₁_c3_sum2]
      ring
    have s2 : ∑ p ∈ M₁.slice ∅ Finset.univ 2 ×ˢ (Finset.univ : Finset (Fin n)).powersetCard 2,
        T.c13 ∅ (box p.1 p.2) =
        (5 * M₁.c12 ∅ Finset.univ + 2 * M₁.c2 ∅ Finset.univ) * (Nat.choose n 2 : ℤ) := by
      have hc : ∑ p ∈ M₁.slice ∅ Finset.univ 2 ×ˢ (Finset.univ : Finset (Fin n)).powersetCard 2,
          T.c13 ∅ (box p.1 p.2) =
          ∑ p ∈ M₁.slice ∅ Finset.univ 2 ×ˢ (Finset.univ : Finset (Fin n)).powersetCard 2,
            (5 * M₁.c1 ∅ p.1 + 2) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        obtain ⟨h1m, h2m⟩ := Finset.mem_product.mp hp
        obtain ⟨_, hfl, hrk⟩ := (slice_left_mem_iff M₁ 2).mp h1m
        rw [T_c13_box_le M₁ hS h4 hn hfl (by rw [(Finset.mem_powersetCard.mp h2m).2])
          (by rw [(Finset.mem_powersetCard.mp h2m).2, hrk]; decide)
          (by rw [(Finset.mem_powersetCard.mp h2m).2, hrk]; decide),
          c12_of_rk_eq_two M₁ hfl hrk, c2_of_rk_eq_two M₁ hfl hrk, (Finset.mem_powersetCard.mp h2m).2]
        have hc13_0 : M₁.c13 ∅ p.1 = 0 := by
          rw [FinMatroid.c13, slice_rk_gt_eq_empty M₁ (by rw [hrk]; decide), Finset.sum_empty]
        rw [hc13_0, choose_two_two]; push_cast; ring
      rw [hc, sum_prod_left_const (f := fun L => 5 * M₁.c1 ∅ L + 2), card_powerset_two,
        Finset.card_univ, Fintype.card_fin, Finset.sum_add_distrib, ← Finset.mul_sum, hM₁_c2_sum1]
      simp only [Finset.sum_const, nsmul_eq_mul]
      rw [← FinMatroid.c2]; ring
    have sU : ∑ L ∈ M₁.slice ∅ Finset.univ 1, T.c13 ∅ (box L Finset.univ) =
        M₁.c1 ∅ Finset.univ * (3 * (Nat.choose n 2 : ℤ) + (n : ℤ)) := by
      have hc : ∑ L ∈ M₁.slice ∅ Finset.univ 1, T.c13 ∅ (box L Finset.univ) =
          ∑ _L ∈ M₁.slice ∅ Finset.univ 1, (3 * (Nat.choose n 2 : ℤ) + (n : ℤ)) := by
        refine Finset.sum_congr rfl fun L hL => ?_
        obtain ⟨_, hfl, hrk⟩ := (slice_left_mem_iff M₁ 1).mp hL
        rw [T_c13_box_univ M₁ hS h4 hn hfl, c1_of_rk_eq_one M₁ hS hfl hrk]
        have hc13_0 : M₁.c13 ∅ L = 0 := by
          rw [FinMatroid.c13, slice_rk_gt_eq_empty M₁ (by rw [hrk]; decide), Finset.sum_empty]
        have hc12_0 : M₁.c12 ∅ L = 0 := by
          rw [FinMatroid.c12, slice_rk_gt_eq_empty M₁ (by rw [hrk]; decide), Finset.sum_empty]
        have hc20 : M₁.c2 ∅ L = 0 := by
          rw [FinMatroid.c2, slice_rk_gt_eq_empty M₁ (by rw [hrk]; decide), Finset.card_empty]; rfl
        rw [hc13_0, hc12_0, hc20]; ring
      rw [hc, Finset.sum_const, nsmul_eq_mul]; change _ * _ = _; rw [FinMatroid.c1]
    rw [hs, s0, s1, s2, sU]
    unfold s13_12
    rw [← hc2n]
    dsimp only [f1, f2, f12, f3, f13, f23, f123]
    ring
  -- Rank-5 flags: `c5, c25, c125, c35, c135`
  have hs16 : 12 * T.c5 ∅ Finset.univ = s16_12 f1 f2 f12 f3 f13 f23 f123 n := by
    rw [FinMatroid.c5]
    have hs := sum_slice_univ_345 M₁ h4 hn (le_rfl : 5 ≤ 5) (fun _ => (1 : ℤ))
    have hem5 : M₁.slice ∅ Finset.univ 5 = ∅ := slice_rk_gt_eq_empty M₁ (by rw [h4']; decide)
    simp only [hem5, Finset.sum_empty, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_product, card_slice_top_univ M₁ h4, card_powerset_one, card_powerset_two,
      Finset.card_univ, Fintype.card_fin, one_mul,
      show (5 : ℕ) - 1 = 4 from rfl, show (5 : ℕ) - 2 = 3 from rfl, show (5 : ℕ) - 3 = 2 from rfl,
      if_pos (by decide : 1 ≤ 5), if_pos (by decide : 2 ≤ 5), if_pos (by decide : 3 ≤ 5)] at hs
    rw [hs]
    push_cast
    unfold s16_12
    rw [← hc2n]
    dsimp only [f1, f2, f12, f3, f13, f23, f123]
    simp only [Finset.card_empty, Nat.cast_zero, zero_add]
    change 12 * ((n : ℤ) + M₁.c3 ∅ Finset.univ * (Nat.choose n 2 : ℤ) + M₁.c2 ∅ Finset.univ) = _
    ring
  have hs18 : 12 * T.c25 ∅ Finset.univ = s18_12 f1 f2 f12 f3 f13 f23 f123 n := by
    rw [FinMatroid.c25]
    have hs := sum_slice_univ_345 M₁ h4 hn (le_rfl : 5 ≤ 5) (fun H => T.c2 ∅ H)
    have hem5 : M₁.slice ∅ Finset.univ 5 = ∅ := slice_rk_gt_eq_empty M₁ (by rw [h4']; decide)
    simp only [hem5, Finset.sum_empty, zero_add,
      show (5 : ℕ) - 1 = 4 from rfl, show (5 : ℕ) - 2 = 3 from rfl, show (5 : ℕ) - 3 = 2 from rfl,
      if_pos (by decide : 1 ≤ 5), if_pos (by decide : 2 ≤ 5), if_pos (by decide : 3 ≤ 5)] at hs
    have s1 : ∑ p ∈ M₁.slice ∅ Finset.univ 4 ×ˢ (Finset.univ : Finset (Fin n)).powersetCard 1,
        T.c2 ∅ (box p.1 p.2) = (M₁.c2 ∅ Finset.univ + M₁.c1 ∅ Finset.univ) * (n : ℤ) := by
      have hc : ∑ p ∈ M₁.slice ∅ Finset.univ 4 ×ˢ (Finset.univ : Finset (Fin n)).powersetCard 1,
          T.c2 ∅ (box p.1 p.2) =
          ∑ p ∈ M₁.slice ∅ Finset.univ 4 ×ˢ (Finset.univ : Finset (Fin n)).powersetCard 1,
            (M₁.c2 ∅ p.1 + M₁.c1 ∅ p.1) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        obtain ⟨h1m, h2m⟩ := Finset.mem_product.mp hp
        obtain ⟨_, hfl, hrk⟩ := (slice_left_mem_iff M₁ 4).mp h1m
        rw [T_c2_box_le M₁ hS h4 hn hfl (by rw [(Finset.mem_powersetCard.mp h2m).2]; omega)
          (by rw [(Finset.mem_powersetCard.mp h2m).2, hrk])
          (by rw [(Finset.mem_powersetCard.mp h2m).2, hrk]; decide),
          (Finset.mem_powersetCard.mp h2m).2]
        simp [choose_one_two]
      rw [hc, sum_prod_left_const (f := fun L => M₁.c2 ∅ L + M₁.c1 ∅ L), card_powerset_one,
        Finset.card_univ, Fintype.card_fin, sum_slice_top_univ M₁ h4]
      ring
    have s2 : ∑ p ∈ M₁.slice ∅ Finset.univ 3 ×ˢ (Finset.univ : Finset (Fin n)).powersetCard 2,
        T.c2 ∅ (box p.1 p.2) =
        (M₁.c23 ∅ Finset.univ + 2 * M₁.c13 ∅ Finset.univ + M₁.c3 ∅ Finset.univ) * (Nat.choose n 2 : ℤ) := by
      have hc : ∑ p ∈ M₁.slice ∅ Finset.univ 3 ×ˢ (Finset.univ : Finset (Fin n)).powersetCard 2,
          T.c2 ∅ (box p.1 p.2) =
          ∑ p ∈ M₁.slice ∅ Finset.univ 3 ×ˢ (Finset.univ : Finset (Fin n)).powersetCard 2,
            (M₁.c2 ∅ p.1 + 2 * M₁.c1 ∅ p.1 + 1) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        obtain ⟨h1m, h2m⟩ := Finset.mem_product.mp hp
        obtain ⟨_, hfl, hrk⟩ := (slice_left_mem_iff M₁ 3).mp h1m
        rw [T_c2_box_le M₁ hS h4 hn hfl (by rw [(Finset.mem_powersetCard.mp h2m).2])
          (by rw [(Finset.mem_powersetCard.mp h2m).2, hrk])
          (by rw [(Finset.mem_powersetCard.mp h2m).2, hrk]; decide),
          (Finset.mem_powersetCard.mp h2m).2]
        rw [choose_two_two]; push_cast; ring
      rw [hc, sum_prod_left_const (f := fun L => M₁.c2 ∅ L + 2 * M₁.c1 ∅ L + 1), card_powerset_two,
        Finset.card_univ, Fintype.card_fin, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, hM₁_c3_sum2, hM₁_c3_sum1]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [← FinMatroid.c3]; ring
    have sU : ∑ L ∈ M₁.slice ∅ Finset.univ 2, T.c2 ∅ (box L Finset.univ) =
        M₁.c2 ∅ Finset.univ + M₁.c12 ∅ Finset.univ * (n : ℤ) + M₁.c2 ∅ Finset.univ * (Nat.choose n 2 : ℤ) := by
      have hc : ∑ L ∈ M₁.slice ∅ Finset.univ 2, T.c2 ∅ (box L Finset.univ) =
          ∑ L ∈ M₁.slice ∅ Finset.univ 2,
            (1 + M₁.c1 ∅ L * (n : ℤ) + (Nat.choose n 2 : ℤ)) := by
        refine Finset.sum_congr rfl fun L hL => ?_
        obtain ⟨_, hfl, hrk⟩ := (slice_left_mem_iff M₁ 2).mp hL
        rw [T_c2_box_univ M₁ hS h4 hn hfl, c2_of_rk_eq_two M₁ hfl hrk]
      rw [hc, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hM₁_c2_sum1]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [← FinMatroid.c2]
    rw [hs, s1, s2, sU]
    unfold s18_12
    rw [← hc2n]
    dsimp only [f1, f2, f12, f3, f13, f23, f123]
    ring
  have hs19 : 12 * T.c125 ∅ Finset.univ = s19_12 f1 f2 f12 f3 f13 f23 f123 n := by
    rw [FinMatroid.c125]
    have hs := sum_slice_univ_345 M₁ h4 hn (le_rfl : 5 ≤ 5) (fun H => T.c12 ∅ H)
    have hem5 : M₁.slice ∅ Finset.univ 5 = ∅ := slice_rk_gt_eq_empty M₁ (by rw [h4']; decide)
    simp only [hem5, Finset.sum_empty, zero_add,
      show (5 : ℕ) - 1 = 4 from rfl, show (5 : ℕ) - 2 = 3 from rfl, show (5 : ℕ) - 3 = 2 from rfl,
      if_pos (by decide : 1 ≤ 5), if_pos (by decide : 2 ≤ 5), if_pos (by decide : 3 ≤ 5)] at hs
    have s1 : ∑ p ∈ M₁.slice ∅ Finset.univ 4 ×ˢ (Finset.univ : Finset (Fin n)).powersetCard 1,
        T.c12 ∅ (box p.1 p.2) = (M₁.c12 ∅ Finset.univ + 2 * M₁.c1 ∅ Finset.univ) * (n : ℤ) := by
      have hc : ∑ p ∈ M₁.slice ∅ Finset.univ 4 ×ˢ (Finset.univ : Finset (Fin n)).powersetCard 1,
          T.c12 ∅ (box p.1 p.2) =
          ∑ p ∈ M₁.slice ∅ Finset.univ 4 ×ˢ (Finset.univ : Finset (Fin n)).powersetCard 1,
            (M₁.c12 ∅ p.1 + 2 * M₁.c1 ∅ p.1) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        obtain ⟨h1m, h2m⟩ := Finset.mem_product.mp hp
        obtain ⟨_, hfl, hrk⟩ := (slice_left_mem_iff M₁ 4).mp h1m
        rw [T_c12_box_le M₁ hS h4 hn hfl (by rw [(Finset.mem_powersetCard.mp h2m).2]; omega)
          (by rw [(Finset.mem_powersetCard.mp h2m).2, hrk])
          (by rw [(Finset.mem_powersetCard.mp h2m).2, hrk]; decide),
          (Finset.mem_powersetCard.mp h2m).2]
        simp [choose_one_two]
      rw [hc, sum_prod_left_const (f := fun L => M₁.c12 ∅ L + 2 * M₁.c1 ∅ L), card_powerset_one,
        Finset.card_univ, Fintype.card_fin, sum_slice_top_univ M₁ h4]
      ring
    have s2 : ∑ p ∈ M₁.slice ∅ Finset.univ 3 ×ˢ (Finset.univ : Finset (Fin n)).powersetCard 2,
        T.c12 ∅ (box p.1 p.2) =
        (M₁.c123 ∅ Finset.univ + 4 * M₁.c13 ∅ Finset.univ + 2 * M₁.c3 ∅ Finset.univ) *
          (Nat.choose n 2 : ℤ) := by
      have hc : ∑ p ∈ M₁.slice ∅ Finset.univ 3 ×ˢ (Finset.univ : Finset (Fin n)).powersetCard 2,
          T.c12 ∅ (box p.1 p.2) =
          ∑ p ∈ M₁.slice ∅ Finset.univ 3 ×ˢ (Finset.univ : Finset (Fin n)).powersetCard 2,
            (M₁.c12 ∅ p.1 + 4 * M₁.c1 ∅ p.1 + 2) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        obtain ⟨h1m, h2m⟩ := Finset.mem_product.mp hp
        obtain ⟨_, hfl, hrk⟩ := (slice_left_mem_iff M₁ 3).mp h1m
        rw [T_c12_box_le M₁ hS h4 hn hfl (by rw [(Finset.mem_powersetCard.mp h2m).2])
          (by rw [(Finset.mem_powersetCard.mp h2m).2, hrk])
          (by rw [(Finset.mem_powersetCard.mp h2m).2, hrk]; decide),
          (Finset.mem_powersetCard.mp h2m).2]
        rw [choose_two_two]; push_cast; ring
      rw [hc, sum_prod_left_const (f := fun L => M₁.c12 ∅ L + 4 * M₁.c1 ∅ L + 2), card_powerset_two,
        Finset.card_univ, Fintype.card_fin, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, hM₁_c3_sum12, hM₁_c3_sum1]
      simp only [Finset.sum_const, nsmul_eq_mul]
      rw [← FinMatroid.c3]; ring
    have sU : ∑ L ∈ M₁.slice ∅ Finset.univ 2, T.c12 ∅ (box L Finset.univ) =
        M₁.c12 ∅ Finset.univ + 2 * M₁.c12 ∅ Finset.univ * (n : ℤ) +
        2 * M₁.c2 ∅ Finset.univ * (Nat.choose n 2 : ℤ) := by
      have hc : ∑ L ∈ M₁.slice ∅ Finset.univ 2, T.c12 ∅ (box L Finset.univ) =
          ∑ L ∈ M₁.slice ∅ Finset.univ 2,
            (M₁.c1 ∅ L + 2 * M₁.c1 ∅ L * (n : ℤ) + 2 * (Nat.choose n 2 : ℤ)) := by
        refine Finset.sum_congr rfl fun L hL => ?_
        obtain ⟨_, hfl, hrk⟩ := (slice_left_mem_iff M₁ 2).mp hL
        rw [T_c12_box_univ M₁ hS h4 hn hfl, c12_of_rk_eq_two M₁ hfl hrk]
      rw [hc, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
        ← Finset.mul_sum, hM₁_c2_sum1]
      simp only [Finset.sum_const, nsmul_eq_mul]
      rw [← FinMatroid.c2]; ring
    rw [hs, s1, s2, sU]
    unfold s19_12
    rw [← hc2n]
    dsimp only [f1, f2, f12, f3, f13, f23, f123]
    ring
  have hs20 : 12 * T.c35 ∅ Finset.univ = s20_12 f1 f2 f12 f3 f13 f23 f123 n := by
    rw [FinMatroid.c35]
    have hs := sum_slice_univ_345 M₁ h4 hn (le_rfl : 5 ≤ 5) (fun H => T.c3 ∅ H)
    have hem5 : M₁.slice ∅ Finset.univ 5 = ∅ := slice_rk_gt_eq_empty M₁ (by rw [h4']; decide)
    simp only [hem5, Finset.sum_empty, zero_add,
      show (5 : ℕ) - 1 = 4 from rfl, show (5 : ℕ) - 2 = 3 from rfl, show (5 : ℕ) - 3 = 2 from rfl,
      if_pos (by decide : 1 ≤ 5), if_pos (by decide : 2 ≤ 5), if_pos (by decide : 3 ≤ 5)] at hs
    have s1 : ∑ p ∈ M₁.slice ∅ Finset.univ 4 ×ˢ (Finset.univ : Finset (Fin n)).powersetCard 1,
        T.c3 ∅ (box p.1 p.2) = (M₁.c3 ∅ Finset.univ + M₁.c2 ∅ Finset.univ) * (n : ℤ) := by
      have hc : ∑ p ∈ M₁.slice ∅ Finset.univ 4 ×ˢ (Finset.univ : Finset (Fin n)).powersetCard 1,
          T.c3 ∅ (box p.1 p.2) =
          ∑ p ∈ M₁.slice ∅ Finset.univ 4 ×ˢ (Finset.univ : Finset (Fin n)).powersetCard 1,
            (M₁.c3 ∅ p.1 + M₁.c2 ∅ p.1) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        obtain ⟨h1m, h2m⟩ := Finset.mem_product.mp hp
        obtain ⟨_, hfl, hrk⟩ := (slice_left_mem_iff M₁ 4).mp h1m
        rw [T_c3_box_le M₁ hS h4 hn hfl (by rw [(Finset.mem_powersetCard.mp h2m).2]; omega)
          (by rw [(Finset.mem_powersetCard.mp h2m).2, hrk])
          (by rw [(Finset.mem_powersetCard.mp h2m).2, hrk]; decide),
          (Finset.mem_powersetCard.mp h2m).2]
        simp [choose_one_two]
      rw [hc, sum_prod_left_const (f := fun L => M₁.c3 ∅ L + M₁.c2 ∅ L), card_powerset_one,
        Finset.card_univ, Fintype.card_fin, sum_slice_top_univ M₁ h4]
      ring
    have s2 : ∑ p ∈ M₁.slice ∅ Finset.univ 3 ×ˢ (Finset.univ : Finset (Fin n)).powersetCard 2,
        T.c3 ∅ (box p.1 p.2) =
        (M₁.c3 ∅ Finset.univ + 2 * M₁.c23 ∅ Finset.univ + M₁.c13 ∅ Finset.univ) *
          (Nat.choose n 2 : ℤ) := by
      have hc : ∑ p ∈ M₁.slice ∅ Finset.univ 3 ×ˢ (Finset.univ : Finset (Fin n)).powersetCard 2,
          T.c3 ∅ (box p.1 p.2) =
          ∑ p ∈ M₁.slice ∅ Finset.univ 3 ×ˢ (Finset.univ : Finset (Fin n)).powersetCard 2,
            (1 + 2 * M₁.c2 ∅ p.1 + M₁.c1 ∅ p.1) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        obtain ⟨h1m, h2m⟩ := Finset.mem_product.mp hp
        obtain ⟨_, hfl, hrk⟩ := (slice_left_mem_iff M₁ 3).mp h1m
        rw [T_c3_box_le M₁ hS h4 hn hfl (by rw [(Finset.mem_powersetCard.mp h2m).2])
          (by rw [(Finset.mem_powersetCard.mp h2m).2, hrk])
          (by rw [(Finset.mem_powersetCard.mp h2m).2, hrk]; decide),
          c3_of_rk_eq_three M₁ hfl hrk, (Finset.mem_powersetCard.mp h2m).2]
        rw [choose_two_two]; push_cast; ring
      rw [hc, sum_prod_left_const (f := fun L => 1 + 2 * M₁.c2 ∅ L + M₁.c1 ∅ L), card_powerset_two,
        Finset.card_univ, Fintype.card_fin, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, hM₁_c3_sum2, hM₁_c3_sum1]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [← FinMatroid.c3]; ring
    have sU : ∑ L ∈ M₁.slice ∅ Finset.univ 2, T.c3 ∅ (box L Finset.univ) =
        M₁.c2 ∅ Finset.univ * (n : ℤ) + M₁.c12 ∅ Finset.univ * (Nat.choose n 2 : ℤ) +
        M₁.c2 ∅ Finset.univ := by
      have hc : ∑ L ∈ M₁.slice ∅ Finset.univ 2, T.c3 ∅ (box L Finset.univ) =
          ∑ L ∈ M₁.slice ∅ Finset.univ 2,
            ((n : ℤ) + M₁.c1 ∅ L * (Nat.choose n 2 : ℤ) + 1) := by
        refine Finset.sum_congr rfl fun L hL => ?_
        obtain ⟨_, hfl, hrk⟩ := (slice_left_mem_iff M₁ 2).mp hL
        rw [T_c3_box_univ M₁ hS h4 hn hfl, c2_of_rk_eq_two M₁ hfl hrk]
        have hc30 : M₁.c3 ∅ L = 0 := by
          rw [FinMatroid.c3, slice_rk_gt_eq_empty M₁ (by rw [hrk]; decide), Finset.card_empty]; rfl
        rw [hc30]; ring
      rw [hc, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hM₁_c2_sum1]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [← FinMatroid.c2]
    rw [hs, s1, s2, sU]
    unfold s20_12
    rw [← hc2n]
    dsimp only [f1, f2, f12, f3, f13, f23, f123]
    ring
  have hs21 : 12 * T.c135 ∅ Finset.univ = s21_12 f1 f2 f12 f3 f13 f23 f123 n := by
    rw [FinMatroid.c135]
    have hs := sum_slice_univ_345 M₁ h4 hn (le_rfl : 5 ≤ 5) (fun H => T.c13 ∅ H)
    have hem5 : M₁.slice ∅ Finset.univ 5 = ∅ := slice_rk_gt_eq_empty M₁ (by rw [h4']; decide)
    simp only [hem5, Finset.sum_empty, zero_add,
      show (5 : ℕ) - 1 = 4 from rfl, show (5 : ℕ) - 2 = 3 from rfl, show (5 : ℕ) - 3 = 2 from rfl,
      if_pos (by decide : 1 ≤ 5), if_pos (by decide : 2 ≤ 5), if_pos (by decide : 3 ≤ 5)] at hs
    have s1 : ∑ p ∈ M₁.slice ∅ Finset.univ 4 ×ˢ (Finset.univ : Finset (Fin n)).powersetCard 1,
        T.c13 ∅ (box p.1 p.2) =
        (M₁.c13 ∅ Finset.univ + M₁.c12 ∅ Finset.univ + M₁.c2 ∅ Finset.univ) * (n : ℤ) := by
      have hc : ∑ p ∈ M₁.slice ∅ Finset.univ 4 ×ˢ (Finset.univ : Finset (Fin n)).powersetCard 1,
          T.c13 ∅ (box p.1 p.2) =
          ∑ p ∈ M₁.slice ∅ Finset.univ 4 ×ˢ (Finset.univ : Finset (Fin n)).powersetCard 1,
            (M₁.c13 ∅ p.1 + M₁.c12 ∅ p.1 + M₁.c2 ∅ p.1) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        obtain ⟨h1m, h2m⟩ := Finset.mem_product.mp hp
        obtain ⟨_, hfl, hrk⟩ := (slice_left_mem_iff M₁ 4).mp h1m
        rw [T_c13_box_le M₁ hS h4 hn hfl (by rw [(Finset.mem_powersetCard.mp h2m).2]; omega)
          (by rw [(Finset.mem_powersetCard.mp h2m).2, hrk])
          (by rw [(Finset.mem_powersetCard.mp h2m).2, hrk]; decide),
          (Finset.mem_powersetCard.mp h2m).2]
        simp [choose_one_two]; ring
      rw [hc, sum_prod_left_const (f := fun L => M₁.c13 ∅ L + M₁.c12 ∅ L + M₁.c2 ∅ L),
        card_powerset_one, Finset.card_univ, Fintype.card_fin, sum_slice_top_univ M₁ h4]
      ring
    have s2 : ∑ p ∈ M₁.slice ∅ Finset.univ 3 ×ˢ (Finset.univ : Finset (Fin n)).powersetCard 2,
        T.c13 ∅ (box p.1 p.2) =
        (4 * M₁.c13 ∅ Finset.univ + 2 * M₁.c123 ∅ Finset.univ + 2 * M₁.c23 ∅ Finset.univ) *
          (Nat.choose n 2 : ℤ) := by
      have hc : ∑ p ∈ M₁.slice ∅ Finset.univ 3 ×ˢ (Finset.univ : Finset (Fin n)).powersetCard 2,
          T.c13 ∅ (box p.1 p.2) =
          ∑ p ∈ M₁.slice ∅ Finset.univ 3 ×ˢ (Finset.univ : Finset (Fin n)).powersetCard 2,
            (4 * M₁.c1 ∅ p.1 + 2 * M₁.c12 ∅ p.1 + 2 * M₁.c2 ∅ p.1) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        obtain ⟨h1m, h2m⟩ := Finset.mem_product.mp hp
        obtain ⟨_, hfl, hrk⟩ := (slice_left_mem_iff M₁ 3).mp h1m
        rw [T_c13_box_le M₁ hS h4 hn hfl (by rw [(Finset.mem_powersetCard.mp h2m).2])
          (by rw [(Finset.mem_powersetCard.mp h2m).2, hrk])
          (by rw [(Finset.mem_powersetCard.mp h2m).2, hrk]; decide),
          c13_of_rk_eq_three M₁ hfl hrk, (Finset.mem_powersetCard.mp h2m).2]
        rw [choose_two_two]; push_cast; ring
      rw [hc, sum_prod_left_const (f := fun L => 4 * M₁.c1 ∅ L + 2 * M₁.c12 ∅ L + 2 * M₁.c2 ∅ L),
        card_powerset_two, Finset.card_univ, Fintype.card_fin, Finset.sum_add_distrib,
        Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
        hM₁_c3_sum1, hM₁_c3_sum12, hM₁_c3_sum2]
      ring
    have sU : ∑ L ∈ M₁.slice ∅ Finset.univ 2, T.c13 ∅ (box L Finset.univ) =
        (M₁.c12 ∅ Finset.univ + 2 * M₁.c2 ∅ Finset.univ) * (n : ℤ) +
        3 * M₁.c12 ∅ Finset.univ * (Nat.choose n 2 : ℤ) := by
      have hc : ∑ L ∈ M₁.slice ∅ Finset.univ 2, T.c13 ∅ (box L Finset.univ) =
          ∑ L ∈ M₁.slice ∅ Finset.univ 2,
            ((M₁.c1 ∅ L + 2) * (n : ℤ) + 3 * M₁.c1 ∅ L * (Nat.choose n 2 : ℤ)) := by
        refine Finset.sum_congr rfl fun L hL => ?_
        obtain ⟨_, hfl, hrk⟩ := (slice_left_mem_iff M₁ 2).mp hL
        rw [T_c13_box_univ M₁ hS h4 hn hfl, c12_of_rk_eq_two M₁ hfl hrk, c2_of_rk_eq_two M₁ hfl hrk]
        have hc13_0 : M₁.c13 ∅ L = 0 := by
          rw [FinMatroid.c13, slice_rk_gt_eq_empty M₁ (by rw [hrk]; decide), Finset.sum_empty]
        rw [hc13_0]; ring
      rw [hc, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
        Finset.sum_add_distrib, hM₁_c2_sum1]
      simp only [Finset.sum_const, nsmul_eq_mul]
      rw [← Finset.mul_sum, hM₁_c2_sum1, ← FinMatroid.c2]
      ring
    rw [hs, s1, s2, sU]
    unfold s21_12
    rw [← hc2n]
    dsimp only [f1, f2, f12, f3, f13, f23, f123]
    ring
  -- Combine into `Z1_12_flags`, `Z2_12_flags`, `Z3_12_flags`
  refine ⟨?_, ?_, ?_⟩
  · rw [hz.2.1, hs16]
    rfl
  · rw [hz.2.2.1]
    unfold Z2_12_flags
    calc 12 * (T.c4 ∅ Finset.univ - T.c34 ∅ Finset.univ + T.c35 ∅ Finset.univ)
        = 12 * T.c4 ∅ Finset.univ - 12 * T.c34 ∅ Finset.univ + 12 * T.c35 ∅ Finset.univ := by ring
      _ = _ := by rw [hs8, hs12, hs20]
  · rw [hz.2.2.2.1]
    unfold Z3_12_flags
    calc 12 * (T.c3 ∅ Finset.univ - T.c13 ∅ Finset.univ - T.c23 ∅ Finset.univ +
            T.c123 ∅ Finset.univ + T.c14 ∅ Finset.univ - T.c134 ∅ Finset.univ +
            T.c25 ∅ Finset.univ - T.c125 ∅ Finset.univ + T.c135 ∅ Finset.univ)
        = 12 * T.c3 ∅ Finset.univ - 12 * T.c13 ∅ Finset.univ - 12 * T.c23 ∅ Finset.univ +
          12 * T.c123 ∅ Finset.univ + 12 * T.c14 ∅ Finset.univ - 12 * T.c134 ∅ Finset.univ +
          12 * T.c25 ∅ Finset.univ - 12 * T.c125 ∅ Finset.univ + 12 * T.c135 ∅ Finset.univ := by ring
      _ = _ := by rw [hs4, hs5, hs6, hs7, hs9, hs13, hs18, hs19, hs21]

end U3TruncSum

end ZmRank6.TruncSum
