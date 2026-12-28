/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpClassificationSavingProfilesUnrestricted.Counts
public import SharpClassificationSavingProfilesUnrestricted.Stage

/-!
# The common setting of the asymptotic arguments

The written proof passes to subsequences on which the side ratios converge. Here such a passage is
a filter `L` finer than `atTop`, for instance an ultrafilter. `Setting` collects the hypotheses,
and the lemmas of this file are the facts of Section 1 along `L`.
-/

@[expose] public section

namespace SharpClassificationSavingProfilesUnrestricted

open Filter Topology MeasureTheory Asymptotics
open scoped Classical ENNReal BoundedContinuousFunction

variable {d : ℕ}

/-- The scaled boxes and budgets of the main theorem, with side ratios that converge to `α` along
the filter `L ≤ atTop`. -/
structure Setting (L : Filter ℕ) (N : ℕ → Fin d → ℕ) (s : ℕ → Vertex d) (a z : Fin d → ℝ)
    (g : ℕ → ℕ → ℕ) (M : ℕ → ℝ) (F : ℝ → ℝ) (α : Fin d → ℝ≥0∞) : Prop where
  le : L ≤ atTop
  boxes : ScaledBoxes N s a z
  budget : BudgetLimit N g M F
  ratios : RatiosAlong L N M α

namespace Setting

variable {L : Filter ℕ} {N : ℕ → Fin d → ℕ} {s : ℕ → Vertex d} {a z : Fin d → ℝ}
  {g : ℕ → ℕ → ℕ} {M : ℕ → ℝ} {F : ℝ → ℝ} {α : Fin d → ℝ≥0∞}

theorem mono (E : Setting L N s a z g M F α) {L' : Filter ℕ} (h : L' ≤ L) :
    Setting L' N s a z g M F α :=
  ⟨h.trans E.le, E.boxes, E.budget, fun i => (E.ratios i).mono_left h⟩

theorem ge (E : Setting L N s a z g M F α) (K : ℝ) : ∀ᶠ n : ℕ in L, K ≤ n :=
  (tendsto_natCast_atTop_atTop.eventually_ge_atTop K).filter_mono E.le

theorem scale (E : Setting L N s a z g M F α) : ∀ᶠ n in L, 1 ≤ firstScale (N n) (M n) ∧
    boxVolume (N n) (firstScale (N n) (M n)) = firstScale (N n) (M n) * M n :=
  (scale_volume E.boxes E.budget.scale_tendsto E.budget.scale_small).filter_mono E.le

theorem scale_top (E : Setting L N s a z g M F α) :
    Tendsto (fun n => firstScale (N n) (M n)) L atTop :=
  (scale_tendsto E.boxes E.budget.scale_tendsto E.budget.scale_small).mono_left E.le

theorem scale_div (E : Setting L N s a z g M F α) :
    Tendsto (fun n : ℕ => firstScale (N n) (M n) / n) L (𝓝 0) :=
  (scale_isLittleO E.boxes E.budget.scale_tendsto E.budget.scale_small).mono_left E.le

theorem scale_le (E : Setting L N s a z g M F α) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in L, firstScale (N n) (M n) ≤ ε * n := by
  filter_upwards [E.scale_div.eventually_lt_const hε, E.ge 1] with n h h1
  exact ((div_lt_iff₀ (by linarith)).1 h).le

theorem M_top (E : Setting L N s a z g M F α) : Tendsto M L atTop :=
  E.budget.scale_tendsto.mono_left E.le

theorem M_pos (E : Setting L N s a z g M F α) : ∀ᶠ n in L, 0 < M n :=
  E.M_top.eventually_gt_atTop 0

theorem product_small (E : Setting L N s a z g M F α) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in L, firstScale (N n) (M n) * M n ≤ ε * (box (N n)).card := by
  have h := (isLittleO_iff.1 (scale_product_small E.boxes E.budget.scale_tendsto
    E.budget.scale_small) hε).filter_mono E.le
  filter_upwards [h, E.scale, E.M_pos] with n h h1 h2
  rwa [Real.norm_of_nonneg (mul_nonneg (by linarith [h1.1]) h2.le),
    Real.norm_of_nonneg (by positivity)] at h

theorem nM_small (E : Setting L N s a z g M F α) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in L, n * M n ≤ ε * (box (N n)).card := by
  have h := (isLittleO_iff.1 E.budget.scale_small hε).filter_mono E.le
  filter_upwards [h, E.M_pos] with n h h2
  rwa [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at h

theorem ignition (E : Setting L N s a z g M F α) : ∀ᶠ n in L, s n ∈ box (N n) := by
  filter_upwards [E.ge 1] with n h
  exact E.boxes.ignition_mem n (by exact_mod_cast h)

theorem sides (E : Setting L N s a z g M F α) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ n : ℕ in L, ∀ i, (N n i : ℝ) ≤ K * n := by
  obtain ⟨K, h1, h2⟩ := E.boxes.exists_side_le
  exact ⟨K, h1, h2.filter_mono E.le⟩

theorem side_ge (E : Setting L N s a z g M F α) {i : Fin d} {ε : ℝ} (hε : ε < a i) :
    ∀ᶠ n : ℕ in L, ε * n + 1 ≤ N n i := by
  obtain ⟨e, h1, h2⟩ := exists_between hε
  filter_upwards [((E.boxes.side_tendsto i).mono_left E.le).eventually_const_lt h2, E.ge 1,
    E.ge (1 / (e - ε))] with n h3 h4 h5
  rw [lt_div_iff₀ (by linarith)] at h3
  rw [div_le_iff₀ (by linarith)] at h5
  linarith

theorem F_nonneg (E : Setting L N s a z g M F α) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ F r := by
  rw [← E.budget.limit_zero]
  exact E.budget.limit_monotone (Set.mem_Ici.2 le_rfl) hr hr

/-- The bound on the placements through time `L n` from the start of the written proof. -/
theorem supply (E : Setting L N s a z g M F α) {u ε : ℝ} (hu : 0 ≤ u) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in L, (∑ t ∈ Finset.range (⌊u * n⌋₊ + 1), (g n t : ℝ)) ≤ (F u + ε) * M n := by
  filter_upwards [((E.budget.supply_tendsto u hu).mono_left E.le).eventually_lt_const
    (lt_add_of_pos_right _ hε), E.M_pos] with n h h1
  exact ((div_lt_iff₀ h1).1 h).le

theorem defended_le (E : Setting L N s a z g M F α) {σ : ℕ → Strategy d}
    (hσ : LegalSequence N s g σ) {u ε : ℝ} (hu : 0 ≤ u) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in L, ∀ t ≤ ⌊u * n⌋₊, ((defended (σ n) t).card : ℝ) ≤ (F u + ε) * M n := by
  filter_upwards [E.supply hu hε, E.ge 1] with n h h1 t ht
  have h2 := (hσ n (by exact_mod_cast h1)).card_defended t
  have h3 : ∑ t' ∈ Finset.range (t + 1), g n t' ≤ ∑ t' ∈ Finset.range (⌊u * n⌋₊ + 1), g n t' :=
    Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  refine le_trans ?_ h
  exact_mod_cast h2.trans h3

/-- A lower bound for the volume of the full box, used in place of the estimate (2) of the written
proof. -/
theorem volume_lower [L.NeBot] (E : Setting L N s a z g M F α) {i0 : Fin d} (hi : 0 < a i0)
    {K : ℝ} (hK : 1 ≤ K) : ∀ᶠ n in L, ∀ h : ℝ, K * firstScale (N n) (M n) ≤ h →
      h ≤ N n i0 → h * (K * M n) ≤ boxVolume (N n) h := by
  obtain ⟨j, hj, hjt⟩ := ratio_second E.ratios E.le E.boxes E.budget.scale_tendsto
    E.budget.scale_small hi
  filter_upwards [E.scale, ratio_eventually_ge E.ratios E.le E.boxes E.budget.scale_tendsto
    E.budget.scale_small hjt (zero_le_one.trans hK), ratio_eventually_ge E.ratios E.le E.boxes
    E.budget.scale_tendsto E.budget.scale_small (ratio_macroscopic E.ratios E.le E.boxes
    E.budget.scale_tendsto E.budget.scale_small hi) zero_le_one] with n h1 h2 h3 h h4 h5
  set T := firstScale (N n) (M n) with hT
  have hT0 : 0 < T := by linarith [h1.1]
  have hTK : T ≤ K * T := by nlinarith
  have hh0 : 0 < h := by linarith
  have hjm : j ∈ Finset.univ.erase i0 := Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩
  set R := ∏ i ∈ (Finset.univ.erase i0).erase j, min T (N n i : ℝ) with hR
  have hV : T * (T * R) = T * M n := by
    rw [← h1.2, boxVolume, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i0),
      ← Finset.mul_prod_erase _ _ hjm, min_eq_left (by linarith : T ≤ N n i0),
      min_eq_left (by linarith : T ≤ N n j)]
  have hV' := mul_left_cancel₀ hT0.ne' hV
  have hR' : R ≤ ∏ i ∈ (Finset.univ.erase i0).erase j, min h (N n i : ℝ) :=
    Finset.prod_le_prod₀ (fun _ _ => le_min hT0.le (Nat.cast_nonneg _)) fun _ _ =>
      min_le_min_right _ (by linarith)
  have hR0 : 0 ≤ R := Finset.prod_nonneg fun _ _ => le_min hT0.le (Nat.cast_nonneg _)
  rw [boxVolume, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i0),
    ← Finset.mul_prod_erase _ _ hjm, min_eq_left h5]
  refine mul_le_mul_of_nonneg_left ?_ hh0.le
  rw [← hV', ← mul_assoc]
  exact mul_le_mul (le_min h4 h2) hR' hR0 (le_min hh0.le (Nat.cast_nonneg _))

/-- The bound on `p_U (K T)` in the proof of (2). -/
theorem volume_upper (E : Setting L N s a z g M F α) {K : ℝ} (hK : 1 ≤ K) :
    ∀ᶠ n in L, ∀ h : ℝ, 0 ≤ h → h ≤ K * firstScale (N n) (M n) →
      boxVolume (N n) h ≤ K ^ d * (firstScale (N n) (M n) * M n) := by
  filter_upwards [E.scale] with n h1 h h0 h2
  rw [← h1.2, boxVolume, boxVolume]
  calc ∏ i, min h (N n i : ℝ) ≤ ∏ i, K * min (firstScale (N n) (M n)) (N n i : ℝ) := by
        refine Finset.prod_le_prod₀ (fun _ _ => le_min h0 (Nat.cast_nonneg _)) fun i _ => ?_
        rw [mul_min_of_nonneg _ _ (by linarith)]
        exact min_le_min h2 (le_mul_of_one_le_left (Nat.cast_nonneg _) hK)
    _ = _ := by rw [Finset.prod_mul_distrib]; simp

end Setting

/-- The comparison of a patch with the whole box in Section 1. -/
theorem boxVolume_le_cutVol {N lo hi : Fin d → ℕ} {h' : ℝ} {h : ℕ} (h0 : 0 ≤ h') (hh : h' ≤ h)
    (hs : ∀ i, min h' (N i : ℝ) ≤ ((hi i - lo i : ℕ) : ℝ)) :
    boxVolume N h' ≤ cutVol lo hi h := by
  unfold boxVolume cutVol
  push_cast
  exact Finset.prod_le_prod₀ (fun _ _ => le_min h0 (Nat.cast_nonneg _)) fun i _ =>
    le_min ((min_le_left _ _).trans hh) (hs i)

theorem cutVol_le_boxVolume {N lo hi : Fin d → ℕ} (hhi : ∀ i, hi i ≤ N i) (h : ℕ) :
    (cutVol lo hi h : ℝ) ≤ boxVolume N h := by
  unfold boxVolume cutVol
  push_cast
  refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => min_le_min_left _ ?_
  have := hhi i
  exact_mod_cast (by omega : hi i - lo i ≤ N i)

end SharpClassificationSavingProfilesUnrestricted
