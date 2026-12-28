/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpClassificationSavingProfilesUnrestricted.LocalBound
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Limits of the saved measures

The first half of Section 6 of the written proof. Limits are taken along a filter. The limit
measure lives on the limiting box, windows inherit lower bounds from it, and by the local bound a
window that carries mass has received a corresponding number of early defences. Placement measures
in space and time are not needed.
-/

@[expose] public section

namespace SharpClassificationSavingProfilesUnrestricted

open Filter Topology MeasureTheory Asymptotics
open scoped Classical ENNReal BoundedContinuousFunction NNReal

variable {d : ℕ}

/-- The saved measures converge weakly to the finite measure `ν` along the filter `L`. -/
def LimitAlong (L : Filter ℕ) (N : ℕ → Fin d → ℕ) (s : ℕ → Vertex d) (M : ℕ → ℝ)
    (σ : ℕ → Strategy d) (ν : Measure (Fin d → ℝ)) : Prop :=
  IsFiniteMeasure ν ∧ ∀ h : (Fin d → ℝ) →ᵇ ℝ,
    Tendsto (fun n => ∫ x, h x ∂savedMeasure (N n) (s n) (σ n) n (M n)) L (𝓝 (∫ x, h x ∂ν))

theorem savedMeasure_univ (N : Fin d → ℕ) (s : Vertex d) (σ : Strategy d) (n : ℕ) (M : ℝ) :
    savedMeasure N s σ n M Set.univ =
      ENNReal.ofReal (firstScale N M * M)⁻¹ * (saved N s σ).card := by
  simp [savedMeasure]

instance savedMeasure_finite (N : Fin d → ℕ) (s : Vertex d) (σ : Strategy d) (n : ℕ) (M : ℝ) :
    IsFiniteMeasure (savedMeasure N s σ n M) := by
  refine ⟨?_⟩
  rw [savedMeasure_univ]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.natCast_lt_top _)

theorem integral_savedMeasure {N : Fin d → ℕ} {s : Vertex d} {σ : Strategy d} {n : ℕ} {M : ℝ}
    (hP : 0 ≤ firstScale N M * M) (h : (Fin d → ℝ) →ᵇ ℝ) :
    ∫ x, h x ∂savedMeasure N s σ n M =
      (∑ v ∈ saved N s σ, h fun i => (v i : ℝ) / n) / (firstScale N M * M) := by
  rw [savedMeasure, integral_smul_measure, integral_finsetSum_measure fun v _ => h.integrable _,
    ENNReal.toReal_ofReal (inv_nonneg.2 hP), smul_eq_mul, div_eq_inv_mul]
  congr 1
  exact Finset.sum_congr rfl fun v _ => integral_dirac _ _

/-- For `η > 0`, a continuous function that is `1` within `η / 2` of `x` and `0` at distance at
least `η`. -/
noncomputable def bump (x : Fin d → ℝ) (η : ℝ) : (Fin d → ℝ) →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun y => max 0 (min 1 (2 - 2 * dist y x / η)))
    (continuous_const.max (continuous_const.min (by fun_prop))) 1 fun y => by
      rw [Real.norm_of_nonneg (le_max_left _ _)]
      exact max_le zero_le_one (min_le_left _ _)

theorem bump_apply (x : Fin d → ℝ) (η : ℝ) (y : Fin d → ℝ) :
    bump x η y = max 0 (min 1 (2 - 2 * dist y x / η)) := rfl

theorem bump_nonneg (x : Fin d → ℝ) (η : ℝ) (y : Fin d → ℝ) : 0 ≤ bump x η y := le_max_left _ _

theorem bump_le_one (x : Fin d → ℝ) (η : ℝ) (y : Fin d → ℝ) : bump x η y ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem bump_eq_one {x y : Fin d → ℝ} {η : ℝ} (hη : 0 < η) (h : dist y x ≤ η / 2) :
    bump x η y = 1 := by
  have h1 : 2 * dist y x / η ≤ 1 := by rw [div_le_one hη]; linarith
  rw [bump_apply, min_eq_left (by linarith), max_eq_right zero_le_one]

theorem bump_eq_zero {x y : Fin d → ℝ} {η : ℝ} (hη : 0 < η) (h : η ≤ dist y x) :
    bump x η y = 0 := by
  have h1 : 2 ≤ 2 * dist y x / η := by rw [le_div_iff₀ hη]; linarith
  rw [bump_apply, max_eq_left]
  exact (min_le_right _ _).trans (by linarith)

theorem measureReal_le_integral_bump (ν : Measure (Fin d → ℝ)) [IsFiniteMeasure ν] (x : Fin d → ℝ)
    {η : ℝ} (hη : 0 < η) : ν.real (Metric.closedBall x (η / 2)) ≤ ∫ y, bump x η y ∂ν := by
  rw [← integral_indicator_one Metric.isClosed_closedBall.measurableSet]
  refine integral_mono ?_ ((bump x η).integrable _) fun y => ?_
  · exact (integrable_const (1 : ℝ)).indicator Metric.isClosed_closedBall.measurableSet
  · by_cases hy : y ∈ Metric.closedBall x (η / 2)
    · rw [Set.indicator_of_mem hy, bump_eq_one hη (Metric.mem_closedBall.1 hy)]; rfl
    · rw [Set.indicator_of_notMem hy]; exact bump_nonneg _ _ _

namespace Setting

variable {L : Filter ℕ} {N : ℕ → Fin d → ℕ} {s : ℕ → Vertex d} {a z : Fin d → ℝ}
  {g : ℕ → ℕ → ℕ} {M : ℕ → ℝ} {F : ℝ → ℝ} {α : Fin d → ℝ≥0∞} {σ : ℕ → Strategy d}
  {ν : Measure (Fin d → ℝ)}

theorem nice [L.NeBot] (E : Setting L N s a z g M F α) : NiceDensity α :=
  niceDensity_of_ratios E.ratios E.le E.boxes E.budget.scale_tendsto E.budget.scale_small

/-- The step from the limit measure to the savings in Section 6. -/
theorem ball_le_window (E : Setting L N s a z g M F α) (hν : LimitAlong L N s M σ ν)
    (x : Fin d → ℝ) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) : ∀ᶠ n : ℕ in L,
      (ν.real (Metric.closedBall x (η / 2)) - ε) * (firstScale (N n) (M n) * M n) ≤
        (saved (N n) (s n) (σ n) ∩ window (N n) a x n (η * n)).card := by
  have := hν.1
  have h1 := measureReal_le_integral_bump ν x hη
  filter_upwards [(hν.2 (bump x η)).eventually_const_lt (sub_lt_self _ hε), E.scale, E.M_pos,
    E.ge 1] with n h2 h3 h4 h5
  have hn : (0 : ℝ) < n := by linarith
  have hP : 0 < firstScale (N n) (M n) * M n := mul_pos (by linarith [h3.1]) h4
  rw [integral_savedMeasure hP.le, lt_div_iff₀ hP] at h2
  have h6 : ∑ v ∈ saved (N n) (s n) (σ n), bump x η (fun i => (v i : ℝ) / n) ≤
      (saved (N n) (s n) (σ n) ∩ window (N n) a x n (η * n)).card := by
    rw [← Finset.filter_mem_eq_inter, Finset.card_filter]
    push_cast
    refine Finset.sum_le_sum fun v hv => ?_
    split_ifs with h
    · exact bump_le_one _ _ _
    · refine le_of_eq (bump_eq_zero hη ?_)
      by_contra hcon
      push Not at hcon
      refine h (Finset.mem_filter.2 ⟨(mem_saved.1 hv).1, fun i _ => ?_⟩)
      have h7 := (dist_le_pi_dist (fun i => (v i : ℝ) / n) x i).trans hcon.le
      rw [Real.dist_eq] at h7
      have h8 : (v i : ℝ) - x i * n = ((v i : ℝ) / n - x i) * n := by field_simp
      rw [h8, abs_mul, abs_of_pos hn]
      exact mul_le_mul_of_nonneg_right h7 hn.le
  nlinarith

/-- The remark on the support in Section 6. -/
theorem limit_support [L.NeBot] (E : Setting L N s a z g M F α) (hν : LimitAlong L N s M σ ν) :
    ν (Set.Icc 0 a)ᶜ = 0 := by
  have := hν.1
  have ha : ∀ i, 0 ≤ a i := E.boxes.limit_nonneg
  have key : ∀ ε : ℝ, 0 < ε → ν (Set.Icc 0 fun i => a i + ε)ᶜ = 0 := by
    intro ε hε
    set K : Set (Fin d → ℝ) := Set.Icc 0 fun i => a i + ε with hK
    have hKne : K.Nonempty := ⟨0, le_rfl, fun i => add_nonneg (ha i) hε.le⟩
    let h : (Fin d → ℝ) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun y => min 1 (Metric.infDist y K))
      (continuous_const.min (Metric.continuous_infDist_pt K)) 1 fun y => by
        rw [Real.norm_of_nonneg (le_min zero_le_one Metric.infDist_nonneg)]
        exact min_le_left _ _
    have hev : ∀ᶠ n in L, ∫ x, h x ∂savedMeasure (N n) (s n) (σ n) n (M n) = 0 := by
      have h1 : ∀ᶠ n : ℕ in L, ∀ i, (N n i : ℝ) / n < a i + ε := by
        rw [eventually_all]
        exact fun i => ((E.boxes.side_tendsto i).mono_left E.le).eventually_lt_const (by linarith)
      filter_upwards [h1, E.scale, E.M_pos, E.ge 1] with n h1 h3 h4 h5
      have hn : (0 : ℝ) < n := by linarith
      rw [integral_savedMeasure (mul_nonneg (by linarith [h3.1]) h4.le)]
      rw [Finset.sum_eq_zero, zero_div]
      intro v hv
      have h6 : (fun i => (v i : ℝ) / n) ∈ K := by
        refine ⟨fun i => by positivity, fun i => ?_⟩
        refine le_trans ?_ (h1 i).le
        have := (mem_box.1 (mem_saved.1 hv).1 i).le
        exact div_le_div_of_nonneg_right (Nat.cast_le.2 this) hn.le
      change min 1 (Metric.infDist _ K) = 0
      rw [Metric.infDist_zero_of_mem h6]
      simp
    have h0 : ∫ x, h x ∂ν = 0 :=
      tendsto_nhds_unique ((hν.2 h).congr' hev) tendsto_const_nhds |>.symm ▸ rfl
    have h3 := (integral_eq_zero_iff_of_nonneg (f := fun y => h y) (μ := ν)
      (fun y => le_min zero_le_one Metric.infDist_nonneg) (h.integrable _)).1 h0
    refine measure_mono_null (fun y hy => ?_) (ae_iff.1 h3)
    have h2 : 0 < Metric.infDist y K := (isClosed_Icc.notMem_iff_infDist_pos hKne).1 hy
    exact (lt_min one_pos h2).ne'
  have hsub : (Set.Icc 0 a)ᶜ ⊆ ⋃ m : ℕ, (Set.Icc 0 fun i => a i + 1 / ((m : ℝ) + 1))ᶜ := by
    intro y hy
    by_contra hcon
    simp only [Set.mem_iUnion, not_exists, Set.mem_compl_iff, not_not] at hcon
    refine hy ⟨(hcon 0).1, fun i => ?_⟩
    have h1 : Tendsto (fun m : ℕ => a i + 1 / ((m : ℝ) + 1)) atTop (𝓝 (a i)) := by
      simpa using (tendsto_const_nhds (x := a i)).add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact ge_of_tendsto' h1 fun m => (hcon m).2 i
  exact measure_mono_null hsub (measure_iUnion_null fun m => key _ (by positivity))

/-- Relates the deadline of a window to the time horizon. -/
theorem time_le {x : Fin d → ℝ} (n : ℕ) {η U : ℝ} (hU : l1Dist x z + 3 * d * η + 2 * η ≤ U) :
    ⌊(l1Dist x z + 3 * d * η + 2 * η) * n⌋₊ ≤ ⌊U * n⌋₊ :=
  Nat.floor_le_floor (mul_le_mul_of_nonneg_right hU (Nat.cast_nonneg _))

/-- **Mass has a price.** The local bound (9) read for a limit measure. -/
theorem cost_core [L.NeBot] (E : Setting L N s a z g M F α) (hd : 2 ≤ d)
    (hσ : LegalSequence N s g σ) (hesc : Escaping N s M σ) (hν : LimitAlong L N s M σ ν)
    {x : Fin d → ℝ} (hx : x ∈ Set.Icc 0 a) {η : ℝ} (hη : 0 < η)
    (hηa : ∀ i, 0 < a i → 8 * η ≤ a i) (J : Finset (Fin d))
    (hJ : ∀ j ∈ J, 3 * η ≤ x j ∧ x j + 3 * η < a j) {b : ℝ} (hb : 0 ≤ b)
    (hbν : savedMass α J.card b < ν.real (Metric.closedBall x (η / 2))) : ∀ᶠ n : ℕ in L,
      b * M n < (defended (σ n) ⌊(l1Dist x z + 3 * d * η + 2 * η) * n⌋₊ ∩
        window (N n) a x n (2 * η * n)).card := by
  set m := ν.real (Metric.closedBall x (η / 2)) with hm
  -- a slightly larger cost still falls short
  obtain ⟨δ, hδ, hδm⟩ : ∃ δ > 0, savedMass α J.card (b + δ) + δ < m := by
    have h1 : Tendsto (fun δ => savedMass α J.card (b + δ) + δ) (𝓝[>] 0)
        (𝓝 (savedMass α J.card b + 0)) := by
      refine Tendsto.add ?_ (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
      refine (E.nice.savedMass_continuousOn _ b hb).tendsto.comp ?_
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · refine tendsto_nhdsWithin_of_tendsto_nhds ?_
        simpa using (tendsto_const_nhds (x := b)).add (tendsto_id (α := ℝ) (x := 𝓝 0))
      · filter_upwards [self_mem_nhdsWithin] with δ hδ
        exact add_nonneg hb (le_of_lt hδ)
    rw [add_zero] at h1
    obtain ⟨δ, h2, h3⟩ := ((h1.eventually_lt_const hbν).and self_mem_nhdsWithin).exists
    exact ⟨δ, h3, h2⟩
  set e := (m - (savedMass α J.card (b + δ) + δ)) / 2 with he
  have he0 : 0 < e := by rw [he]; linarith
  filter_upwards [E.local_bound hd hσ hesc hx hη hηa J hJ hb hδ, E.ball_le_window hν x hη he0,
    E.scale, E.M_pos] with n h1 h2 h3 h4
  by_contra hcon
  push Not at hcon
  have h5 := h2.trans (h1 hcon)
  have hP : 0 < firstScale (N n) (M n) * M n := mul_pos (by linarith [h3.1]) h4
  have h6 := le_of_mul_le_mul_right h5 hP
  linarith

end Setting

end SharpClassificationSavingProfilesUnrestricted
