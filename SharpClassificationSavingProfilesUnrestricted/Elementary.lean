/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Two elementary computations for the tests

A sum of ones and the area of a triangle. The tests in `Sanity` use them for a budget of one
defended vertex per turn and for the volume function of two unbounded coordinates.
-/

@[expose] public section

namespace SharpClassificationSavingProfilesUnrestricted

open Filter Topology MeasureTheory

/-- The cumulative allowance of one firefighter per turn, in the witness for the cubes. -/
theorem supply_one (u : ℝ) (hu : 0 ≤ u) :
    Tendsto (fun n : ℕ => (∑ _t ∈ Finset.range (⌊u * n⌋₊ + 1), ((1 : ℕ) : ℝ)) / n) atTop
      (𝓝 u) := by
  have h1 : Tendsto (fun n : ℕ => (⌊u * (n : ℝ)⌋₊ : ℝ) / n) atTop (𝓝 u) :=
    (tendsto_nat_floor_mul_div_atTop hu).comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have := h1.add h2
  simp only [add_zero] at this
  refine this.congr fun n => ?_
  simp [add_div]

/-- The area behind the value of `profileVolume` in the tests. -/
theorem volume_triangle {r : ℝ} (hr : 0 ≤ r) :
    volume {p : ℝ × ℝ | (0 ≤ p.1 ∧ 0 ≤ p.2) ∧ p.1 + p.2 ≤ r} = ENNReal.ofReal (r ^ 2 / 2) := by
  have hm : MeasurableSet {p : ℝ × ℝ | (0 ≤ p.1 ∧ 0 ≤ p.2) ∧ p.1 + p.2 ≤ r} := by
    apply IsClosed.measurableSet
    exact ((isClosed_le continuous_const continuous_fst).inter
      (isClosed_le continuous_const continuous_snd)).inter
      (isClosed_le (continuous_fst.add continuous_snd) continuous_const)
  rw [Measure.volume_eq_prod, Measure.prod_apply hm]
  have hslice : ∀ x : ℝ, volume (Prod.mk x ⁻¹' {p : ℝ × ℝ | (0 ≤ p.1 ∧ 0 ≤ p.2) ∧ p.1 + p.2 ≤ r}) =
      (Set.Icc 0 r).indicator (fun x => ENNReal.ofReal (r - x)) x := by
    intro x
    by_cases hx : x ∈ Set.Icc 0 r
    · rw [Set.indicator_of_mem hx]
      have : Prod.mk x ⁻¹' {p : ℝ × ℝ | (0 ≤ p.1 ∧ 0 ≤ p.2) ∧ p.1 + p.2 ≤ r} =
          Set.Icc 0 (r - x) := by
        ext y
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Icc]
        constructor
        · rintro ⟨⟨-, h⟩, h'⟩; exact ⟨h, by linarith⟩
        · rintro ⟨h, h'⟩; exact ⟨⟨hx.1, h⟩, by linarith⟩
      rw [this, Real.volume_Icc, sub_zero]
    · rw [Set.indicator_of_notMem hx]
      have : Prod.mk x ⁻¹' {p : ℝ × ℝ | (0 ≤ p.1 ∧ 0 ≤ p.2) ∧ p.1 + p.2 ≤ r} = ∅ := by
        ext y
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨h, h1⟩, h'⟩
        exact hx ⟨h, by linarith⟩
      rw [this, measure_empty]
  simp_rw [hslice]
  rw [lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr]
    congr 1
    rw [intervalIntegral.integral_sub (by simp) (by simp)]
    simp
    ring
  · exact (continuous_const.sub continuous_id).continuousOn.integrableOn_Icc
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    simpa using hx.2

end SharpClassificationSavingProfilesUnrestricted
