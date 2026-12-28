/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpClassificationSavingProfilesUnrestricted.Counts
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.Indicator
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Limits of corner counts

Suppose that `T → ∞`, all sides are eventually positive, `h / T → r`, the side ratios tend to `α`,
and `0 < r` or some `α i` is positive. Then the number of vertices of the box with coordinate sum at
most `h`, divided by the product of the sides cut off at the scale `T`, tends to
`profileVolume α r`. This is the counting limit in Section 2 of the written proof. A count is the
volume of a union of cells, and dominated convergence applies after every coordinate is scaled by
its side cut off at `T`.
-/

@[expose] public section

namespace SharpClassificationSavingProfilesUnrestricted

open Filter Topology MeasureTheory Asymptotics
open scoped Classical ENNReal BoundedContinuousFunction

variable {d : ℕ}

/-- Used for the measurability of `cellSet` and `limitSet`. -/
theorem measurableSet_forall_coord {ι X : Type*} [Countable ι] [MeasurableSpace X]
    {P : ι → X → Prop} (h : ∀ i, MeasurableSet {x | P i x}) : MeasurableSet {x | ∀ i, P i x} := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter h

/-- The union of cells whose volume is the normalized count. -/
def cellSet (T : ℝ) (ℓ : Fin d → ℕ) (h : ℕ) : Set (Fin d → ℝ) :=
  {y | (∀ i, 0 ≤ y i ∧ ⌊min T (ℓ i) * y i⌋₊ < ℓ i) ∧ ∑ i, ⌊min T (ℓ i) * y i⌋₊ ≤ h}

/-- The limit of the cell sets, before the rescaling to `profileVolume`. -/
def limitSet (α : Fin d → ℝ≥0∞) (r : ℝ) : Set (Fin d → ℝ) :=
  {y | (∀ i, 0 ≤ y i ∧ ENNReal.ofReal (y i) ≤ max 1 (α i)) ∧ ∑ i, (min 1 (α i)).toReal * y i ≤ r}

theorem measurableSet_cellSet (T : ℝ) (ℓ : Fin d → ℕ) (h : ℕ) :
    MeasurableSet (cellSet T ℓ h) := by
  have hf : ∀ i, Measurable fun y : Fin d → ℝ => ⌊min T (ℓ i) * y i⌋₊ := fun i =>
    Nat.measurable_floor.comp ((measurable_pi_apply i).const_mul _)
  refine MeasurableSet.inter ?_ ?_
  · refine measurableSet_forall_coord fun i => ?_
    exact (measurableSet_le measurable_const (measurable_pi_apply i)).inter
      (measurableSet_lt (hf i) measurable_const)
  · exact measurableSet_le (Finset.measurable_fun_sum _ fun i _ => hf i) measurable_const

theorem measurableSet_limitSet (α : Fin d → ℝ≥0∞) (r : ℝ) : MeasurableSet (limitSet α r) := by
  refine MeasurableSet.inter ?_ ?_
  · refine measurableSet_forall_coord fun i => ?_
    exact (measurableSet_le measurable_const (measurable_pi_apply i)).inter
      (measurableSet_le (measurable_pi_apply i).ennreal_ofReal measurable_const)
  · exact measurableSet_le (Finset.measurable_fun_sum _ fun i _ =>
      (measurable_pi_apply i).const_mul _) measurable_const

/-- The step from counts to volumes in the proof of (3). -/
theorem volume_cellSet {T : ℝ} (hT : 0 < T) {ℓ : Fin d → ℕ} (hℓ : ∀ i, 0 < ℓ i) (h : ℕ) :
    (volume (cellSet T ℓ h)).toReal = (ballCount ℓ h : ℝ) / ∏ i, min T (ℓ i : ℝ) := by
  have hm : ∀ i, 0 < min T (ℓ i : ℝ) := fun i => lt_min hT (by exact_mod_cast hℓ i)
  set cell : Vertex d → Set (Fin d → ℝ) := fun v =>
    Set.pi Set.univ fun i => Set.Ico ((v i : ℝ) / min T (ℓ i)) (((v i : ℝ) + 1) / min T (ℓ i))
    with hcell
  have hmem : ∀ v y, y ∈ cell v ↔ ∀ i, 0 ≤ y i ∧ ⌊min T (ℓ i) * y i⌋₊ = v i := by
    intro v y
    simp only [hcell, Set.mem_pi, Set.mem_univ, true_imp_iff, Set.mem_Ico]
    refine forall_congr' fun i => ?_
    rw [div_le_iff₀ (hm i), lt_div_iff₀ (hm i), mul_comm (y i)]
    constructor
    · rintro ⟨h1, h2⟩
      have h0 : 0 ≤ min T (ℓ i : ℝ) * y i := (Nat.cast_nonneg _).trans h1
      exact ⟨nonneg_of_mul_nonneg_right h0 (hm i), (Nat.floor_eq_iff h0).2 ⟨h1, h2⟩⟩
    · rintro ⟨h1, h2⟩
      exact (Nat.floor_eq_iff (mul_nonneg (hm i).le h1)).1 h2
  have hU : cellSet T ℓ h = ⋃ v ∈ (box ℓ).filter fun v => ∑ i, v i ≤ h, cell v := by
    ext y
    simp only [Set.mem_iUnion, Finset.mem_filter, mem_box, hmem, exists_prop]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun i => ⌊min T (ℓ i) * y i⌋₊, ⟨fun i => (h1 i).2, h2⟩, fun i => ⟨(h1 i).1, rfl⟩⟩
    · rintro ⟨v, ⟨h1, h2⟩, h3⟩
      refine ⟨fun i => ⟨(h3 i).1, (h3 i).2 ▸ h1 i⟩, ?_⟩
      rwa [Finset.sum_congr rfl fun i _ => (h3 i).2]
  have hvol : ∀ v, volume (cell v) = ENNReal.ofReal (∏ i, min T (ℓ i : ℝ))⁻¹ := by
    intro v
    rw [hcell, Real.volume_pi_Ico, ← ENNReal.ofReal_prod_of_nonneg, ← Finset.prod_inv_distrib]
    · congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← sub_div, add_sub_cancel_left, one_div]
    · intro i _
      rw [← sub_div, add_sub_cancel_left]
      exact div_nonneg zero_le_one (hm i).le
  rw [hU, measure_biUnion_finset, Finset.sum_congr rfl fun v _ => hvol v, Finset.sum_const,
    nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal, ballCount,
    div_eq_mul_inv]
  · exact inv_nonneg.2 (Finset.prod_nonneg fun i _ => (hm i).le)
  · intro v _ w _ hvw
    refine Set.disjoint_left.2 fun y hv hw => hvw (funext fun i => ?_)
    rw [← ((hmem v y).1 hv i).2, ((hmem w y).1 hw i).2]
  · intro v _
    exact MeasurableSet.univ_pi fun i => measurableSet_Ico

/-- Needed to discard the boundary in the dominated convergence argument. -/
theorem volume_levelSet {c : Fin d → ℝ} {i : Fin d} (hi : c i ≠ 0) (r : ℝ) :
    volume {y : Fin d → ℝ | ∑ j, c j * y j = r} = 0 := by
  set f : (Fin d → ℝ) →ₗ[ℝ] ℝ := ∑ j, c j • LinearMap.proj j with hf
  have hfa : ∀ y, f y = ∑ j, c j * y j := fun y => by simp [hf]
  have hs : {y : Fin d → ℝ | ∑ j, c j * y j = r} =
      ((AffineSubspace.mk' (Pi.single i (r / c i)) (LinearMap.ker f) :
        AffineSubspace ℝ (Fin d → ℝ)) : Set (Fin d → ℝ)) := by
    ext y
    have h1 : f (Pi.single i (r / c i)) = r := by
      rw [hfa, Finset.sum_eq_single i]
      · rw [Pi.single_eq_same]; field_simp
      · intro j _ hj; rw [Pi.single_eq_of_ne hj, mul_zero]
      · simp
    rw [Set.mem_ofPred_eq, SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub,
      LinearMap.mem_ker, map_sub, h1, hfa, sub_eq_zero]
  rw [hs]
  set x0 : Fin d → ℝ := Pi.single i (r / c i) with hx0
  refine Measure.addHaar_affineSubspace _ _ fun h => ?_
  have h2 : LinearMap.ker f = ⊤ := by
    rw [← AffineSubspace.direction_mk' x0 (LinearMap.ker f), h,
      AffineSubspace.direction_top]
  have h3 : f (Pi.single i 1) = 0 := by
    rw [← LinearMap.mem_ker, h2]; trivial
  rw [hfa, Finset.sum_eq_single i] at h3
  · exact hi (by simpa using h3)
  · intro j _ hj; rw [Pi.single_eq_of_ne hj, mul_zero]
  · simp

/-- Convergence of the scaled cutoffs in the proof of (3). -/
theorem tendsto_min_div {β : Type*} {l : Filter β} {T : β → ℝ} {ℓ : β → ℕ} {α : ℝ≥0∞}
    (hT : Tendsto T l atTop)
    (h : Tendsto (fun n => ENNReal.ofReal ((ℓ n : ℝ) / T n)) l (𝓝 α)) :
    Tendsto (fun n => min (T n) (ℓ n : ℝ) / T n) l (𝓝 (min 1 α).toReal) := by
  have h1 : Tendsto (fun n => (min 1 (ENNReal.ofReal ((ℓ n : ℝ) / T n))).toReal) l
      (𝓝 (min 1 α).toReal) :=
    (ENNReal.tendsto_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _))).comp
      (tendsto_const_nhds.min h)
  refine h1.congr' ?_
  filter_upwards [hT.eventually_gt_atTop 0] with n hn
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_min, ENNReal.toReal_ofReal (by positivity),
    ← min_div_div_right hn.le, div_self hn.ne']

section limit
variable {β : Type*} {l : Filter β} {T : β → ℝ} {ℓ : β → Fin d → ℕ} {α : Fin d → ℝ≥0∞}
  {h : β → ℕ} {r : ℝ}

/-- The pointwise convergence in the dominated convergence argument. -/
theorem eventually_mem_cellSet (hT : Tendsto T l atTop) (hℓ : ∀ᶠ n in l, ∀ i, 0 < ℓ n i)
    (hα : ∀ i, Tendsto (fun n => ENNReal.ofReal ((ℓ n i : ℝ) / T n)) l (𝓝 (α i)))
    (hh : Tendsto (fun n => (h n : ℝ) / T n) l (𝓝 r)) {y : Fin d → ℝ}
    (hy : ∀ i, y i ≠ (max 1 (α i)).toReal)
    (hr : ∑ i, (min 1 (α i)).toReal * y i ≠ r) :
    ∀ᶠ n in l, y ∈ cellSet (T n) (ℓ n) (h n) ↔ y ∈ limitSet α r := by
  by_cases h0 : ∀ i, 0 ≤ y i
  swap
  · refine Eventually.of_forall fun n => ?_
    exact iff_of_false (fun H => h0 fun i => (H.1 i).1) fun H => h0 fun i => (H.1 i).1
  have hT0 := hT.eventually_gt_atTop 0
  -- the bounds on single coordinates
  have hside : ∀ i, ∀ᶠ n in l,
      (⌊min (T n) (ℓ n i) * y i⌋₊ < ℓ n i ↔ ENNReal.ofReal (y i) ≤ max 1 (α i)) := by
    intro i
    have hne : ENNReal.ofReal (y i) ≠ max 1 (α i) := fun H => hy i (by
      rw [← H, ENNReal.toReal_ofReal (h0 i)])
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hev : ∀ᶠ n in l, ENNReal.ofReal (y i) < max 1 (ENNReal.ofReal ((ℓ n i : ℝ) / T n)) :=
        (tendsto_const_nhds.max (hα i)).eventually_const_lt hlt
      filter_upwards [hev, hT0, hℓ] with n h1 h2 h3
      refine iff_of_true ?_ hlt.le
      have hm : 0 < min (T n) (ℓ n i : ℝ) := lt_min h2 (by exact_mod_cast h3 i)
      rw [Nat.floor_lt (mul_nonneg hm.le (h0 i))]
      rcases lt_max_iff.1 h1 with h4 | h4
      · have h5 : y i < 1 := by
          rwa [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (h0 i)] at h4
        calc _ < min (T n) (ℓ n i : ℝ) * 1 := by gcongr
          _ ≤ _ := by rw [mul_one]; exact min_le_right _ _
      · have h5 := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (h0 i)).1 h4
        rw [lt_div_iff₀ h2] at h5
        calc _ ≤ T n * y i := mul_le_mul_of_nonneg_right (min_le_left _ _) (h0 i)
          _ < _ := by rwa [mul_comm]
    · have hev : ∀ᶠ n in l, ENNReal.ofReal ((ℓ n i : ℝ) / T n) < ENNReal.ofReal (y i) :=
        (hα i).eventually_lt_const ((le_max_right _ _).trans_lt hgt)
      have h1y : 1 < y i := by
        have := (le_max_left 1 (α i)).trans_lt hgt
        rwa [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one] at this
      filter_upwards [hev, hT0, hℓ] with n h1 h2 h3
      refine iff_of_false ?_ (not_le.2 hgt)
      have hl : (0 : ℝ) < ℓ n i := by exact_mod_cast h3 i
      have hm : 0 < min (T n) (ℓ n i : ℝ) := lt_min h2 hl
      rw [Nat.floor_lt (mul_nonneg hm.le (h0 i)), not_lt, min_mul_of_nonneg _ _ (h0 i)]
      have h5 := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).1 h1
      rw [div_lt_iff₀ h2] at h5
      exact le_min (by linarith) (by nlinarith)
  -- the bound on the sum
  have hterm : ∀ i, Tendsto (fun n => (⌊min (T n) (ℓ n i) * y i⌋₊ : ℝ) / T n) l
      (𝓝 ((min 1 (α i)).toReal * y i)) := by
    intro i
    have h1 := (tendsto_min_div hT (hα i)).mul_const (y i)
    have h2 : Tendsto (fun n => min (T n) (ℓ n i : ℝ) / T n * y i - 1 / T n) l
        (𝓝 ((min 1 (α i)).toReal * y i)) := by
      simpa using h1.sub (hT.const_div_atTop 1)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h2 h1 ?_ ?_
    · filter_upwards [hT0] with n hn
      rw [div_mul_eq_mul_div, ← sub_div]
      gcongr
      linarith [Nat.lt_floor_add_one (min (T n) (ℓ n i : ℝ) * y i)]
    · filter_upwards [hT0] with n hn
      rw [div_mul_eq_mul_div]
      gcongr
      exact Nat.floor_le (mul_nonneg (le_min hn.le (Nat.cast_nonneg _)) (h0 i))
  have hsum : Tendsto (fun n => (∑ i, (⌊min (T n) (ℓ n i) * y i⌋₊ : ℝ)) / T n) l
      (𝓝 (∑ i, (min 1 (α i)).toReal * y i)) := by
    simp_rw [Finset.sum_div]
    exact tendsto_finsetSum _ fun i _ => hterm i
  have hS : ∀ᶠ n in l, (∑ i, ⌊min (T n) (ℓ n i) * y i⌋₊ ≤ h n ↔
      ∑ i, (min 1 (α i)).toReal * y i ≤ r) := by
    rcases lt_or_gt_of_ne hr with hlt | hgt
    · filter_upwards [hsum.eventually_lt hh hlt, hT0] with n h1 h2
      refine iff_of_true ?_ hlt.le
      have := (div_lt_div_iff_of_pos_right h2).1 h1
      exact_mod_cast this.le
    · filter_upwards [hh.eventually_lt hsum hgt, hT0] with n h1 h2
      refine iff_of_false ?_ (not_le.2 hgt)
      have := (div_lt_div_iff_of_pos_right h2).1 h1
      rw [not_le]
      exact_mod_cast this
  filter_upwards [eventually_all.2 hside, hS] with n h1 h2
  exact and_congr (forall_congr' fun i => and_congr_right fun _ => h1 i) h2

/-- The domination in the dominated convergence argument. -/
theorem eventually_cellSet_subset (hT : Tendsto T l atTop) (hℓ : ∀ᶠ n in l, ∀ i, 0 < ℓ n i)
    (hα : ∀ i, Tendsto (fun n => ENNReal.ofReal ((ℓ n i : ℝ) / T n)) l (𝓝 (α i)))
    (hh : Tendsto (fun n => (h n : ℝ) / T n) l (𝓝 r)) :
    ∀ᶠ n in l, cellSet (T n) (ℓ n) (h n) ⊆ Set.Icc 0 fun _ => max 1 (2 * (r + 2)) := by
  have hT1 := hT.eventually_ge_atTop 1
  have key : ∀ i, ∀ᶠ n in l, ∀ y ∈ cellSet (T n) (ℓ n) (h n), y i ≤ max 1 (2 * (r + 2)) := by
    intro i
    rcases lt_or_ge (α i) 1 with hlt | hge
    · filter_upwards [(hα i).eventually_lt_const hlt, hT1, hℓ] with n h1 h2 h3 y hy
      have hl : (0 : ℝ) < ℓ n i := by exact_mod_cast h3 i
      have h4 : (ℓ n i : ℝ) ≤ T n := by
        rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one,
          div_lt_one (by linarith)] at h1
        exact h1.le
      have h5 := (hy.1 i).2
      rw [min_eq_right h4, Nat.floor_lt (mul_nonneg hl.le (hy.1 i).1)] at h5
      refine le_max_of_le_left ?_
      by_contra hcon
      push Not at hcon
      nlinarith
    · have h2 : ENNReal.ofReal (1 / 2) < α i :=
        lt_of_lt_of_le (by
          rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]; norm_num) hge
      filter_upwards [(hα i).eventually_const_lt h2, hT1,
        hh.eventually_lt_const (lt_add_one r)] with n h1 h2 h3 y hy
      have hT0 : 0 < T n := by linarith
      have h4 := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num)).1 h1
      rw [lt_div_iff₀ hT0] at h4
      rw [div_lt_iff₀ hT0] at h3
      have h5 : ⌊min (T n) (ℓ n i) * y i⌋₊ ≤ h n :=
        (Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)).trans hy.2
      have h6 : min (T n) (ℓ n i : ℝ) * y i < h n + 1 :=
        (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast Nat.succ_le_succ h5)
      have h7 : T n / 2 ≤ min (T n) (ℓ n i : ℝ) := le_min (by linarith) (by linarith)
      have h8 : T n / 2 * y i ≤ min (T n) (ℓ n i : ℝ) * y i :=
        mul_le_mul_of_nonneg_right h7 (hy.1 i).1
      refine le_max_of_le_right ?_
      by_contra hcon
      push Not at hcon
      nlinarith
  filter_upwards [eventually_all.2 key] with n hn y hy
  exact ⟨fun i => (hy.1 i).1, fun i => hn i y hy⟩

theorem volume_limitSet_ne_top (α : Fin d → ℝ≥0∞) (r : ℝ) : volume (limitSet α r) ≠ ⊤ := by
  have : limitSet α r ⊆ Set.Icc 0 fun _ => max 1 r := by
    intro y hy
    refine ⟨fun i => (hy.1 i).1, fun i => ?_⟩
    rcases le_or_gt (α i) 1 with h1 | h1
    · refine le_max_of_le_left ?_
      have h2 := (hy.1 i).2
      rw [max_eq_left h1, ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one] at h2
      exact h2
    · refine le_max_of_le_right (le_trans ?_ hy.2)
      have h3 := Finset.single_le_sum (f := fun j => (min 1 (α j)).toReal * y j)
        (fun j _ => mul_nonneg ENNReal.toReal_nonneg (hy.1 j).1) (Finset.mem_univ i)
      simpa [min_eq_left h1.le] using h3
  exact ne_top_of_le_ne_top isCompact_Icc.measure_ne_top (measure_mono this)

/-- Dominated convergence for the cells along a countably generated filter. -/
theorem tendsto_ballCount_aux [l.IsCountablyGenerated]
    (hT : Tendsto T l atTop) (hℓ : ∀ᶠ n in l, ∀ i, 0 < ℓ n i)
    (hα : ∀ i, Tendsto (fun n => ENNReal.ofReal ((ℓ n i : ℝ) / T n)) l (𝓝 (α i)))
    (hh : Tendsto (fun n => (h n : ℝ) / T n) l (𝓝 r)) (hr : 0 < r ∨ ∃ i, 0 < α i) :
    Tendsto (fun n => (ballCount (ℓ n) (h n) : ℝ) / ∏ i, min (T n) (ℓ n i : ℝ)) l
      (𝓝 (volume (limitSet α r)).toReal) := by
  have key : Tendsto (fun n => volume (cellSet (T n) (ℓ n) (h n))) l
      (𝓝 (volume (limitSet α r))) := by
    refine tendsto_measure_of_ae_tendsto_indicator l (measurableSet_limitSet α r)
      (fun n => measurableSet_cellSet _ _ _) (measurableSet_Icc)
      (isCompact_Icc.measure_ne_top) (eventually_cellSet_subset hT hℓ hα hh) ?_
    have h1 : ∀ i, ∀ᵐ y : Fin d → ℝ, y i ≠ (max 1 (α i)).toReal := by
      intro i
      have := volume_levelSet (c := Pi.single i 1) (i := i) (by simp) (max 1 (α i)).toReal
      rw [ae_iff]
      have h3 : ∀ y : Fin d → ℝ, ∑ j, (Pi.single i 1 : Fin d → ℝ) j * y j = y i := fun y => by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj; simp [hj]
        · simp
      simp only [h3] at this
      simpa only [ne_eq, not_not] using this
    have h2 : ∀ᵐ y : Fin d → ℝ, ∑ i, (min 1 (α i)).toReal * y i ≠ r := by
      by_cases hz : ∃ i, 0 < α i
      · obtain ⟨i, hi⟩ := hz
        rw [ae_iff]
        have hc : (min 1 (α i)).toReal ≠ 0 :=
          (ENNReal.toReal_pos (lt_min zero_lt_one hi).ne'
            (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _))).ne'
        simpa only [ne_eq, not_not] using
          volume_levelSet (c := fun i => (min 1 (α i)).toReal) hc r
      · have hr0 := hr.resolve_right hz
        push Not at hz
        refine Eventually.of_forall fun y => ?_
        have : ∀ i, α i = 0 := fun i => le_antisymm (hz i) zero_le
        simp [this, hr0.ne]
    filter_upwards [ae_all_iff.2 h1, h2] with y hy1 hy2
    exact eventually_mem_cellSet hT hℓ hα hh hy1 hy2
  refine ((ENNReal.tendsto_toReal (volume_limitSet_ne_top α r)).comp key).congr' ?_
  filter_upwards [hT.eventually_gt_atTop 0, hℓ] with n h1 h2
  exact volume_cellSet h1 h2 _

end limit

/-- The identification of the limit volume with `profileVolume`. -/
theorem volume_limitSet (α : Fin d → ℝ≥0∞) (r : ℝ) :
    (volume (limitSet α r)).toReal = profileVolume α r := by
  set p : Fin d → Prop := fun i => 0 < α i with hp
  set c : {i // p i} → ℝ := fun i => (min 1 (α i)).toReal with hc
  have hc0 : ∀ i, 0 < c i := fun i =>
    ENNReal.toReal_pos (lt_min zero_lt_one i.2).ne'
      (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _))
  set G : Set ({i // p i} → ℝ) :=
    {y | (∀ i, 0 ≤ y i ∧ ENNReal.ofReal (y i) ≤ α i) ∧ ∑ i, y i ≤ r} with hG
  set F1 : Set ({i // p i} → ℝ) :=
    {u | (∀ i, 0 ≤ u i ∧ ENNReal.ofReal (u i) ≤ max 1 (α i)) ∧ ∑ i, c i * u i ≤ r} with hF1
  have hGm : MeasurableSet G := by
    refine MeasurableSet.inter ?_ ?_
    · refine measurableSet_forall_coord fun i => ?_
      exact (measurableSet_le measurable_const (measurable_pi_apply i)).inter
        (measurableSet_le (measurable_pi_apply i).ennreal_ofReal measurable_const)
    · exact measurableSet_le (Finset.measurable_fun_sum _ fun i _ =>
        measurable_pi_apply i) measurable_const
  -- scaling
  have hdet : Matrix.det (Matrix.diagonal c) = ∏ i, c i := Matrix.det_diagonal
  have hprod : 0 < ∏ i, c i := Finset.prod_pos fun i _ => hc0 i
  have hscale : volume G = ENNReal.ofReal (∏ i, c i) * volume F1 := by
    have h1 := Real.smul_map_diagonal_volume_pi (D := c) (by rw [hdet]; exact hprod.ne')
    have h2 : volume G = (ENNReal.ofReal |Matrix.det (Matrix.diagonal c)| •
        Measure.map (Matrix.toLin' (Matrix.diagonal c)) volume) G := by rw [h1]
    have hmeas : Measurable (Matrix.toLin' (Matrix.diagonal c)) :=
      (LinearMap.continuous_of_finiteDimensional _).measurable
    rw [h2, Measure.smul_apply, Measure.map_apply hmeas hGm, hdet, abs_of_pos hprod, smul_eq_mul]
    congr 2
    ext u
    have hu : ∀ i, Matrix.toLin' (Matrix.diagonal c) u i = c i * u i := fun i => by
      simp [Matrix.mulVec_diagonal]
    simp only [Set.mem_preimage, hG, hF1, Set.mem_ofPred_eq, hu]
    refine and_congr_left fun _ => forall_congr' fun i => ?_
    rw [mul_nonneg_iff_of_pos_left (hc0 i)]
    refine and_congr_right fun _ => ?_
    rcases le_or_gt 1 (α i) with h3 | h3
    · have : c i = 1 := by simp [hc, min_eq_left h3]
      rw [this, one_mul, max_eq_right h3]
    · have h4 : ENNReal.ofReal (c i) = α i := by
        rw [hc]
        simp only [min_eq_right h3.le]
        exact ENNReal.ofReal_toReal (ne_top_of_lt h3)
      rw [ENNReal.ofReal_mul (hc0 i).le, h4, max_eq_left h3.le]
      constructor
      · intro h5
        by_contra hcon
        push Not at hcon
        have := ENNReal.mul_lt_mul_right (a := α i) i.2.ne' (ne_top_of_lt h3) hcon
        rw [mul_one] at this
        exact absurd h5 (not_le.2 this)
      · intro h5
        calc α i * ENNReal.ofReal (u i) ≤ α i * 1 := by gcongr
          _ = α i := mul_one _
  -- splitting off the coordinates of ratio zero
  have hsplit : volume (limitSet α r) = volume F1 := by
    have he := volume_preserving_piEquivPiSubtypeProd (fun _ : Fin d => ℝ) p
    set F2 : Set ({i // ¬ p i} → ℝ) := Set.Icc 0 1 with hF2
    have h1 : limitSet α r =
        (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin d => ℝ) p) ⁻¹' (F1 ×ˢ F2) := by
      ext y
      have hsum : ∑ i, (min 1 (α i)).toReal * y i = ∑ i : {i // p i}, c i * y i := by
        rw [← Fintype.sum_subtype_add_sum_subtype p (fun i => (min 1 (α i)).toReal * y i)]
        rw [add_eq_left]
        refine Finset.sum_eq_zero fun i _ => ?_
        have : α i = 0 := le_antisymm (not_lt.1 i.2) zero_le
        simp [this]
      constructor
      · rintro ⟨h2, h3⟩
        refine ⟨⟨fun i => h2 i, by rw [hsum] at h3; exact h3⟩, fun i => (h2 i).1, fun i => ?_⟩
        have h4 := (h2 i).2
        have : α i = 0 := le_antisymm (not_lt.1 i.2) zero_le
        rw [this, max_eq_left zero_le_one, ← ENNReal.ofReal_one,
          ENNReal.ofReal_le_ofReal_iff zero_le_one] at h4
        exact h4
      · rintro ⟨⟨h2, h3⟩, h4, h5⟩
        refine ⟨fun i => ?_, by rw [hsum]; exact h3⟩
        by_cases hi : p i
        · exact h2 ⟨i, hi⟩
        · refine ⟨h4 ⟨i, hi⟩, le_max_of_le_left ?_⟩
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (h5 ⟨i, hi⟩)
    rw [h1, he.measure_preimage_equiv, Measure.volume_eq_prod, Measure.prod_prod]
    have h2 : volume F2 = 1 := by rw [hF2, Real.volume_Icc_pi]; simp
    rw [h2, mul_one]
  rw [hsplit, profileVolume, eq_div_iff hprod.ne']
  change _ = (volume G).toReal
  rw [hscale, ENNReal.toReal_mul, ENNReal.toReal_ofReal hprod.le, mul_comm]

/-- **Corner counts.** The limit (3) of the written proof for balls. -/
theorem ballCount_tendsto {L : Filter ℕ} {T : ℕ → ℝ} {ℓ : ℕ → Fin d → ℕ} {α : Fin d → ℝ≥0∞}
    {h : ℕ → ℕ} {r : ℝ} (hT : Tendsto T L atTop) (hℓ : ∀ᶠ n in L, ∀ i, 0 < ℓ n i)
    (hα : ∀ i, Tendsto (fun n => ENNReal.ofReal ((ℓ n i : ℝ) / T n)) L (𝓝 (α i)))
    (hh : Tendsto (fun n => (h n : ℝ) / T n) L (𝓝 r)) (hr : 0 < r ∨ ∃ i, 0 < α i) :
    Tendsto (fun n => (ballCount (ℓ n) (h n) : ℝ) / ∏ i, min (T n) (ℓ n i : ℝ)) L
      (𝓝 (profileVolume α r)) := by
  -- the limit is taken in the space of all parameters, where the filter is countably generated
  set f : ℝ × (Fin d → ℕ) × ℕ → ℝ × (Fin d → ℝ≥0∞) × ℝ := fun p =>
    (p.1, fun i => ENNReal.ofReal ((p.2.1 i : ℝ) / p.1), (p.2.2 : ℝ) / p.1) with hf
  set l : Filter (ℝ × (Fin d → ℕ) × ℕ) :=
    comap f (atTop ×ˢ (𝓝 α ×ˢ 𝓝 r)) ⊓ 𝓟 {p | ∀ i, 0 < p.2.1 i} with hl
  have hfl : Tendsto f l (atTop ×ˢ (𝓝 α ×ˢ 𝓝 r)) := tendsto_comap.mono_left inf_le_left
  have h1 : Tendsto (fun p : ℝ × (Fin d → ℕ) × ℕ => p.1) l atTop := hfl.fst
  have h2 : Tendsto (fun p : ℝ × (Fin d → ℕ) × ℕ => fun i =>
      ENNReal.ofReal ((p.2.1 i : ℝ) / p.1)) l (𝓝 α) := hfl.snd.fst
  have h3 : Tendsto (fun p : ℝ × (Fin d → ℕ) × ℕ => (p.2.2 : ℝ) / p.1) l (𝓝 r) := hfl.snd.snd
  have hlim := tendsto_ballCount_aux h1 (mem_inf_of_right (mem_principal_self _))
    (fun i => (tendsto_pi_nhds.1 h2) i) h3 hr
  rw [volume_limitSet] at hlim
  refine hlim.comp (f := fun n => (T n, ℓ n, h n)) ?_
  refine tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_principal.2 hℓ⟩
  exact hT.prodMk ((tendsto_pi_nhds.2 hα).prodMk hh)

end SharpClassificationSavingProfilesUnrestricted
