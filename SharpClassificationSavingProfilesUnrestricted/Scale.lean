/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpClassificationSavingProfilesUnrestricted.Process
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Sequences

/-!
# The first scale

Section 1 of the written proof, for scaled boxes and a scale `M_n` that tends to infinity with
`n M_n = o(|Q_n|)`: the first scale exists for all large `n`, tends to infinity and is `o(n)`, and
its volume is `o(|Q_n|)`. Along any subsequence on which all side ratios converge, at least two of
their limits are infinite.
-/

@[expose] public section

namespace SharpClassificationSavingProfilesUnrestricted

open Filter Topology MeasureTheory Asymptotics
open scoped Classical ENNReal BoundedContinuousFunction

theorem boxVolume_continuous {d : ℕ} (N : Fin d → ℕ) : Continuous (boxVolume N) :=
  continuous_finsetProd _ fun _ _ => continuous_id.min continuous_const

theorem boxVolume_le_pow {d : ℕ} (N : Fin d → ℕ) {t : ℝ} (ht : 0 ≤ t) :
    boxVolume N t ≤ t ^ d := by
  calc boxVolume N t ≤ ∏ _i : Fin d, t :=
        Finset.prod_le_prod₀ (fun _ _ => le_min ht (Nat.cast_nonneg _)) fun _ _ => min_le_left _ _
    _ = t ^ d := by simp

theorem boxVolume_one {d : ℕ} {N : Fin d → ℕ} (hN : ∀ i, 0 < N i) : boxVolume N 1 = 1 := by
  refine Finset.prod_eq_one fun i _ => min_eq_left ?_
  exact_mod_cast hN i

/-- The choice of the smallest solution `T_n` in Section 1. -/
theorem firstScale_isLeast {d : ℕ} {N : Fin d → ℕ} {M t : ℝ} (ht : 1 ≤ t)
    (h : boxVolume N t / t = M) :
    IsLeast {t : ℝ | 1 ≤ t ∧ boxVolume N t / t = M} (firstScale N M) := by
  have hc : IsClosed {t : ℝ | 1 ≤ t ∧ boxVolume N t / t = M} := by
    have hcont : ContinuousOn (fun t : ℝ => boxVolume N t / t) (Set.Ici 1) :=
      (boxVolume_continuous N).continuousOn.div continuousOn_id
        fun x hx => (zero_lt_one.trans_le hx).ne'
    exact hcont.preimage_isClosed_of_isClosed isClosed_Ici isClosed_singleton
  exact hc.isLeast_csInf ⟨t, ht, h⟩ ⟨1, fun x hx => hx.1⟩

section
variable {d : ℕ} {N : ℕ → Fin d → ℕ} {s : ℕ → Vertex d} {a z : Fin d → ℝ} {M : ℕ → ℝ}

theorem ScaledBoxes.limit_nonneg (hQ : ScaledBoxes N s a z) (i : Fin d) : 0 ≤ a i :=
  ge_of_tendsto' (hQ.side_tendsto i) fun n => by positivity

/-- The bound `N_(1) = O(n)` of Section 1. -/
theorem ScaledBoxes.exists_side_le (hQ : ScaledBoxes N s a z) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ n : ℕ in atTop, ∀ i, (N n i : ℝ) ≤ K * n := by
  have h0 : 0 ≤ ∑ i, a i := Finset.sum_nonneg fun i _ => hQ.limit_nonneg i
  refine ⟨1 + ∑ i, a i, by linarith, ?_⟩
  rw [eventually_all]
  intro i
  have hi : a i < 1 + ∑ i, a i := by
    linarith [Finset.single_le_sum (fun i _ => hQ.limit_nonneg i) (Finset.mem_univ i)]
  filter_upwards [(hQ.side_tendsto i).eventually_lt_const hi, eventually_gt_atTop 0] with n h hn
  have : (0 : ℝ) < n := by exact_mod_cast hn
  exact ((div_lt_iff₀ this).1 h).le

theorem exists_scale (hQ : ScaledBoxes N s a z) (hM : Tendsto M atTop atTop)
    (hs : (fun n : ℕ => (n : ℝ) * M n) =o[atTop] fun n => ((box (N n)).card : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ t : ℝ, 1 ≤ t ∧ t ≤ ε * n ∧ boxVolume (N n) t / t = M n := by
  obtain ⟨K, hK1, hK⟩ := hQ.exists_side_le
  have hK0 : 0 < K := by linarith
  set c : ℝ := min 1 (ε / K) with hc
  have hc0 : 0 < c := lt_min one_pos (by positivity)
  have hcd : 0 < c ^ d / ε := by positivity
  filter_upwards [hK, hM.eventually_ge_atTop 1, (isLittleO_iff.1 hs) hcd, eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 / ε)] with n h1 h2 h3 h4 h5
  have hn : (0 : ℝ) < n := by exact_mod_cast h4
  have he : 1 ≤ ε * n := by rwa [div_le_iff₀' hε] at h5
  have hV : c ^ d * (box (N n)).card ≤ boxVolume (N n) (ε * n) := by
    rw [card_box, Nat.cast_prod]
    calc c ^ d * ∏ i, (N n i : ℝ) = ∏ i, c * (N n i : ℝ) := by
          rw [Finset.prod_mul_distrib]; simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => le_min ?_ ?_
    · calc c * (N n i : ℝ) ≤ ε / K * (K * n) :=
            mul_le_mul (min_le_right _ _) (h1 i) (by positivity) (by positivity)
        _ = ε * n := by field_simp
    · exact mul_le_of_le_one_left (by positivity) (min_le_left _ _)
  have hup : M n ≤ boxVolume (N n) (ε * n) / (ε * n) := by
    rw [le_div_iff₀ (by positivity)]
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at h3
    calc M n * (ε * n) = ε * (n * M n) := by ring
      _ ≤ ε * (c ^ d / ε * (box (N n)).card) := by gcongr
      _ = c ^ d * (box (N n)).card := by field_simp
      _ ≤ _ := hV
  have hlo : boxVolume (N n) 1 / 1 ≤ M n := by
    rw [boxVolume_one (hQ.side_pos n h4)]; simpa using h2
  have hcont : ContinuousOn (fun t : ℝ => boxVolume (N n) t / t) (Set.Icc 1 (ε * n)) :=
    (boxVolume_continuous _).continuousOn.div continuousOn_id
      fun x hx => (zero_lt_one.trans_le hx.1).ne'
  obtain ⟨t, ht, hte⟩ := intermediate_value_Icc he hcont ⟨hlo, hup⟩
  exact ⟨t, ht.1, ht.2, hte⟩

/-- The scale equation and `T = o(n)` in Section 1, with an explicit `ε`. -/
theorem scale_spec (hQ : ScaledBoxes N s a z) (hM : Tendsto M atTop atTop)
    (hs : (fun n : ℕ => (n : ℝ) * M n) =o[atTop] fun n => ((box (N n)).card : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, IsLeast {t : ℝ | 1 ≤ t ∧ boxVolume (N n) t / t = M n}
      (firstScale (N n) (M n)) ∧ firstScale (N n) (M n) ≤ ε * n := by
  filter_upwards [exists_scale hQ hM hs hε] with n ⟨t, h1, h2, h3⟩
  have h := firstScale_isLeast h1 h3
  exact ⟨h, (h.2 ⟨h1, h3⟩).trans h2⟩

theorem scale_volume (hQ : ScaledBoxes N s a z) (hM : Tendsto M atTop atTop)
    (hs : (fun n : ℕ => (n : ℝ) * M n) =o[atTop] fun n => ((box (N n)).card : ℝ)) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ firstScale (N n) (M n) ∧
      boxVolume (N n) (firstScale (N n) (M n)) = firstScale (N n) (M n) * M n := by
  filter_upwards [scale_spec hQ hM hs one_pos] with n h
  have h1 := h.1.1
  refine ⟨h1.1, ?_⟩
  have h2 := h1.2
  rw [div_eq_iff (zero_lt_one.trans_le h1.1).ne'] at h2
  rw [h2, mul_comm]

theorem scale_tendsto (hQ : ScaledBoxes N s a z) (hM : Tendsto M atTop atTop)
    (hs : (fun n : ℕ => (n : ℝ) * M n) =o[atTop] fun n => ((box (N n)).card : ℝ)) :
    Tendsto (fun n => firstScale (N n) (M n)) atTop atTop := by
  refine tendsto_atTop.2 fun B => ?_
  filter_upwards [scale_volume hQ hM hs, hM.eventually_gt_atTop (max B 1 ^ d),
    hM.eventually_ge_atTop 0] with n ⟨h1, h2⟩ h3 h4
  by_contra hlt
  push Not at hlt
  have h5 := boxVolume_le_pow (N n) (zero_le_one.trans h1)
  have h6 : firstScale (N n) (M n) ^ d ≤ max B 1 ^ d :=
    pow_le_pow_left₀ (by linarith) (hlt.le.trans (le_max_left _ _)) d
  nlinarith

theorem scale_isLittleO (hQ : ScaledBoxes N s a z) (hM : Tendsto M atTop atTop)
    (hs : (fun n : ℕ => (n : ℝ) * M n) =o[atTop] fun n => ((box (N n)).card : ℝ)) :
    Tendsto (fun n : ℕ => firstScale (N n) (M n) / n) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop']
  intro ε hε
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 ((scale_spec hQ hM hs (half_pos hε)).and
    ((scale_volume hQ hM hs).and (eventually_ge_atTop 1)))
  refine ⟨n0, fun n hn => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hn0 n hn.le
  have hn1 : (0 : ℝ) < n := by exact_mod_cast h3
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (by linarith [h2.1]) hn1.le),
    div_lt_iff₀ hn1]
  nlinarith [h1.2]

theorem scale_product_small (hQ : ScaledBoxes N s a z) (hM : Tendsto M atTop atTop)
    (hs : (fun n : ℕ => (n : ℝ) * M n) =o[atTop] fun n => ((box (N n)).card : ℝ)) :
    (fun n => firstScale (N n) (M n) * M n) =o[atTop] fun n => ((box (N n)).card : ℝ) := by
  refine IsBigO.trans_isLittleO (IsBigO.of_bound 1 ?_) hs
  filter_upwards [scale_spec hQ hM hs one_pos, scale_volume hQ hM hs,
    hM.eventually_ge_atTop 0] with n h1 h2 h3
  rw [Real.norm_of_nonneg (mul_nonneg (by linarith [h2.1]) h3),
    Real.norm_of_nonneg (by positivity), one_mul]
  exact mul_le_mul_of_nonneg_right (by linarith [h1.2]) h3

variable {L : Filter ℕ} {α : Fin d → ℝ≥0∞}

/-- Side ratios along a filter `L`. The written proof passes to subsequences; here `L` is any
filter finer than `atTop`, usually an ultrafilter. -/
def RatiosAlong (L : Filter ℕ) (N : ℕ → Fin d → ℕ) (M : ℕ → ℝ) (α : Fin d → ℝ≥0∞) : Prop :=
  ∀ i, Tendsto (fun n => ENNReal.ofReal ((N n i : ℝ) / firstScale (N n) (M n))) L (𝓝 (α i))

theorem ratio_eventually_ge (hr : RatiosAlong L N M α) (hL : L ≤ atTop)
    (hQ : ScaledBoxes N s a z) (hM : Tendsto M atTop atTop)
    (hs : (fun n : ℕ => (n : ℝ) * M n) =o[atTop] fun n => ((box (N n)).card : ℝ))
    {i : Fin d} (hi : α i = ⊤) {K : ℝ} (hK : 0 ≤ K) :
    ∀ᶠ n in L, K * firstScale (N n) (M n) ≤ N n i := by
  have h := hr i
  rw [hi] at h
  filter_upwards [h.eventually_const_lt (ENNReal.ofReal_lt_top (r := K)),
    hL (scale_volume hQ hM hs)] with n h1 h2
  have hT : 0 < firstScale (N n) (M n) := by linarith [h2.1]
  have := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hK).1 h1
  exact ((lt_div_iff₀ hT).1 this).le

/-- The remark on macroscopic sides in Section 1. -/
theorem ratio_macroscopic [L.NeBot] (hr : RatiosAlong L N M α) (hL : L ≤ atTop)
    (hQ : ScaledBoxes N s a z) (hM : Tendsto M atTop atTop)
    (hs : (fun n : ℕ => (n : ℝ) * M n) =o[atTop] fun n => ((box (N n)).card : ℝ))
    {i : Fin d} (hi : 0 < a i) : α i = ⊤ := by
  refine tendsto_nhds_unique (hr i) ?_
  refine ENNReal.tendsto_ofReal_atTop.comp ?_
  have h0 : Tendsto (fun n : ℕ => firstScale (N n) (M n) / n) L (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(scale_isLittleO hQ hM hs).mono_left hL, ?_⟩
    filter_upwards [hL (scale_volume hQ hM hs), hL (eventually_ge_atTop 1)] with n h h1
    have hn : (0 : ℝ) < n := by exact_mod_cast h1
    exact div_pos (by linarith [h.1]) hn
  refine (((hQ.side_tendsto i).mono_left hL).pos_mul_atTop hi h0.inv_tendsto_nhdsGT_zero).congr' ?_
  filter_upwards [hL (eventually_ge_atTop 1)] with n h1
  have hn : (0 : ℝ) < n := by exact_mod_cast h1
  simp only [Pi.inv_apply]
  field_simp

/-- The step of Section 1 that finds a second infinite ratio from `n M_n = o(|Q_n|)`. -/
theorem ratio_second [L.NeBot] (hr : RatiosAlong L N M α) (hL : L ≤ atTop)
    (hQ : ScaledBoxes N s a z) (hM : Tendsto M atTop atTop)
    (hs : (fun n : ℕ => (n : ℝ) * M n) =o[atTop] fun n => ((box (N n)).card : ℝ))
    {i0 : Fin d} (hi : 0 < a i0) : ∃ j, j ≠ i0 ∧ α j = ⊤ := by
  by_contra hcon
  push Not at hcon
  obtain ⟨K, hK1, hK⟩ := hQ.exists_side_le
  -- a common bound for the finite ratios
  obtain ⟨B, hB1, hB⟩ : ∃ B : ℝ, 1 ≤ B ∧ ∀ j, j ≠ i0 → α j < ENNReal.ofReal B := by
    refine ⟨1 + ∑ j, (α j).toReal, by
      linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) =>
        (ENNReal.toReal_nonneg (a := α j))], fun j hj => ?_⟩
    have h1 : (α j).toReal < 1 + ∑ j, (α j).toReal := by
      linarith [Finset.single_le_sum (fun j _ => ENNReal.toReal_nonneg (a := α j))
        (Finset.mem_univ j)]
    exact (ENNReal.lt_ofReal_iff_toReal_lt (hcon j hj)).2 h1
  have hev : ∀ᶠ n in L, ∀ j, j ≠ i0 → (N n j : ℝ) ≤ B * firstScale (N n) (M n) := by
    rw [eventually_all]
    intro j
    by_cases hj : j = i0
    · simp [hj]
    · filter_upwards [(hr j).eventually_lt_const (hB j hj), hL (scale_volume hQ hM hs)]
        with n h1 h2 _
      have hT : 0 < firstScale (N n) (M n) := by linarith [h2.1]
      have := (ENNReal.ofReal_lt_ofReal_iff (by linarith)).1 h1
      exact ((div_lt_iff₀ hT).1 this).le
  have hc : (0 : ℝ) < 1 / (2 * (K * B ^ d)) := by positivity
  obtain ⟨n, h1, h2, h3, h4, h5, h6, h7⟩ := (hev.and (((scale_volume hQ hM hs).filter_mono hL).and
    ((hK.filter_mono hL).and ((((isLittleO_iff.1 hs) hc).filter_mono hL).and
    (((eventually_ge_atTop 1).filter_mono hL).and
    ((ratio_eventually_ge hr hL hQ hM hs (ratio_macroscopic hr hL hQ hM hs hi) zero_le_one).and
    ((hM.eventually_gt_atTop 0).filter_mono hL))))))).exists
  set T := firstScale (N n) (M n) with hT
  have hT1 : 1 ≤ T := h2.1
  have hn : (0 : ℝ) < n := by exact_mod_cast h5
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at h4
  -- the box has at most `K n B^d M` vertices
  have hW : ((box (N n)).card : ℝ) ≤ K * n * (B ^ d * M n) := by
    have hprod : ∀ j ∈ Finset.univ.erase i0, (N n j : ℝ) ≤ B * min T (N n j) := by
      intro j hj
      rw [mul_min_of_nonneg _ _ (by linarith)]
      exact le_min (h1 j (Finset.ne_of_mem_erase hj)) (le_mul_of_one_le_left (by positivity) hB1)
    have hV : T * ∏ j ∈ Finset.univ.erase i0, min T (N n j : ℝ) = T * M n := by
      rw [← h2.2, boxVolume, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i0),
        min_eq_left (by simpa using h6)]
    have hV' := mul_left_cancel₀ (by positivity) hV
    rw [card_box, Nat.cast_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i0)]
    refine mul_le_mul (h3 i0) ?_ (by positivity) (by positivity)
    calc ∏ j ∈ Finset.univ.erase i0, (N n j : ℝ)
        ≤ ∏ j ∈ Finset.univ.erase i0, B * min T (N n j : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity) hprod
      _ = B ^ (d - 1) * M n := by
          rw [Finset.prod_mul_distrib, hV', Finset.prod_const, Finset.card_erase_of_mem
            (Finset.mem_univ _)]
          simp
      _ ≤ B ^ d * M n := by
          gcongr
          omega
  have hpos : 0 < (n : ℝ) * M n := by positivity
  have : (n : ℝ) * M n ≤ 1 / (2 * (K * B ^ d)) * (K * n * (B ^ d * M n)) :=
    h4.trans (by gcongr)
  have h8 : 1 / (2 * (K * B ^ d)) * (K * n * (B ^ d * M n)) = (n * M n) / 2 := by
    field_simp
  linarith

end

/-- **The first scale.** For all sufficiently large `n` the equation `V_n(t) / t = M n` has a
smallest solution `T_n ≥ 1`, and along some subsequence all ratios `N n i / T_n` converge in
`[0, ∞]`. -/
theorem first_scale_and_ratio_subsequence {d : ℕ} (hd : 2 ≤ d) (N : ℕ → Fin d → ℕ)
    (s : ℕ → Vertex d) (a z : Fin d → ℝ) (hQ : ScaledBoxes N s a z)
    (g : ℕ → ℕ → ℕ) (M : ℕ → ℝ) (F : ℝ → ℝ) (hB : BudgetLimit N g M F) :
    (∀ᶠ n in atTop,
       IsLeast {t : ℝ | 1 ≤ t ∧ boxVolume (N n) t / t = M n} (firstScale (N n) (M n))) ∧
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ α : Fin d → ℝ≥0∞, SideRatios (N ∘ φ) (M ∘ φ) α := by
  have _ := hd
  refine ⟨(scale_spec hQ hB.scale_tendsto hB.scale_small one_pos).mono fun _ h => h.1, ?_⟩
  obtain ⟨α, φ, hφ, h⟩ := CompactSpace.tendsto_subseq
    fun n (i : Fin d) => ENNReal.ofReal ((N n i : ℝ) / firstScale (N n) (M n))
  exact ⟨φ, hφ, α, fun i => (tendsto_pi_nhds.1 h) i⟩

end SharpClassificationSavingProfilesUnrestricted
