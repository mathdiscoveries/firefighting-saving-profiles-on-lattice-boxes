/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpClassificationSavingProfilesUnrestricted.ConeFire
public import SharpClassificationSavingProfilesUnrestricted.Cut
public import SharpClassificationSavingProfilesUnrestricted.Scale

/-!
# Escape at small constant strengths

The second part of Section 8 of the written proof. In scaled boxes with `d ≥ 3`, all sides tending
to infinity, `n² = o(|Q_n|)` and at least `f` coordinates of the ignition receding from both
endpoints, every legal sequence with `k` firefighters per turn escapes for `1 ≤ k ≤ d + f - 2`. The
cut estimate continues the quadratic lower bound found in the cone until half of the box burns, and
the turn `u_n = ⌊(T n³)^(1/4)⌋` then witnesses escape.
-/

@[expose] public section

namespace SharpClassificationSavingProfilesUnrestricted

open Filter Topology MeasureTheory Asymptotics
open scoped Classical ENNReal BoundedContinuousFunction

variable {d : ℕ}

theorem reg_zero (N : Fin d → ℕ) : reg (fun _ => 0) N = box N := by
  ext v; simp [mem_reg, mem_box]

/-- The volume estimate that takes the place of the concavity argument in Section 8. -/
theorem truncated_volume_ge (hd : 3 ≤ d) (N : Fin d → ℕ) {K h : ℕ} (hK : 1 ≤ K) (hh : K ≤ h)
    (hN : ∀ i, K ≤ N i) (hW : ∀ i, K * N i ^ 2 ≤ ∏ i, N i) :
    ∏ i, N i = ∏ i, min h (N i) ∨ K * h ^ 2 ≤ ∏ i, min h (N i) := by
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ N hne
  rcases Nat.lt_or_ge h (N a) with h1 | h1
  · right
    by_cases hb : ∃ b, b ≠ a ∧ h ≤ N b
    · obtain ⟨b, hba, hb⟩ := hb
      obtain ⟨c, hc⟩ : ∃ c, c ∉ ({a, b} : Finset (Fin d)) := by
        by_contra hcon
        push Not at hcon
        have h2 : (Finset.univ : Finset (Fin d)).card ≤ ({a, b} : Finset (Fin d)).card :=
          Finset.card_le_card fun x _ => hcon x
        have h3 : ({a, b} : Finset (Fin d)).card ≤ 2 := Finset.card_le_two
        simp only [Finset.card_univ, Fintype.card_fin] at h2
        omega
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
      have hac : a ∉ ({b, c} : Finset (Fin d)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨Ne.symm hba, Ne.symm hc.1⟩
      have hbc : b ∉ ({c} : Finset (Fin d)) := by
        simpa using Ne.symm hc.2
      calc K * h ^ 2 = h * (h * K) := by ring
        _ ≤ ∏ i ∈ ({a, b, c} : Finset (Fin d)), min h (N i) := by
            rw [Finset.prod_insert hac, Finset.prod_insert hbc, Finset.prod_singleton,
              min_eq_left h1.le, min_eq_left hb]
            exact Nat.mul_le_mul le_rfl (Nat.mul_le_mul le_rfl (le_min hh (hN c)))
        _ ≤ ∏ i, min h (N i) := by
            refine Finset.prod_mono_of_subset_of_one_le₀ (Finset.subset_univ _)
              (fun _ _ => Nat.zero_le _) (fun _ _ => le_rfl) fun i _ _ => ?_
            have := hN i
            omega
    · push Not at hb
      have h2 := hW a
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a)] at h2 ⊢
      have h3 : ∏ i ∈ Finset.univ.erase a, min h (N i) = ∏ i ∈ Finset.univ.erase a, N i :=
        Finset.prod_congr rfl fun i hi => min_eq_right (hb i (Finset.ne_of_mem_erase hi)).le
      rw [h3, min_eq_left h1.le]
      have h4 : K * N a ≤ ∏ i ∈ Finset.univ.erase a, N i := by
        refine Nat.le_of_mul_le_mul_left (c := N a) ?_ (by omega)
        calc N a * (K * N a) = K * N a ^ 2 := by ring
          _ ≤ _ := h2
      calc K * h ^ 2 = h * (K * h) := by ring
        _ ≤ h * (K * N a) := Nat.mul_le_mul le_rfl (Nat.mul_le_mul le_rfl h1.le)
        _ ≤ _ := Nat.mul_le_mul le_rfl h4
  · left
    exact Finset.prod_congr rfl fun i hi => (min_eq_right ((ha i hi).trans h1)).symm

/-- The constant `q` in the time step. The cut at turn `t` uses the radius `⌊t / q⌋ + 1`. -/
def stepConst (d k : ℕ) : ℕ := 8 * (d * 2 ^ (d + 1)) * (k + 2)

/-- The continuation of the quadratic lower bound beyond the cone in Section 8. -/
theorem quadratic_growth (hd : 3 ≤ d) {N : Fin d → ℕ} {s : Vertex d} (hs : s ∈ box N) {k : ℕ}
    {σ : Strategy d} (hσ : IsLegal N s (fun _ => k) σ) {K t0 : ℕ}
    (hK : K = 2 * stepConst d k ^ 2) (ht0 : stepConst d k * K ≤ t0)
    (hN : ∀ i, K ≤ N i) (hW : ∀ i, K * N i ^ 2 ≤ ∏ i, N i)
    (h0 : t0 ^ 2 ≤ 4 * (burning N s σ t0).card) :
    ∀ t, t0 ≤ t → t ^ 2 ≤ 4 * (burning N s σ t).card ∨
      (box N).card ≤ 2 * (burning N s σ t).card := by
  have hC : 1 ≤ d * 2 ^ (d + 1) := Nat.mul_pos (by omega) (by positivity)
  set C := d * 2 ^ (d + 1) with hCdef
  have hq : stepConst d k = 8 * C * (k + 2) := rfl
  set q := stepConst d k with hqdef
  have hq1 : k + 2 ≤ q := by rw [hq]; nlinarith
  have hK1 : 2 * q ≤ K := by rw [hK]; nlinarith
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact Or.inl h0
  | succ t ht ih =>
    have hmono : (burning N s σ t).card ≤ (burning N s σ (t + 1)).card :=
      Finset.card_le_card (burning_mono (Nat.le_succ t))
    rcases ih with ih | ih
    swap
    · exact Or.inr (by omega)
    by_cases h1 : (t + 1) ^ 2 ≤ 4 * (burning N s σ t).card
    · exact Or.inl (by omega)
    by_cases h2 : (box N).card ≤ 2 * (burning N s σ t).card
    · exact Or.inr (by omega)
    push Not at h1 h2
    left
    set x := (burning N s σ t).card with hx
    -- the radius of the cut
    set h := t / q + 1 with hh
    have hqt : q ≤ t := by nlinarith
    have hh1 : t < q * h := by rw [hh]; exact Nat.lt_mul_div_succ t (by omega)
    have hh2 : q * h ≤ 2 * t := by
      have := Nat.mul_div_le t q
      rw [hh, mul_add]; omega
    have hKh : K ≤ h := by
      have h3 : K ≤ t / q := (Nat.le_div_iff_mul_le (by omega)).2 (by rw [mul_comm]; omega)
      omega
    have hvol : 2 * x ≤ ∏ i, min h (N i) := by
      rcases truncated_volume_ge hd N (by omega) hKh hN hW with h3 | h3
      · rw [← h3, ← card_box]; exact h2.le
      · refine le_trans ?_ h3
        have h4 : t ^ 2 ≤ (q * h) ^ 2 := Nat.pow_le_pow_left hh1.le 2
        have h5 : K * h ^ 2 = 2 * (q * h) ^ 2 := by rw [hK]; ring
        rw [h5]
        nlinarith
    have hsub : burning N s σ t ⊆ reg (fun _ => 0) N := by
      rw [reg_zero]; exact burning_subset hs t
    have hcut := cut_outer hsub (h := h) (by omega) (by simpa using hvol)
    rw [reg_zero, ← hCdef, ← hx] at hcut
    set o := (outer (box N) (burning N s σ t)).card with ho
    -- the outer boundary has at least `(k + 2) t` vertices
    have hot : (k + 2) * t ≤ o := by
      have h3 : t * (8 * C * ((k + 2) * t)) ≤ t * (8 * C * o) := by
        calc t * (8 * C * ((k + 2) * t)) = q * t ^ 2 := by rw [hq]; ring
          _ ≤ q * (4 * x) := Nat.mul_le_mul le_rfl ih
          _ ≤ q * (4 * (C * h * o)) := by gcongr
          _ = (q * h) * (4 * C * o) := by ring
          _ ≤ (2 * t) * (4 * C * o) := Nat.mul_le_mul hh2 le_rfl
          _ = _ := by ring
      have h4 := Nat.le_of_mul_le_mul_left h3 (by omega)
      exact Nat.le_of_mul_le_mul_left h4 (by omega)
    -- all of it burns except defended vertices
    have hstep : x + o ≤ (burning N s σ (t + 1)).card + k * (t + 1) := by
      have h3 : burning N s σ t ∪ outer (box N) (burning N s σ t) ⊆
          burning N s σ (t + 1) ∪ defended σ t := by
        intro v hv
        rw [Finset.mem_union] at hv ⊢
        by_cases hvD : v ∈ defended σ t
        · exact Or.inr hvD
        · rcases hv with hv | hv
          · exact Or.inl (burning_mono (Nat.le_succ t) hv)
          · obtain ⟨h4, _, w, hw, hwv⟩ := mem_outer.1 hv
            exact Or.inl (burning_step hw hwv h4 hvD)
      have hdis : Disjoint (burning N s σ t) (outer (box N) (burning N s σ t)) := by
        rw [Finset.disjoint_left]
        exact fun v hv hv' => (mem_outer.1 hv').2.1 hv
      have h4 := (Finset.card_le_card h3).trans (Finset.card_union_le _ _)
      rw [Finset.card_union_of_disjoint hdis] at h4
      have h5 := hσ.card_defended t
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm] at h5
      omega
    have h6 : (k + 2) * t = k * t + 2 * t := by ring
    have h7 : k * (t + 1) = k * t + k := by ring
    have h8 : (t + 1) ^ 2 = t ^ 2 + 2 * t + 1 := by ring
    omega

section constant
variable {N : ℕ → Fin d → ℕ} {s : ℕ → Vertex d} {a z : Fin d → ℝ}

/-- The growing range `l_n` of the cone in Section 8. -/
theorem eventually_fits (hs : ∀ n, 1 ≤ n → s n ∈ box (N n))
    (hN : ∀ i, Tendsto (fun n => N n i) atTop atTop) (l : ℕ) :
    ∀ᶠ n in atTop, ∃ sg, Fits (N n) (s n) (freeCoordinates N s) sg l := by
  have h1 : ∀ᶠ n in atTop, ∀ i ∈ freeCoordinates N s, l ≤ min (s n i) (N n i - 1 - s n i) := by
    rw [Filter.eventually_all_finset]
    intro i hi
    exact (Finset.mem_filter.1 hi).2.eventually_ge_atTop l
  have h2 : ∀ᶠ n in atTop, ∀ i, 2 * l + 1 ≤ N n i :=
    eventually_all.2 fun i => (hN i).eventually_ge_atTop _
  filter_upwards [h1, h2, eventually_ge_atTop 1] with n h1 h2 h3
  have hm := mem_box.1 (hs n h3)
  refine ⟨fun i => if s n i + l < N n i then 1 else -1, hm, fun i hi => ?_, fun i => ?_⟩
  · have := h1 i hi
    have := hm i
    omega
  · have := h2 i
    have := hm i
    by_cases h : s n i + l < N n i
    · left; simp [h]
    · right
      refine ⟨by simp [h], by omega⟩

theorem square_small (hV : (fun n : ℕ => (n : ℝ) ^ 2) =o[atTop]
    fun n => ((box (N n)).card : ℝ)) :
    (fun n : ℕ => (n : ℝ) * (n : ℝ)) =o[atTop] fun n => ((box (N n)).card : ℝ) := by
  simpa only [pow_two] using hV

/-- The remark on the cumulative allowance in Section 8. -/
theorem constant_budget (hV : (fun n : ℕ => (n : ℝ) ^ 2) =o[atTop]
    fun n => ((box (N n)).card : ℝ)) (k : ℕ) :
    BudgetLimit N (fun _ _ => k) (fun n => (n : ℝ)) (fun r => k * r) where
  scale_pos n hn := by exact_mod_cast hn
  scale_tendsto := tendsto_natCast_atTop_atTop
  scale_small := square_small hV
  supply_tendsto u hu := by
    have h1 : Tendsto (fun n : ℕ => ((⌊u * (n : ℝ)⌋₊ : ℕ) : ℝ) / n) atTop (𝓝 u) :=
      (tendsto_nat_floor_mul_div_atTop hu).comp tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
    have h3 := (h1.add h2).const_mul (k : ℝ)
    rw [add_zero] at h3
    refine h3.congr fun n => ?_
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring
  limit_continuous := (continuous_const.mul continuous_id).continuousOn
  limit_monotone := fun x _ y _ h => mul_le_mul_of_nonneg_left h (Nat.cast_nonneg k)
  limit_zero := mul_zero _

/-- The growth bound of Section 8 for all legal strategies at once. -/
theorem uniform_growth (hd : 3 ≤ d) (hQ : ScaledBoxes N s a z)
    (hN : ∀ i, Tendsto (fun n => N n i) atTop atTop)
    (hV : (fun n : ℕ => (n : ℝ) ^ 2) =o[atTop] fun n => ((box (N n)).card : ℝ)) :
    ∃ t0 : ℕ, ∀ᶠ n in atTop, ∀ σ : Strategy d,
      IsLegal (N n) (s n) (fun _ => d + (freeCoordinates N s).card - 2) σ → ∀ t, t0 ≤ t →
        t ^ 2 ≤ 4 * (burning (N n) (s n) σ t).card ∨
          (box (N n)).card ≤ 2 * (burning (N n) (s n) σ t).card := by
  set k := d + (freeCoordinates N s).card - 2 with hk
  set K := 2 * stepConst d k ^ 2 with hK
  refine ⟨stepConst d k * K + 2, ?_⟩
  obtain ⟨C, hC1, hC⟩ := hQ.exists_side_le
  have hc : (0 : ℝ) < 1 / (K * C ^ 2 + 1) := by positivity
  filter_upwards [eventually_fits hQ.ignition_mem hN (stepConst d k * K + 2),
    eventually_all.2 fun i => (hN i).eventually_ge_atTop K, hC, (isLittleO_iff.1 hV) hc,
    eventually_ge_atTop 1] with n ⟨sg, h1⟩ h2 h3 h4 h5 σ hσ
  refine quadratic_growth hd (hQ.ignition_mem n h5) hσ hK (Nat.le_add_right _ _) h2 ?_
    (h1.burning_quadratic hd hσ (by omega) le_rfl)
  intro i
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
    one_mul, le_div_iff₀ (by positivity)] at h4
  have h6 : (K : ℝ) * (N n i : ℝ) ^ 2 ≤ ((box (N n)).card : ℝ) := by
    have h7 : (N n i : ℝ) ^ 2 ≤ (C * n) ^ 2 := pow_le_pow_left₀ (by positivity) (h3 i) 2
    calc (K : ℝ) * (N n i : ℝ) ^ 2 ≤ K * (C * n) ^ 2 := by gcongr
      _ = (n : ℝ) ^ 2 * (K * C ^ 2) := by ring
      _ ≤ (n : ℝ) ^ 2 * (K * C ^ 2 + 1) := by gcongr; linarith
      _ ≤ _ := h4
  rw [card_box] at h6
  exact_mod_cast h6

/-- **Escape at small constant strengths**, the first item of
`constant_strength_escape_and_optimum`. -/
theorem constant_escaping {d : ℕ} (hd : 3 ≤ d) (N : ℕ → Fin d → ℕ)
    (s : ℕ → Vertex d) (a z : Fin d → ℝ) (hQ : ScaledBoxes N s a z)
    (hN : ∀ i, Tendsto (fun n => N n i) atTop atTop)
    (hV : (fun n : ℕ => (n : ℝ) ^ 2) =o[atTop] fun n => ((box (N n)).card : ℝ))
    (f : ℕ) (hf : f ≤ (freeCoordinates N s).card)
    (k : ℕ) (hk : 1 ≤ k) (hkf : k ≤ d + f - 2) :
    ∀ σ : ℕ → Strategy d, LegalSequence N s (fun _ _ => k) σ →
      Escaping N s (fun n => (n : ℝ)) σ := by
  have _ := hk
  intro σ hσ
  have hM : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hs := square_small hV
  obtain ⟨t0, h0⟩ := uniform_growth hd hQ hN hV
  set T : ℕ → ℝ := fun n => firstScale (N n) (n : ℝ) with hT
  have hTn : Tendsto (fun n : ℕ => T n / n) atTop (𝓝 0) := scale_isLittleO hQ hM hs
  have hTinf : Tendsto T atTop atTop := scale_tendsto hQ hM hs
  have hTW := scale_product_small hQ hM hs
  -- the fourth root of `T / n`
  set r : ℕ → ℝ := fun n => √√(T n / n) with hr
  have hr0 : Tendsto r atTop (𝓝 0) := by
    have h1 : Tendsto r atTop (𝓝 (√√0)) :=
      ((Real.continuous_sqrt.comp Real.continuous_sqrt).tendsto 0).comp hTn
    rwa [Real.sqrt_zero, Real.sqrt_zero] at h1
  have hrT : ∀ᶠ n : ℕ in atTop, 0 < r n ∧ r n ^ 4 = T n / n ∧ r n < 1 := by
    filter_upwards [hTinf.eventually_gt_atTop 0, eventually_ge_atTop 1,
      hr0.eventually_lt_const one_pos] with n h1 h2 h3
    have h4 : 0 < T n / n := div_pos h1 (by exact_mod_cast h2)
    refine ⟨Real.sqrt_pos.2 (Real.sqrt_pos.2 h4), ?_, h3⟩
    calc r n ^ 4 = (√√(T n / n) ^ 2) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt h4.le]
  have hnr : ∀ᶠ n : ℕ in atTop, T n ≤ n * r n := by
    filter_upwards [hrT, eventually_ge_atTop 1] with n ⟨h1, h2, h3⟩ h4
    have hn : (0 : ℝ) < n := by exact_mod_cast h4
    have h5 : T n = n * r n ^ 4 := by rw [h2]; field_simp
    rw [h5]
    refine mul_le_mul_of_nonneg_left ?_ hn.le
    calc r n ^ 4 ≤ r n ^ 1 := pow_le_pow_of_le_one h1.le h3.le (by norm_num)
      _ = r n := pow_one _
  refine ⟨fun n => ⌊n * r n⌋₊, ?_, ?_⟩
  · rw [isLittleO_iff_tendsto' (by
      filter_upwards [eventually_ge_atTop 1] with n hn h
      have : n = 0 := by exact_mod_cast h
      omega)]
    refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ hr0
    filter_upwards [eventually_ge_atTop 1, hrT] with n h1 h2
    have hn : (0 : ℝ) < n := by exact_mod_cast h1
    rw [div_le_iff₀ hn]
    exact (Nat.floor_le (mul_nonneg hn.le h2.1.le)).trans_eq (mul_comm _ _)
  · refine tendsto_atTop.2 fun B => ?_
    set B' := max B 1 with hB'
    have hB1 : 1 ≤ B' := le_max_right _ _
    have hc : (0 : ℝ) < 1 / (2 * B') := by positivity
    have hr' : ∀ᶠ n in atTop, r n ^ 2 < 1 / (16 * B') := by
      have := hr0.pow 2
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at this
      exact this.eventually_lt_const (by positivity)
    filter_upwards [h0, hrT, hnr, hr', eventually_ge_atTop 1, (isLittleO_iff.1 hTW) hc,
      hTinf.eventually_ge_atTop (max 2 (t0 + 1))] with n h1 ⟨h2, h3, _⟩ h4 h5 h6 h7 h8
    have hn : (0 : ℝ) < n := by exact_mod_cast h6
    have hTpos : 0 < T n := by linarith [le_max_left (2 : ℝ) (t0 + 1)]
    have hnr2 : 2 ≤ n * r n := by linarith [le_max_left (2 : ℝ) (t0 + 1)]
    have hleg : IsLegal (N n) (s n) (fun _ => d + (freeCoordinates N s).card - 2) (σ n) := by
      have h9 := hσ n h6
      exact ⟨fun t => (h9.card_le t).trans (by simp only; omega), h9.subset_box, h9.unburnt,
        h9.undefended⟩
    have ht : t0 ≤ ⌊n * r n⌋₊ := by
      refine Nat.le_floor ?_
      linarith [le_max_right (2 : ℝ) (t0 + 1)]
    refine (le_max_left B 1).trans ?_
    rw [le_div_iff₀ (mul_pos hTpos hn)]
    rcases h1 (σ n) hleg _ ht with h9 | h9
    · have h10 : (n * r n) / 2 ≤ (⌊n * r n⌋₊ : ℝ) := by
        have := Nat.lt_floor_add_one (n * r n)
        linarith
      have h11 : ((⌊n * r n⌋₊ : ℝ)) ^ 2 ≤
          4 * ((burning (N n) (s n) (σ n) ⌊n * r n⌋₊).card : ℝ) := by exact_mod_cast h9
      have h12 : ((n * r n) / 2) ^ 2 ≤ (⌊n * r n⌋₊ : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h10 2
      have h13 : T n * n = n ^ 2 * r n ^ 4 := by rw [h3]; field_simp
      have h14 : B' * r n ^ 2 ≤ 1 / 16 := by
        have := mul_le_mul_of_nonneg_left h5.le (show 0 ≤ B' by positivity)
        calc _ ≤ _ := this
          _ = 1 / 16 := by field_simp
      have h15 : B' * (T n * n) ≤ n ^ 2 * r n ^ 2 * (1 / 16) := by
        calc B' * (T n * n) = n ^ 2 * r n ^ 2 * (B' * r n ^ 2) := by rw [h13]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h14 (by positivity)
      nlinarith
    · rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
        div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at h7
      have h11 : ((box (N n)).card : ℝ) ≤
          2 * ((burning (N n) (s n) (σ n) ⌊n * r n⌋₊).card : ℝ) := by exact_mod_cast h9
      nlinarith

end constant

end SharpClassificationSavingProfilesUnrestricted
