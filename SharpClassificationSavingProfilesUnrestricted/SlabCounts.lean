/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpClassificationSavingProfilesUnrestricted.Spheres
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp

/-!
# Corner counts of a slab

Section 10 of the written proof. For a slab `n × n × w` the layers and corner balls have exact
polynomial formulas below radius `n`. They lie between values of the continuous functions `slabL`
and `slabC` at nearby radii. For fixed `b > 0` and positive `w → ∞` with `w = o(n)`, this gives the
asymptotic size of the ball through the first layer with at least `b n` vertices, without separating
the ranges of `w / √n`.
-/

@[expose] public section

namespace SharpClassificationSavingProfilesUnrestricted

open Filter Topology MeasureTheory Asymptotics
open scoped Classical ENNReal BoundedContinuousFunction

/-- The continuous layer size `(x² - (x - w)₊²) / 2` of a slab of thickness `w`. -/
noncomputable def slabL (w x : ℝ) : ℝ := (x ^ 2 - max (x - w) 0 ^ 2) / 2

/-- The continuous ball size `(x³ - (x - w)₊³) / 6` of a slab of thickness `w`. -/
noncomputable def slabC (w x : ℝ) : ℝ := (x ^ 3 - max (x - w) 0 ^ 3) / 6

theorem slabL_strictMono {w x y : ℝ} (hw : 0 < w) (hx : 0 ≤ x) (hxy : x < y) :
    slabL w x < slabL w y := by
  unfold slabL
  rcases le_total (x - w) 0 with h1 | h1 <;> rcases le_total (y - w) 0 with h2 | h2 <;>
    simp only [max_eq_left, max_eq_right, h1, h2] <;> nlinarith

theorem slabC_mono {w x y : ℝ} (hw : 0 < w) (hx : 0 ≤ x) (hxy : x ≤ y) :
    slabC w x ≤ slabC w y := by
  unfold slabC
  have hc : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → u ^ 3 ≤ v ^ 3 := fun h h' => pow_le_pow_left₀ h h' 3
  rcases le_total (x - w) 0 with h1 | h1 <;> rcases le_total (y - w) 0 with h2 | h2 <;>
    simp only [max_eq_left, max_eq_right, h1, h2]
  · linarith [hc hx hxy]
  · have := hc hx (show x ≤ w by linarith)
    nlinarith [mul_nonneg (mul_nonneg hw.le h2) (show 0 ≤ y by linarith), mul_pos hw hw]
  · linarith [pow_nonneg h1 3, hc hx hxy]
  · nlinarith [mul_nonneg hw.le (sub_nonneg.2 hxy), mul_nonneg hw.le h1,
      mul_nonneg (mul_nonneg hw.le (sub_nonneg.2 hxy)) h1,
      mul_nonneg (mul_nonneg hw.le (sub_nonneg.2 hxy)) h2]

theorem slabC_scale {w x l : ℝ} (hw : 0 < w) (hx : 0 ≤ x) (hl : 1 ≤ l) :
    slabC w (l * x) ≤ l ^ 3 * slabC w x := by
  unfold slabC
  have h : l * max (x - w) 0 ≤ max (l * x - w) 0 := by
    rw [mul_max_of_nonneg _ _ (by linarith), mul_zero]
    exact max_le_max (by nlinarith) le_rfl
  have h2 := pow_le_pow_left₀ (mul_nonneg (by linarith) (le_max_right _ _)) h 3
  have _ := hx
  nlinarith

/-- The layer count in (20). -/
theorem lay_slab {n w h : ℕ} (hn : h < n) :
    2 * lay ![n, n, w] 0 h + (h + 1 - w) * (h + 1 - w + 1) = (h + 1) * (h + 2) := by
  have h1 : lay ![n, n, w] 0 h = ∑ j ∈ Finset.range (min w (h + 1)), (h + 1 - j) := by
    unfold lay ballCount
    rw [Finset.card_eq_sum_card_fiberwise (f := fun v => v 2)
      (t := Finset.range (min w (h + 1)))]
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [← Finset.card_range (h + 1 - j)]
      refine Finset.card_nbij' (fun v => v 1) (fun y => ![0, y, j]) ?_ ?_ ?_ ?_
      · intro v hv
        simp only [Finset.mem_coe, Finset.mem_filter, Fin.sum_univ_three, Finset.mem_range] at *
        omega
      · intro y hy
        simp only [Finset.mem_coe, Finset.mem_filter, Fin.sum_univ_three, Finset.mem_range,
          mem_box, Fin.forall_fin_succ] at *
        simp [Function.update]
        omega
      · intro v hv
        simp only [Finset.mem_coe, Finset.mem_filter, mem_box] at hv
        have h0 := hv.1.1 0
        simp only [Function.update_self] at h0
        funext i
        fin_cases i <;> simp <;> omega
      · intro y _
        simp
    · intro v hv
      simp only [Finset.mem_coe, Finset.mem_filter, Fin.sum_univ_three, Finset.mem_range,
        mem_box] at *
      have h0 := hv.1 2
      simp [Function.update] at h0
      omega
  have h2 : ∀ m, m ≤ h + 1 →
      2 * (∑ j ∈ Finset.range m, (h + 1 - j)) + (h + 1 - m) * (h + 1 - m + 1)
        = (h + 1) * (h + 2) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have := ih (by omega)
      obtain ⟨c, hc⟩ : ∃ c, h + 1 - m = c + 1 := ⟨h - m, by omega⟩
      rw [Finset.sum_range_succ, hc, show h + 1 - (m + 1) = c by omega]
      rw [hc] at this
      nlinarith
  rw [h1, ← h2 (min w (h + 1)) (min_le_right _ _)]
  congr 2 <;> omega

theorem ray_slab {n w h : ℕ} (hw : 0 < w) (hn : h < n) :
    6 * ray ![n, n, w] 0 h + (h + 1 - w) * (h + 1 - w + 1) * (h + 1 - w + 2)
      = (h + 1) * (h + 2) * (h + 3) := by
  induction h with
  | zero =>
    have := lay_slab (w := w) hn
    simp only [ray, zero_add, Finset.range_one, Finset.sum_singleton]
    rw [show 0 + 1 - w = 0 by omega] at *
    omega
  | succ h ih =>
    have h1 := ih (by omega)
    have h2 := lay_slab (w := w) hn
    unfold ray at *
    rw [Finset.sum_range_succ]
    rcases le_or_gt w (h + 1) with h3 | h3
    · obtain ⟨c, hc⟩ : ∃ c, h + 1 = w + c := ⟨h + 1 - w, by omega⟩
      rw [show h + 1 + 1 - w = c + 1 by omega] at *
      rw [show h + 1 - w = c by omega] at h1
      nlinarith
    · rw [show h + 1 + 1 - w = 0 by omega] at *
      rw [show h + 1 - w = 0 by omega] at h1
      nlinarith

theorem natSub_cast_max (h w k : ℕ) :
    ((h + k - w : ℕ) : ℝ) = max ((h + k : ℝ) - w) 0 := by
  rcases le_total w (h + k) with h1 | h1
  · have : (w : ℝ) ≤ h + k := by exact_mod_cast h1
    rw [Nat.cast_sub h1, max_eq_left (by linarith)]; push_cast; ring
  · have : (h + k : ℝ) ≤ w := by exact_mod_cast h1
    rw [Nat.sub_eq_zero_of_le h1, max_eq_right (by linarith)]; simp

/-- The step from the exact layer count to the continuous size. -/
theorem lay_slab_bounds {n w h : ℕ} (hn : h < n) :
    slabL w (h + 1) ≤ lay ![n, n, w] 0 h ∧ (lay ![n, n, w] 0 h : ℝ) ≤ slabL w (h + 2) := by
  have h1 : (2 * lay ![n, n, w] 0 h + (h + 1 - w : ℕ) * ((h + 1 - w : ℕ) + 1) : ℝ)
      = (h + 1) * (h + 2) := by exact_mod_cast lay_slab (w := w) hn
  have h2 := natSub_cast_max h w 1
  have h3 := natSub_cast_max h w 2
  have h4 : ((h + 1 - w : ℕ) : ℝ) ≤ h + 1 := by exact_mod_cast Nat.sub_le _ _
  have h5 : ((h + 2 - w : ℕ) : ℝ) ≤ (h + 1 - w : ℕ) + 1 := by exact_mod_cast (by omega)
  have h6 : (0 : ℝ) ≤ (h + 2 - w : ℕ) := Nat.cast_nonneg _
  push_cast at h2 h3
  unfold slabL
  rw [← h2, ← h3]
  constructor <;> nlinarith

theorem ray_slab_bounds {n w h : ℕ} (hw : 0 < w) (hn : h < n) :
    slabC w (h + 1) ≤ ray ![n, n, w] 0 h ∧ (ray ![n, n, w] 0 h : ℝ) ≤ slabC w (h + 3) := by
  have h1 : (6 * ray ![n, n, w] 0 h + (h + 1 - w : ℕ) * ((h + 1 - w : ℕ) + 1) *
      ((h + 1 - w : ℕ) + 2) : ℝ) = (h + 1) * (h + 2) * (h + 3) := by
    exact_mod_cast ray_slab hw hn
  have h2 := natSub_cast_max h w 1
  have h3 := natSub_cast_max h w 3
  have h4 : ((h + 1 - w : ℕ) : ℝ) ≤ h + 1 := by exact_mod_cast Nat.sub_le _ _
  have h5 : ((h + 3 - w : ℕ) : ℝ) ≤ (h + 1 - w : ℕ) + 2 := by exact_mod_cast (by omega)
  have h6 : (0 : ℝ) ≤ (h + 3 - w : ℕ) := Nat.cast_nonneg _
  have h7 : (0 : ℝ) ≤ (h + 1 - w : ℕ) := Nat.cast_nonneg _
  push_cast at h2 h3
  unfold slabC
  rw [← h2, ← h3]
  have h8 := pow_le_pow_left₀ h6 h5 3
  constructor <;> nlinarith

/-- For positive `b`, `n` and `w`, the radius where the continuous layer size equals `b n`. -/
noncomputable def slabRadius (b n w : ℝ) : ℝ :=
  if w ^ 2 ≤ 2 * b * n then b * n / w + w / 2 else √(2 * b * n)

theorem slabRadius_spec {b n w : ℝ} (hb : 0 < b) (hn : 0 < n) (hw : 0 < w) :
    0 < slabRadius b n w ∧ slabL w (slabRadius b n w) = b * n ∧
      slabC w (slabRadius b n w) = n ^ (3 / 2 : ℝ) * slabLambda b (w / √n) := by
  have hs : 0 < √n := Real.sqrt_pos.2 hn
  have hs2 : √n ^ 2 = n := Real.sq_sqrt hn.le
  have hn32 : n ^ (3 / 2 : ℝ) = √n ^ 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn.le]; norm_num
  have hcond : w / √n ≤ √(2 * b) ↔ w ^ 2 ≤ 2 * b * n := by
    rw [Real.le_sqrt' (div_pos hw hs), div_pow, hs2, div_le_iff₀ hn]
  unfold slabRadius slabLambda slabL slabC
  by_cases h : w ^ 2 ≤ 2 * b * n
  · rw [ite_eq_left (hcond.2 h), ite_eq_left h]
    have h1 : b * n / w + w / 2 - w = b * n / w - w / 2 := by ring
    have h2 : 0 ≤ b * n / w - w / 2 := by
      rw [sub_nonneg, div_le_div_iff₀ (by norm_num) hw]; nlinarith
    rw [h1, max_eq_left h2, hn32]
    refine ⟨by positivity, by field_simp; ring, ?_⟩
    have h3 : n = √n ^ 2 := hs2.symm
    generalize √n = t at *
    subst h3
    field_simp
    ring
  · rw [ite_eq_right (fun h' => h (hcond.1 h')), ite_eq_right h]
    have h0 : 0 < 2 * b * n := by positivity
    have h1 : √(2 * b * n) ≤ w := by
      rw [Real.sqrt_le_left hw.le]; linarith
    rw [max_eq_right (by linarith)]
    have h2 : √(2 * b * n) ^ 2 = 2 * b * n := Real.sq_sqrt h0.le
    refine ⟨Real.sqrt_pos.2 h0, by rw [h2]; ring, ?_⟩
    have hb32 : b ^ (3 / 2 : ℝ) = √b ^ 3 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hb.le]; norm_num
    rw [hn32, hb32, Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num)]
    have h3 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    calc ((√2 * √b * √n) ^ 3 - 0 ^ 3) / 6 = √2 ^ 2 * √2 * √b ^ 3 * √n ^ 3 / 6 := by ring
      _ = _ := by rw [h3]; ring

section
variable {w : ℕ → ℕ} {b : ℝ}

/-- Locates the first large layer without separating the ranges of `w / √n`. -/
theorem slab_firstLayer {n w : ℕ} (hb : 0 < b) (hn : 0 < n) (hw : 0 < w)
    (hr : slabRadius b n w + 1 < n) :
    firstLayer ![n, n, w] (b * n) < n ∧
      (firstLayer ![n, n, w] (b * n) : ℝ) ≤ slabRadius b n w ∧
      slabRadius b n w ≤ firstLayer ![n, n, w] (b * n) + 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  obtain ⟨h1, h2, _⟩ := slabRadius_spec hb hn' hw'
  set X := slabRadius b n w with hX
  have hlay : ∀ h < n, layerCount ![n, n, w] h = lay ![n, n, w] 0 h := fun h hh =>
    layerCount_eq_lay (by simpa using hh)
  have hmono : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → slabL w x ≤ slabL w y := fun hx hxy => by
    rcases hxy.eq_or_lt with h | h
    · rw [h]
    · exact (slabL_strictMono hw' hx h).le
  have hc : ⌈X⌉₊ < n := by
    have := Nat.ceil_lt_add_one h1.le
    exact_mod_cast this.trans hr
  have hmem : ⌈X⌉₊ ∈ {h : ℕ | b * n ≤ (layerCount ![n, n, w] h : ℝ)} := by
    rw [Set.mem_ofPred_eq, hlay _ hc, ← h2]
    exact (hmono h1.le ((Nat.le_ceil X).trans (by linarith))).trans (lay_slab_bounds hc).1
  have hle : firstLayer ![n, n, w] (b * n) ≤ ⌈X⌉₊ := Nat.sInf_le hmem
  have hin := Nat.sInf_mem ⟨_, hmem⟩
  change b * n ≤ (layerCount ![n, n, w] (firstLayer ![n, n, w] (b * n)) : ℝ) at hin
  have hnot : ∀ k < firstLayer ![n, n, w] (b * n),
      ¬ b * n ≤ (layerCount ![n, n, w] k : ℝ) := fun k hk => Nat.notMem_of_lt_sInf hk
  set H := firstLayer ![n, n, w] (b * n) with hH
  have hHn : H < n := hle.trans_lt hc
  refine ⟨hHn, ?_, ?_⟩
  · by_contra hcon
    push Not at hcon
    obtain ⟨k, hk⟩ : ∃ k, H = k + 1 := by
      refine Nat.exists_eq_succ_of_ne_zero fun h0 => ?_
      rw [h0] at hcon; simp at hcon; linarith
    refine hnot k (by omega) ?_
    rw [hlay k (by omega), ← h2]
    refine le_trans ?_ (lay_slab_bounds (by omega)).1
    rw [hk] at hcon
    push_cast at hcon
    exact hmono h1.le hcon.le
  · by_contra hcon
    push Not at hcon
    rw [hlay H hHn] at hin
    have h3 := slabL_strictMono hw' (show (0 : ℝ) ≤ H + 2 by positivity) hcon
    linarith [(lay_slab_bounds (w := w) hHn).2]

/-- The size of the ball at the first large layer in Section 10, without separating the ranges of
`w / √n`. -/
theorem slab_ball_asymptotic (hb : 0 < b) (hpos : ∀ n, 1 ≤ n → 0 < w n)
    (hw : Tendsto w atTop atTop)
    (hthin : (fun n => (w n : ℝ)) =o[atTop] fun n : ℕ => (n : ℝ)) :
    (fun n => (ballCount ![n, n, w n] (firstLayer ![n, n, w n] (b * n)) : ℝ)) ~[atTop]
      (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ) * slabLambda b (w n / √n)) := by
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hw' : Tendsto (fun n => (w n : ℝ)) atTop atTop := hcast.comp hw
  -- the continuous radius tends to infinity and is at most `n / 2`
  have hlow : ∀ n : ℕ, 1 ≤ n → √(2 * b * n) ≤ slabRadius b n (w n) := by
    intro n hn
    have h0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 : (0 : ℝ) < w n := by exact_mod_cast hpos n hn
    obtain ⟨h2, h3, _⟩ := slabRadius_spec hb h0 h1
    rw [Real.sqrt_le_left h2.le]
    unfold slabL at h3
    nlinarith [sq_nonneg (max (slabRadius b n (w n) - w n) 0)]
  have hXtop : Tendsto (fun n : ℕ => slabRadius b n (w n)) atTop atTop := by
    refine tendsto_atTop_mono' _ (eventually_atTop.2 ⟨1, hlow⟩) ?_
    exact Real.tendsto_sqrt_atTop.comp (hcast.const_mul_atTop (by positivity))
  have hup : ∀ᶠ n : ℕ in atTop, slabRadius b n (w n) + 1 < n := by
    filter_upwards [hthin.bound (show (0 : ℝ) < 1 / 4 by norm_num),
      hw'.eventually_ge_atTop (4 * b), hcast.eventually_ge_atTop (32 * b),
      hcast.eventually_ge_atTop 8, eventually_ge_atTop 1] with n h1 h2 h3 h4 h5
    have h0 : (0 : ℝ) < n := by linarith
    have hw0 : (0 : ℝ) < w n := by exact_mod_cast hpos n h5
    rw [Real.norm_of_nonneg hw0.le, Real.norm_of_nonneg h0.le] at h1
    unfold slabRadius
    split_ifs with h
    · have : b * n / w n ≤ n / 4 := by
        rw [div_le_div_iff₀ hw0 (by norm_num)]; nlinarith
      linarith
    · have : √(2 * b * n) ≤ n / 4 := by
        rw [Real.sqrt_le_left (by positivity)]; nlinarith
      linarith
  have hg : Tendsto (fun n : ℕ => (1 - 1 / slabRadius b n (w n)) ^ 3) atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_nhds (x := (1 : ℝ)).div_atTop
      hXtop)
    simpa using this.pow 3
  have hG : Tendsto (fun n : ℕ => (1 + 3 / slabRadius b n (w n)) ^ 3) atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_const_nhds (x := (3 : ℝ)).div_atTop
      hXtop)
    simpa using this.pow 3
  have hmain : ∀ᶠ n : ℕ in atTop,
      0 < (n : ℝ) ^ (3 / 2 : ℝ) * slabLambda b (w n / √n) ∧
      (1 - 1 / slabRadius b n (w n)) ^ 3 ≤
        (ballCount ![n, n, w n] (firstLayer ![n, n, w n] (b * n)) : ℝ) /
          ((n : ℝ) ^ (3 / 2 : ℝ) * slabLambda b (w n / √n)) ∧
      (ballCount ![n, n, w n] (firstLayer ![n, n, w n] (b * n)) : ℝ) /
          ((n : ℝ) ^ (3 / 2 : ℝ) * slabLambda b (w n / √n)) ≤
        (1 + 3 / slabRadius b n (w n)) ^ 3 := by
    filter_upwards [hup, hXtop.eventually_ge_atTop 2, eventually_ge_atTop 1] with n h1 h2 h3
    have h0 : (0 : ℝ) < n := by exact_mod_cast h3
    have hwn : (0 : ℝ) < w n := by exact_mod_cast hpos n h3
    obtain ⟨h4, _, h5⟩ := slabRadius_spec hb h0 hwn
    obtain ⟨h6, h7, h8⟩ := slab_firstLayer hb h3 (hpos n h3) h1
    set X := slabRadius b n (w n) with hX
    set H := firstLayer ![n, n, w n] (b * n) with hH
    have h9 : (ballCount ![n, n, w n] H : ℝ) = ray ![n, n, w n] 0 H := by
      rw [ballCount_eq_ray (a := 0) (by simpa using h6)]
    obtain ⟨h10, h11⟩ := ray_slab_bounds (hpos n h3) h6
    have hpos' : 0 < slabC (w n) X := by
      unfold slabC
      have : max (X - w n) 0 < X := max_lt (by linarith) h4
      have := pow_lt_pow_left₀ this (le_max_right _ _) (show 3 ≠ 0 by norm_num)
      linarith
    rw [← h5, h9]
    refine ⟨hpos', ?_, ?_⟩
    · rw [le_div_iff₀ hpos']
      have h12 : slabC (w n) X ≤ (X / (X - 1)) ^ 3 * slabC (w n) (X - 1) := by
        have := slabC_scale hwn (show 0 ≤ X - 1 by linarith)
          (show 1 ≤ X / (X - 1) by rw [one_le_div (by linarith)]; linarith)
        rwa [div_mul_cancel₀ _ (by linarith)] at this
      have h13 : (1 - 1 / X) ^ 3 * (X / (X - 1)) ^ 3 = 1 := by
        rw [← mul_pow]
        have : (1 - 1 / X) * (X / (X - 1)) = 1 := by
          have : X - 1 ≠ 0 := by linarith
          field_simp
        rw [this, one_pow]
      have h14 : 0 ≤ (1 - 1 / X) ^ 3 := by
        refine pow_nonneg ?_ 3
        rw [sub_nonneg, div_le_one h4]; linarith
      calc (1 - 1 / X) ^ 3 * slabC (w n) X
          ≤ (1 - 1 / X) ^ 3 * ((X / (X - 1)) ^ 3 * slabC (w n) (X - 1)) := by gcongr
        _ = slabC (w n) (X - 1) := by rw [← mul_assoc, h13, one_mul]
        _ ≤ slabC (w n) (H + 1) := slabC_mono hwn (by linarith) (by linarith)
        _ ≤ _ := h10
    · rw [div_le_iff₀ hpos']
      calc (ray ![n, n, w n] 0 H : ℝ) ≤ slabC (w n) (H + 3) := h11
        _ ≤ slabC (w n) (X + 3) := slabC_mono hwn (by positivity) (by linarith)
        _ = slabC (w n) ((1 + 3 / X) * X) := by congr 1; field_simp
        _ ≤ _ := slabC_scale hwn h4.le (by
          have : 0 ≤ 3 / X := by positivity
          linarith)
  rw [isEquivalent_iff_tendsto_one (hmain.mono fun n h => h.1.ne')]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hg hG (hmain.mono fun n h => h.2.1)
    (hmain.mono fun n h => h.2.2)

/-- Needed because the two formulas for `Λ_b` meet at the transition point. -/
theorem slabLambda_of_ge (hb : 0 < b) {c : ℝ} (hc : √(2 * b) ≤ c) :
    slabLambda b c = √2 / 3 * b ^ (3 / 2 : ℝ) := by
  unfold slabLambda
  split_ifs with h
  · have hc' : c = √2 * √b := by rw [← Real.sqrt_mul (by norm_num)]; exact le_antisymm h hc
    have hb32 : b ^ (3 / 2 : ℝ) = √b ^ 3 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hb.le]; norm_num
    have h1 : 0 < √b := Real.sqrt_pos.2 hb
    have h2 : 0 < √2 := Real.sqrt_pos.2 (by norm_num)
    have h3 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h4 : b = √b ^ 2 := (Real.sq_sqrt hb.le).symm
    rw [hb32, hc']
    generalize √b = t at *
    subst h4
    have h5 : √2 ^ 4 = 4 := by
      rw [show √2 ^ 4 = (√2 ^ 2) ^ 2 by ring, h3]; norm_num
    field_simp
    nlinarith
  · rfl

/-- The thin range in Section 10. -/
theorem slab_thin (hb : 0 < b) (hpos : ∀ n, 1 ≤ n → 0 < w n)
    (h0 : Tendsto (fun n : ℕ => (w n : ℝ) / √n) atTop (𝓝 0)) :
    (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ) * slabLambda b (w n / √n)) ~[atTop]
      (fun n : ℕ => b ^ 2 * (n : ℝ) ^ 2 / (2 * w n)) := by
  have hne : ∀ᶠ n : ℕ in atTop, b ^ 2 * (n : ℝ) ^ 2 / (2 * w n) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h1 : (0 : ℝ) < n := by exact_mod_cast hn
    have h2 : (0 : ℝ) < w n := by exact_mod_cast hpos n hn
    positivity
  rw [isEquivalent_iff_tendsto_one hne]
  have h1 : Tendsto (fun n : ℕ => 1 + ((w n : ℝ) / √n) ^ 4 / (12 * b ^ 2)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add ((h0.pow 4).div_const (12 * b ^ 2))
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1, h0.eventually_le_const
    (Real.sqrt_pos.2 (show 0 < 2 * b by positivity))] with n hn hc
  have h1 : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 : (0 : ℝ) < w n := by exact_mod_cast hpos n hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 h1
  have hs2 : (n : ℝ) = √n ^ 2 := (Real.sq_sqrt h1.le).symm
  have hn32 : (n : ℝ) ^ (3 / 2 : ℝ) = √n ^ 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h1.le]; norm_num
  rw [Pi.div_apply, slabLambda, ite_eq_left hc, hn32]
  generalize √(n : ℝ) = t at *
  rw [hs2]
  field_simp
  ring

/-- The thick range in Section 10. -/
theorem slab_thick (hb : 0 < b) (h0 : ∀ᶠ n : ℕ in atTop, √(2 * b) ≤ (w n : ℝ) / √n) :
    (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ) * slabLambda b (w n / √n)) ~[atTop]
      (fun n : ℕ => √2 / 3 * b ^ (3 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ)) := by
  refine EventuallyEq.isEquivalent ?_
  filter_upwards [h0] with n hn
  rw [slabLambda_of_ge hb hn]; ring

/-- The last remark of the slab claim. The proof compares `c`, `c / 2` and `c / 4`. -/
theorem slabLambda_not_power (hb : 0 < b) :
    ¬ ∃ K p : ℝ, ∀ c : ℝ, 0 < c → c ≤ √(2 * b) → slabLambda b c = K * c ^ p := by
  rintro ⟨K, p, h⟩
  set c := √(2 * b) with hc
  have hc0 : 0 < c := Real.sqrt_pos.2 (by positivity)
  have h1 := h c hc0 le_rfl
  have h2 := h (c / 2) (by positivity) (by linarith)
  have h4 := h (c / 4) (by positivity) (by linarith)
  rw [slabLambda, ite_eq_left (by linarith)] at h1 h2 h4
  have hp : c ^ p * (c / 4) ^ p = (c / 2) ^ p * (c / 2) ^ p := by
    rw [← Real.mul_rpow hc0.le (by positivity), ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1; ring
  have h5 : (b ^ 2 / (2 * c) + c ^ 3 / 24) * (b ^ 2 / (2 * (c / 4)) + (c / 4) ^ 3 / 24)
      = (b ^ 2 / (2 * (c / 2)) + (c / 2) ^ 3 / 24) ^ 2 := by
    rw [h1, h2, h4]
    linear_combination K ^ 2 * hp
  have h6 : (b ^ 2 / (2 * c) + c ^ 3 / 24) * (b ^ 2 / (2 * (c / 4)) + (c / 4) ^ 3 / 24)
      - (b ^ 2 / (2 * (c / 2)) + (c / 2) ^ 3 / 24) ^ 2
      = b ^ 2 / 2 * (1 / 24) * c ^ 2 * (4 + 1 / 64 - 1 / 2) := by
    field_simp
    ring
  have h7 : 0 < b ^ 2 / 2 * (1 / 24) * c ^ 2 * (4 + 1 / 64 - 1 / 2 : ℝ) := by positivity
  linarith

/-- The fact `R > 0` for the slab. -/
theorem radius_slab_pos (z : Fin 3 → ℝ) : 0 < radius ![1, 1, 0] z := by
  have hbdd : BddAbove ((fun x => l1Dist x z) '' Set.Icc 0 ![1, 1, 0]) := by
    refine (isCompact_Icc.image ?_).bddAbove
    unfold l1Dist
    fun_prop
  have h1 : l1Dist 0 z ≤ radius ![1, 1, 0] z :=
    le_csSup hbdd ⟨0, ⟨le_rfl, fun i => by fin_cases i <;> simp⟩, rfl⟩
  have h2 : l1Dist ![1, 1, 0] z ≤ radius ![1, 1, 0] z :=
    le_csSup hbdd ⟨_, ⟨fun i => by fin_cases i <;> simp, le_rfl⟩, rfl⟩
  simp only [l1Dist, Fin.sum_univ_three, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at h1 h2
  have h3 := abs_sub_abs_le_abs_sub (1 : ℝ) (z 0)
  have h4 : |0 - z 0| = |z 0| := by rw [zero_sub, abs_neg]
  rw [abs_one] at h3
  have h5 := abs_nonneg (0 - z 1)
  have h6 := abs_nonneg (0 - z 2)
  have h7 := abs_nonneg (1 - z 1)
  linarith

end

end SharpClassificationSavingProfilesUnrestricted
