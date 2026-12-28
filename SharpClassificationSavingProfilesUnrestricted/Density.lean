/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpClassificationSavingProfilesUnrestricted.Volume
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The layer density and the efficiency of single balls

Section 2 of the written proof. The limit functions `V = profileVolume α` and
`A = layerDensity α` are compared through the counts whose limits they are: `V` is the integral
of `A`, and `V / A` is strictly increasing. The second fact is obtained from the log-concavity of
the corner counts, which replaces the Brunn-Minkowski inequality. The last part derives the
properties of `savedMass` from it.
-/

@[expose] public section

namespace SharpClassificationSavingProfilesUnrestricted

open Filter Topology MeasureTheory Asymptotics
open scoped Classical ENNReal BoundedContinuousFunction

variable {d : ℕ}

/-! ### Slicing the counts in one coordinate -/

theorem sum_update_vertex (v : Vertex d) (a : Fin d) (x : ℕ) :
    ∑ i, Function.update v a x i = x + ∑ i ∈ Finset.univ.erase a, v i := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), Function.update_self]
  congr 1
  exact Finset.sum_congr rfl fun i hi => Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _

theorem sum_vertex (v : Vertex d) (a : Fin d) :
    ∑ i, v i = v a + ∑ i ∈ Finset.univ.erase a, v i :=
  (Finset.add_sum_erase _ _ (Finset.mem_univ a)).symm

theorem mem_box_update {N : Fin d → ℕ} {a : Fin d} {x : ℕ} {v : Vertex d} :
    v ∈ box (Function.update N a x) ↔ v a < x ∧ ∀ i, i ≠ a → v i < N i := by
  rw [mem_box]
  constructor
  · intro h
    exact ⟨by simpa using h a, fun i hi => by simpa [Function.update_of_ne hi] using h i⟩
  · rintro ⟨h1, h2⟩ i
    by_cases hi : i = a
    · subst hi; simpa using h1
    · simpa [Function.update_of_ne hi] using h2 i hi

/-- Slicing a ball by the value of coordinate `a`. -/
theorem ballCount_update (N : Fin d → ℕ) (a : Fin d) (m h : ℕ) :
    ballCount (Function.update N a m) h =
      ∑ t ∈ Finset.range m, if t ≤ h then lay N a (h - t) else 0 := by
  unfold ballCount
  rw [Finset.card_eq_sum_card_fiberwise (f := fun v => v a) (t := Finset.range m)]
  · refine Finset.sum_congr rfl fun t ht => ?_
    rw [Finset.mem_range] at ht
    split_ifs with hth
    · unfold lay ballCount
      refine Finset.card_bij' (fun v _ => Function.update v a 0) (fun v _ => Function.update v a t)
        ?_ ?_ ?_ ?_
      · intro v hv
        simp only [Finset.mem_filter, mem_box_update, sum_update_vertex, sum_vertex v a] at hv ⊢
        refine ⟨⟨by simp, fun i hi => ?_⟩, by omega⟩
        rw [Function.update_of_ne hi]; exact hv.1.1.2 i hi
      · intro v hv
        simp only [Finset.mem_filter, mem_box_update, sum_update_vertex, sum_vertex v a] at hv ⊢
        refine ⟨⟨⟨by simpa using ht, fun i hi => ?_⟩, by omega⟩, by simp⟩
        rw [Function.update_of_ne hi]; exact hv.1.2 i hi
      · intro v hv
        have : v a = t := (Finset.mem_filter.1 hv).2
        simp [← this]
      · intro v hv
        have : v a = 0 := by
          have := (mem_box_update.1 (Finset.mem_filter.1 hv).1).1; omega
        simp [← this]
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v hv hva
      rw [Finset.mem_filter, sum_vertex v a] at hv
      omega
  · intro v hv
    have := (Finset.mem_filter.1 (Finset.mem_coe.1 hv)).1
    exact Finset.mem_coe.2 (Finset.mem_range.2 (mem_box_update.1 this).1)

/-- Needed to drop the far end of a macroscopic side. -/
theorem ballCount_eq_ray {N : Fin d → ℕ} {a : Fin d} {h : ℕ} (hh : h < N a) :
    ballCount N h = ray N a h := by
  have h1 := ballCount_update N a (N a) h
  rw [Function.update_eq_self] at h1
  have h2 : ∑ t ∈ Finset.range (N a), (if t ≤ h then lay N a (h - t) else 0) =
      ∑ t ∈ Finset.range (h + 1), if t ≤ h then lay N a (h - t) else 0 := by
    refine (Finset.sum_subset (Finset.range_mono hh) fun t _ ht => ?_).symm
    rw [Finset.mem_range] at ht
    exact ite_eq_right (by omega)
  rw [h1, h2, ray, ← Finset.sum_range_reflect (lay N a) (h + 1)]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.mem_range] at ht
  rw [ite_eq_left (by omega)]
  congr 1

/-- The completion argument for layers in the proof of (3). -/
theorem layerCount_eq_lay {N : Fin d → ℕ} {a : Fin d} {h : ℕ} (hh : h < N a) :
    layerCount N h = lay N a h := by
  unfold layerCount lay ballCount
  refine Finset.card_bij' (fun v _ => Function.update v a 0)
    (fun v _ => Function.update v a (h - ∑ i, v i)) ?_ ?_ ?_ ?_
  · intro v hv
    rw [Finset.mem_filter, mem_box, sum_vertex v a] at hv
    rw [Finset.mem_filter, mem_box_update, sum_update_vertex]
    refine ⟨⟨by simp, fun i hi => ?_⟩, by omega⟩
    rw [Function.update_of_ne hi]; exact hv.1 i
  · intro v hv
    rw [Finset.mem_filter, mem_box_update, sum_vertex v a] at hv
    rw [Finset.mem_filter, mem_box, sum_update_vertex, sum_vertex v a]
    refine ⟨fun i => ?_, by omega⟩
    by_cases hi : i = a
    · subst hi; rw [Function.update_self]; omega
    · rw [Function.update_of_ne hi]; exact hv.1.2 i hi
  · intro v hv
    rw [Finset.mem_filter, sum_vertex v a] at hv
    simp only [sum_update_vertex, Function.update_idem]
    have : h - (0 + ∑ i ∈ Finset.univ.erase a, v i) = v a := by omega
    rw [this, Function.update_eq_self]
  · intro v hv
    have : v a = 0 := by
      have := (mem_box_update.1 (Finset.mem_filter.1 hv).1).1; omega
    simp [← this]

/-! ### Log-concavity of the counts -/

/-- Log-concavity of a function on the integers, in the form that is preserved by convolution. -/
def LogConc (f : ℤ → ℤ) : Prop :=
  ∀ x₁ x₂ y₁ y₂, x₁ ≤ x₂ → y₁ ≤ y₂ → f (x₁ - y₂) * f (x₂ - y₁) ≤ f (x₁ - y₁) * f (x₂ - y₂)

/-- The step that takes the place of the Brunn-Minkowski inequality. The proof symmetrizes a double
sum. -/
theorem LogConc.conv {f : ℤ → ℤ} (hf : LogConc f) (m : ℕ) :
    LogConc fun x => ∑ t ∈ Finset.range m, f (x - t) := by
  intro x₁ x₂ y₁ y₂ hx hy
  set I := Finset.Ico y₁ (y₂ + m) with hI
  set b : ℤ → ℤ → ℤ := fun u y => if y ≤ u ∧ u < y + m then 1 else 0 with hb
  have hconv : ∀ x y, y₁ ≤ y → y ≤ y₂ →
      ∑ t ∈ Finset.range m, f (x - y - t) = ∑ u ∈ I, f (x - u) * b u y := by
    intro x y h1 h2
    simp only [hb, mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    refine Finset.sum_bij' (fun t _ => y + (t : ℤ)) (fun u _ => (u - y).toNat) ?_ ?_ ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_range] at ht
      simp only [hI, Finset.mem_filter, Finset.mem_Ico]
      omega
    · intro u hu
      simp only [hI, Finset.mem_filter, Finset.mem_Ico] at hu
      simp only [Finset.mem_range]
      omega
    · intro t _; simp
    · intro u hu
      simp only [hI, Finset.mem_filter, Finset.mem_Ico] at hu
      omega
    · intro t _; congr 1; ring
  change (∑ t ∈ Finset.range m, f (x₁ - y₂ - t)) * (∑ t ∈ Finset.range m, f (x₂ - y₁ - t)) ≤
    (∑ t ∈ Finset.range m, f (x₁ - y₁ - t)) * (∑ t ∈ Finset.range m, f (x₂ - y₂ - t))
  rw [hconv _ _ hy le_rfl, hconv _ _ le_rfl hy, hconv _ _ le_rfl hy, hconv _ _ hy le_rfl]
  have key : 2 * ((∑ u ∈ I, f (x₁ - u) * b u y₁) * (∑ u ∈ I, f (x₂ - u) * b u y₂) -
      (∑ u ∈ I, f (x₁ - u) * b u y₂) * (∑ u ∈ I, f (x₂ - u) * b u y₁)) =
      ∑ u ∈ I, ∑ v ∈ I, (f (x₁ - u) * f (x₂ - v) - f (x₁ - v) * f (x₂ - u)) *
        (b u y₁ * b v y₂ - b u y₂ * b v y₁) := by
    have e1 : (∑ u ∈ I, f (x₁ - u) * b u y₁) * (∑ u ∈ I, f (x₂ - u) * b u y₂) -
        (∑ u ∈ I, f (x₁ - u) * b u y₂) * (∑ u ∈ I, f (x₂ - u) * b u y₁) =
        ∑ u ∈ I, ∑ v ∈ I, f (x₁ - u) * f (x₂ - v) * (b u y₁ * b v y₂ - b u y₂ * b v y₁) := by
      rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun v _ => by ring
    have e2 : ∑ u ∈ I, ∑ v ∈ I, f (x₁ - u) * f (x₂ - v) * (b u y₁ * b v y₂ - b u y₂ * b v y₁) =
        ∑ u ∈ I, ∑ v ∈ I, f (x₁ - v) * f (x₂ - u) * (b v y₁ * b u y₂ - b v y₂ * b u y₁) :=
      Finset.sum_comm
    rw [two_mul]
    nth_rewrite 2 [e1]
    rw [e2, e1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have hpos : 0 ≤ ∑ u ∈ I, ∑ v ∈ I, (f (x₁ - u) * f (x₂ - v) - f (x₁ - v) * f (x₂ - u)) *
      (b u y₁ * b v y₂ - b u y₂ * b v y₁) := by
    refine Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => ?_
    have hbb : ∀ u v : ℤ, u ≤ v → b u y₂ * b v y₁ ≤ b u y₁ * b v y₂ := by
      intro u v huv
      simp only [hb]
      split_ifs <;> omega
    rcases le_total u v with huv | huv
    · exact mul_nonneg (sub_nonneg.2 (hf x₁ x₂ u v hx huv)) (sub_nonneg.2 (hbb u v huv))
    · refine mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (hf x₁ x₂ v u hx huv)) ?_
      have := hbb v u huv
      linarith [mul_comm (b v y₂) (b u y₁), mul_comm (b v y₁) (b u y₂)]
  linarith

/-- The count of a corner ball as a function of an integer radius. -/
def ballInt (N : Fin d → ℕ) (x : ℤ) : ℤ := if x < 0 then 0 else ballCount N x.toNat

theorem ballInt_update (N : Fin d → ℕ) (a : Fin d) (m : ℕ) :
    ballInt (Function.update N a m) =
      fun x => ∑ t ∈ Finset.range m, ballInt (Function.update N a 1) (x - t) := by
  funext x
  unfold ballInt
  split_ifs with hx
  · refine (Finset.sum_eq_zero fun t _ => ite_eq_left ?_).symm
    omega
  · rw [ballCount_update, Nat.cast_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht : t ≤ x.toNat
    · rw [ite_eq_left ht, ite_eq_right (by omega), lay]
      congr 2
      omega
    · rw [ite_eq_right ht, ite_eq_left (by omega)]
      rfl

theorem logConc_ballInt (N : Fin d → ℕ) : LogConc (ballInt N) := by
  have key : ∀ S : Finset (Fin d), LogConc (ballInt fun i => if i ∈ S then N i else 1) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have h1 : ∀ x : ℤ, ballInt (fun i : Fin d => if i ∈ (∅ : Finset (Fin d)) then N i else 1) x
          = if x < 0 then 0 else 1 := by
        intro x
        unfold ballInt ballCount
        split_ifs with hx
        · rfl
        · norm_cast
          rw [Finset.card_eq_one]
          refine ⟨fun _ => 0, ?_⟩
          ext v
          simp only [Finset.mem_filter, mem_box, Finset.notMem_empty, ite_false,
            Finset.mem_singleton, Nat.lt_one_iff, funext_iff]
          refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
          simp [h]
      intro x₁ x₂ y₁ y₂ hx hy
      simp only [h1]
      split_ifs <;> omega
    | insert i S hi ih =>
      have h2 : (fun j => if j ∈ insert i S then N j else 1) =
          Function.update (fun j => if j ∈ S then N j else 1) i (N i) := by
        funext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj]
      have h3 : Function.update (fun j => if j ∈ S then N j else 1) i 1 =
          fun j => if j ∈ S then N j else 1 := by
        funext j
        by_cases hj : j = i
        · subst hj; simp [hi]
        · simp [Function.update_of_ne hj]
      rw [h2, ballInt_update, h3]
      exact ih.conv (N i)
  simpa using key Finset.univ

/-- Used in place of the concavity of `V ^ (1 / D)` in Section 2. -/
theorem ballCount_logConc (N : Fin d → ℕ) {p q : ℕ} (hpq : p ≤ q) (D : ℕ) :
    ballCount N p * ballCount N (q + D) ≤ ballCount N (p + D) * ballCount N q := by
  have h := logConc_ballInt N (p + D) (q + D) 0 D (by omega) (by omega)
  have e : ∀ m : ℕ, ballInt N (m : ℤ) = ballCount N m := fun m => by
    rw [ballInt, ite_eq_right (by omega), Int.toNat_natCast]
  have e1 : (p : ℤ) + D - D = (p : ℕ) := by ring
  have e2 : (q : ℤ) + D - 0 = ((q + D : ℕ) : ℤ) := by push_cast; ring
  have e3 : (p : ℤ) + D - 0 = ((p + D : ℕ) : ℤ) := by push_cast; ring
  have e4 : (q : ℤ) + D - D = (q : ℕ) := by ring
  rw [e1, e2, e3, e4, e, e, e, e] at h
  exact_mod_cast h

/-- The discrete form of the strict monotonicity of `V / A`. -/
theorem ray_mul_lay (N : Fin d → ℕ) (a : Fin d) {p q e : ℕ} (h : p + e < q) :
    ray N a p * lay N a q + ray N a e * lay N a p ≤ ray N a q * lay N a p := by
  obtain ⟨D, rfl⟩ : ∃ D, q = p + D := ⟨q - p, by omega⟩
  have h1 : ray N a (p + D) = ∑ u ∈ Finset.range D, lay N a u +
      ∑ u ∈ Finset.range (p + 1), lay N a (D + u) := by
    rw [ray, show p + D + 1 = D + (p + 1) by ring, Finset.sum_range_add]
  have h2 : ray N a e ≤ ∑ u ∈ Finset.range D, lay N a u :=
    Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  have h3 : ray N a p * lay N a (p + D) ≤
      (∑ u ∈ Finset.range (p + 1), lay N a (D + u)) * lay N a p := by
    rw [ray, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun u hu => ?_
    rw [add_comm D u]
    exact ballCount_logConc _ (by rw [Finset.mem_range] at hu; omega) D
  rw [h1, add_mul, add_comm]
  exact add_le_add (Nat.mul_le_mul_right _ h2) h3

/-- Used for the positivity of `V`. -/
theorem prod_le_ballCount (N : Fin d → ℕ) (h : ℕ) :
    ∏ i, min (h / d + 1) (N i) ≤ ballCount N h := by
  have h1 : (Fintype.piFinset fun i => Finset.range (min (h / d + 1) (N i))).card =
      ∏ i, min (h / d + 1) (N i) := by simp
  rw [← h1]
  refine Finset.card_le_card fun v hv => ?_
  simp only [Fintype.mem_piFinset, Finset.mem_range, lt_min_iff] at hv
  rw [Finset.mem_filter, mem_box]
  refine ⟨fun i => (hv i).2, ?_⟩
  calc ∑ i, v i ≤ ∑ _i : Fin d, h / d :=
        Finset.sum_le_sum fun i _ => Nat.lt_succ_iff.1 (hv i).1
    _ = d * (h / d) := by simp
    _ ≤ h := Nat.mul_div_le h d

/-! ### Limits of sums -/

section squeeze
variable {L : Filter ℕ} {T K : ℕ → ℝ} {e : ℕ → ℕ → ℕ}

theorem tendsto_floor_mul_div (hT : Tendsto T L atTop) {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun n => (⌊r * T n⌋₊ : ℝ) / T n) L (𝓝 r) :=
  (tendsto_nat_floor_mul_div_atTop hr).comp hT

/-- With `sum_limit_lower` this takes the place of the integral formula for `V` in Section 2. -/
theorem sum_limit_upper [L.NeBot] (hT : Tendsto T L atTop) (hK : ∀ᶠ n in L, 0 < K n)
    (he : ∀ n, Monotone (e n)) {p q Vp Vq Aq : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q)
    (hVp : Tendsto (fun n => ((∑ u ∈ Finset.range (⌊p * T n⌋₊ + 1), e n u : ℕ) : ℝ) /
      (T n * K n)) L (𝓝 Vp))
    (hVq : Tendsto (fun n => ((∑ u ∈ Finset.range (⌊q * T n⌋₊ + 1), e n u : ℕ) : ℝ) /
      (T n * K n)) L (𝓝 Vq))
    (hAq : Tendsto (fun n => (e n ⌊q * T n⌋₊ : ℝ) / K n) L (𝓝 Aq)) :
    Vq - Vp ≤ (q - p) * Aq := by
  refine le_of_tendsto_of_tendsto (hVq.sub hVp) (((tendsto_floor_mul_div hT (hp.trans hpq)).sub
    (tendsto_floor_mul_div hT hp)).mul hAq) ?_
  filter_upwards [hT.eventually_gt_atTop 0, hK] with n h1 h2
  have h3 : ⌊p * T n⌋₊ ≤ ⌊q * T n⌋₊ := Nat.floor_mono (by gcongr)
  rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ h3)]
  have h4 : ∑ u ∈ Finset.Ico (⌊p * T n⌋₊ + 1) (⌊q * T n⌋₊ + 1), e n u ≤
      (⌊q * T n⌋₊ - ⌊p * T n⌋₊) * e n ⌊q * T n⌋₊ := by
    refine (Finset.sum_le_card_nsmul _ _ (e n ⌊q * T n⌋₊) fun u hu => ?_).trans ?_
    · exact he n (by rw [Finset.mem_Ico] at hu; omega)
    · simp
  have h5 : ((∑ u ∈ Finset.Ico (⌊p * T n⌋₊ + 1) (⌊q * T n⌋₊ + 1), e n u : ℕ) : ℝ) ≤
      ((⌊q * T n⌋₊ : ℝ) - ⌊p * T n⌋₊) * e n ⌊q * T n⌋₊ := by
    rw [← Nat.cast_sub h3]; exact_mod_cast h4
  rw [← sub_div, ← sub_div, div_mul_div_comm]
  gcongr
  push_cast at h5 ⊢
  linarith

/-- With `sum_limit_upper` this takes the place of the integral formula for `V` in Section 2. -/
theorem sum_limit_lower [L.NeBot] (hT : Tendsto T L atTop) (hK : ∀ᶠ n in L, 0 < K n)
    (he : ∀ n, Monotone (e n)) {p q Vp Vq Ap : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q)
    (hVp : Tendsto (fun n => ((∑ u ∈ Finset.range (⌊p * T n⌋₊ + 1), e n u : ℕ) : ℝ) /
      (T n * K n)) L (𝓝 Vp))
    (hVq : Tendsto (fun n => ((∑ u ∈ Finset.range (⌊q * T n⌋₊ + 1), e n u : ℕ) : ℝ) /
      (T n * K n)) L (𝓝 Vq))
    (hAp : Tendsto (fun n => (e n ⌊p * T n⌋₊ : ℝ) / K n) L (𝓝 Ap)) :
    (q - p) * Ap ≤ Vq - Vp := by
  refine le_of_tendsto_of_tendsto (((tendsto_floor_mul_div hT (hp.trans hpq)).sub
    (tendsto_floor_mul_div hT hp)).mul hAp) (hVq.sub hVp) ?_
  filter_upwards [hT.eventually_gt_atTop 0, hK] with n h1 h2
  have h3 : ⌊p * T n⌋₊ ≤ ⌊q * T n⌋₊ := Nat.floor_mono (by gcongr)
  rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ h3)]
  have h4 : (⌊q * T n⌋₊ - ⌊p * T n⌋₊) * e n ⌊p * T n⌋₊ ≤
      ∑ u ∈ Finset.Ico (⌊p * T n⌋₊ + 1) (⌊q * T n⌋₊ + 1), e n u := by
    refine le_trans ?_ (Finset.card_nsmul_le_sum _ _ (e n ⌊p * T n⌋₊) fun u hu => ?_)
    · simp
    · exact he n (by rw [Finset.mem_Ico] at hu; omega)
  have h5 : ((⌊q * T n⌋₊ : ℝ) - ⌊p * T n⌋₊) * e n ⌊p * T n⌋₊ ≤
      ((∑ u ∈ Finset.Ico (⌊p * T n⌋₊ + 1) (⌊q * T n⌋₊ + 1), e n u : ℕ) : ℝ) := by
    rw [← Nat.cast_sub h3]; exact_mod_cast h4
  rw [← sub_div, ← sub_div, div_mul_div_comm]
  gcongr
  push_cast at h5 ⊢
  linarith

end squeeze

/-! ### Counts at the first scale -/

section ratios
variable {L : Filter ℕ} {N : ℕ → Fin d → ℕ} {s : ℕ → Vertex d} {a z : Fin d → ℝ} {M : ℕ → ℝ}
  {α : Fin d → ℝ≥0∞} {T : ℕ → ℝ}

theorem prod_min_update {T : ℝ} (hT : 1 ≤ T) (N : Fin d → ℕ) (i : Fin d) :
    ∏ j, min T (Function.update N i 1 j : ℝ) = ∏ j ∈ Finset.univ.erase i, min T (N j : ℝ) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self, Nat.cast_one,
    min_eq_right hT, one_mul]
  exact Finset.prod_congr rfl fun j hj => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

theorem ratio_update {ℓ : ℕ → Fin d → ℕ} (hT : Tendsto T L atTop)
    (hr : ∀ i, Tendsto (fun n => ENNReal.ofReal ((ℓ n i : ℝ) / T n)) L (𝓝 (α i))) (i : Fin d) :
    ∀ j, Tendsto (fun n => ENNReal.ofReal ((Function.update (ℓ n) i 1 j : ℝ) / T n)) L
      (𝓝 (Function.update α i 0 j)) := by
  intro j
  by_cases hj : j = i
  · subst hj
    simp only [Function.update_self, Nat.cast_one]
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (hT.const_div_atTop 1)
  · simp only [Function.update_of_ne hj]
    exact hr j

/-- Used for the strict monotonicity of the limit functions. -/
theorem profileVolume_pos [L.NeBot] {ℓ : ℕ → Fin d → ℕ} (hT : Tendsto T L atTop)
    (hℓ : ∀ᶠ n in L, ∀ i, 0 < ℓ n i)
    (hr : ∀ i, Tendsto (fun n => ENNReal.ofReal ((ℓ n i : ℝ) / T n)) L (𝓝 (α i)))
    {r : ℝ} (h0 : 0 < r) : 0 < profileVolume α r := by
  have hlim := ballCount_tendsto hT hℓ hr (tendsto_floor_mul_div hT h0.le) (Or.inl h0)
  set c : ℝ := min 1 (r / (d + 1)) with hc
  have hc0 : 0 < c := lt_min one_pos (by positivity)
  refine lt_of_lt_of_le (pow_pos hc0 d) (ge_of_tendsto hlim ?_)
  filter_upwards [hT.eventually_gt_atTop 0, hℓ] with n h1 h2
  have hm : ∀ i, 0 < min (T n) (ℓ n i : ℝ) := fun i => lt_min h1 (by exact_mod_cast h2 i)
  rw [le_div_iff₀ (Finset.prod_pos fun i _ => hm i)]
  have h3 : c ^ d * ∏ i, min (T n) (ℓ n i : ℝ) = ∏ i, c * min (T n) (ℓ n i : ℝ) := by
    rw [Finset.prod_mul_distrib]; simp
  rw [h3]
  refine le_trans (Finset.prod_le_prod₀ (fun i _ => (mul_pos hc0 (hm i)).le) fun i _ => ?_)
    (show ∏ i, min (((⌊r * T n⌋₊ / d : ℕ) : ℝ) + 1) (ℓ n i : ℝ) ≤ ballCount (ℓ n) ⌊r * T n⌋₊ by
      exact_mod_cast prod_le_ballCount (ℓ n) ⌊r * T n⌋₊)
  refine le_min ?_ ((mul_le_of_le_one_left (hm i).le (min_le_left _ _)).trans (min_le_right _ _))
  have hd : 0 < d := i.pos
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h4 : c * min (T n) (ℓ n i : ℝ) ≤ r * T n / (d + 1) := by
    calc _ ≤ r / (d + 1) * T n :=
          mul_le_mul (min_le_right _ _) (min_le_left _ _) (hm i).le (by positivity)
      _ = _ := by ring
  have h5 : r * T n < ⌊r * T n⌋₊ + 1 := Nat.lt_floor_add_one _
  have h6 : (⌊r * T n⌋₊ + 1 : ℕ) ≤ d * (⌊r * T n⌋₊ / d + 1) := by
    have := Nat.lt_mul_div_succ ⌊r * T n⌋₊ hd
    simpa using this
  have h7 : ((⌊r * T n⌋₊ : ℝ) + 1) ≤ d * (((⌊r * T n⌋₊ / d : ℕ) : ℝ) + 1) := by exact_mod_cast h6
  have h8 : r * T n / (d + 1) ≤ r * T n / d := by gcongr; linarith
  have h9 : r * T n / d ≤ ((⌊r * T n⌋₊ / d : ℕ) : ℝ) + 1 := by
    rw [div_le_iff₀' hd']; linarith
  linarith

theorem profileVolume_mono_of_limit [L.NeBot] {ℓ : ℕ → Fin d → ℕ} (hT : Tendsto T L atTop)
    (hℓ : ∀ᶠ n in L, ∀ i, 0 < ℓ n i)
    (hr : ∀ i, Tendsto (fun n => ENNReal.ofReal ((ℓ n i : ℝ) / T n)) L (𝓝 (α i)))
    {r r' : ℝ} (h0 : 0 < r) (h : r ≤ r') : profileVolume α r ≤ profileVolume α r' := by
  refine le_of_tendsto_of_tendsto
    (ballCount_tendsto hT hℓ hr (tendsto_floor_mul_div hT h0.le) (Or.inl h0))
    (ballCount_tendsto hT hℓ hr (tendsto_floor_mul_div hT (h0.le.trans h))
      (Or.inl (h0.trans_le h))) ?_
  filter_upwards [hT.eventually_gt_atTop 0] with n h1
  gcongr
  exact ballCount_mono _ (Nat.floor_mono (by gcongr))

/-- The passage from layers to balls in the limits (3). -/
theorem ray_limit {ℓ : ℕ → Fin d → ℕ} (hT : Tendsto T L atTop) (hℓ : ∀ᶠ n in L, ∀ i, 0 < ℓ n i)
    (hr : ∀ i, Tendsto (fun n => ENNReal.ofReal ((ℓ n i : ℝ) / T n)) L (𝓝 (α i)))
    {i : Fin d} (hi : α i = ⊤) {h : ℕ → ℕ} {r : ℝ} (h0 : 0 ≤ r)
    (hh : Tendsto (fun n => (h n : ℝ) / T n) L (𝓝 r)) :
    Tendsto (fun n => (ray (ℓ n) i (h n) : ℝ) /
      (T n * ∏ j, min (T n) (Function.update (ℓ n) i 1 j : ℝ))) L (𝓝 (profileVolume α r)) := by
  refine (ballCount_tendsto hT hℓ hr hh (Or.inr ⟨i, hi ▸ ENNReal.zero_lt_top⟩)).congr' ?_
  have h1 := hr i
  rw [hi] at h1
  filter_upwards [hT.eventually_ge_atTop 1, hh.eventually_lt_const (lt_add_one r),
    h1.eventually_const_lt (ENNReal.ofReal_lt_top (r := r + 1))] with n h2 h3 h4
  have hT0 : 0 < T n := by linarith
  have h5 := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by linarith)).1 h4
  have h6 : (h n : ℝ) < ℓ n i := (div_lt_div_iff_of_pos_right hT0).1 (h3.trans h5)
  have h7 : T n ≤ ℓ n i := by
    rw [lt_div_iff₀ hT0] at h5; nlinarith
  rw [ballCount_eq_ray (a := i) (by exact_mod_cast h6), prod_min_update h2,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), min_eq_left h7]

/-- Everything about the limit functions that follows from two infinite ratios. The density is
the volume function with the ratio of side `i` set to zero. -/
theorem density_facts [L.NeBot] {ℓ : ℕ → Fin d → ℕ} (hT : Tendsto T L atTop)
    (hℓ : ∀ᶠ n in L, ∀ i, 0 < ℓ n i)
    (hr : ∀ i, Tendsto (fun n => ENNReal.ofReal ((ℓ n i : ℝ) / T n)) L (𝓝 (α i)))
    {i j : Fin d} (hi : α i = ⊤) (hj : α j = ⊤) (hij : j ≠ i) :
    NiceDensity α ∧ Set.EqOn (layerDensity α) (profileVolume (Function.update α i 0))
      (Set.Ici 0) := by
  -- the three volume functions and the counts they are limits of
  set A := profileVolume (Function.update α i 0) with hA
  set B := profileVolume (Function.update (Function.update α i 0) j 0) with hB
  set ℓ' : ℕ → Fin d → ℕ := fun n => Function.update (ℓ n) i 1 with hℓ'
  set ℓ'' : ℕ → Fin d → ℕ := fun n => Function.update (ℓ' n) j 1 with hℓ''
  have hpos : ∀ (m : ℕ → Fin d → ℕ) (k : Fin d), (∀ᶠ n in L, ∀ i, 0 < m n i) →
      ∀ᶠ n in L, ∀ i, 0 < Function.update (m n) k 1 i := by
    intro m k hm
    filter_upwards [hm] with n hn i
    by_cases h : i = k
    · subst h; simp
    · simpa [Function.update_of_ne h] using hn i
  have hr' := ratio_update hT hr i
  have hr'' := ratio_update (ℓ := ℓ') hT hr' j
  have hp' := hpos ℓ i hℓ
  have hp'' := hpos ℓ' j hp'
  have hj' : Function.update α i 0 j = ⊤ := by rw [Function.update_of_ne hij, hj]
  set K : ℕ → ℝ := fun n => ∏ k, min (T n) (ℓ' n k : ℝ) with hK
  set K' : ℕ → ℝ := fun n => ∏ k, min (T n) (ℓ'' n k : ℝ) with hK'
  have hK0 : ∀ᶠ n in L, 0 < K n := by
    filter_upwards [hp', hT.eventually_gt_atTop 0] with n h1 h2
    exact Finset.prod_pos fun k _ => lt_min h2 (by exact_mod_cast h1 k)
  have hK0' : ∀ᶠ n in L, 0 < K' n := by
    filter_upwards [hp'', hT.eventually_gt_atTop 0] with n h1 h2
    exact Finset.prod_pos fun k _ => lt_min h2 (by exact_mod_cast h1 k)
  have limV : ∀ (h : ℕ → ℕ) (r : ℝ), 0 ≤ r → Tendsto (fun n => (h n : ℝ) / T n) L (𝓝 r) →
      Tendsto (fun n => (ray (ℓ n) i (h n) : ℝ) / (T n * K n)) L (𝓝 (profileVolume α r)) :=
    fun h r h0 hh => ray_limit hT hℓ hr hi h0 hh
  have limA : ∀ (h : ℕ → ℕ) (r : ℝ), 0 ≤ r → Tendsto (fun n => (h n : ℝ) / T n) L (𝓝 r) →
      Tendsto (fun n => (lay (ℓ n) i (h n) : ℝ) / K n) L (𝓝 (A r)) :=
    fun h r _ hh => ballCount_tendsto hT hp' hr' hh (Or.inr ⟨j, hj' ▸ ENNReal.zero_lt_top⟩)
  have limA' : ∀ (h : ℕ → ℕ) (r : ℝ), 0 ≤ r → Tendsto (fun n => (h n : ℝ) / T n) L (𝓝 r) →
      Tendsto (fun n => (ray (ℓ' n) j (h n) : ℝ) / (T n * K' n)) L (𝓝 (A r)) :=
    fun h r h0 hh => ray_limit hT hp' hr' hj' h0 hh
  have limB : ∀ (h : ℕ → ℕ) (r : ℝ), 0 < r → Tendsto (fun n => (h n : ℝ) / T n) L (𝓝 r) →
      Tendsto (fun n => (lay (ℓ' n) j (h n) : ℝ) / K' n) L (𝓝 (B r)) :=
    fun h r h0 hh => ballCount_tendsto hT hp'' hr'' hh (Or.inl h0)
  have fl : ∀ r : ℝ, 0 ≤ r → Tendsto (fun n => (⌊r * T n⌋₊ : ℝ) / T n) L (𝓝 r) :=
    fun r hr => tendsto_floor_mul_div hT hr
  -- first-order comparisons
  have upA : ∀ p q : ℝ, 0 ≤ p → p ≤ q → 0 < q → A q - A p ≤ (q - p) * B q :=
    fun p q h1 h2 h3 => sum_limit_upper hT hK0' (fun n => lay_mono _ _) h1 h2
      (limA' _ p h1 (fl p h1)) (limA' _ q h3.le (fl q h3.le)) (limB _ q h3 (fl q h3.le))
  have loA : ∀ p q : ℝ, 0 < p → p ≤ q → (q - p) * B p ≤ A q - A p :=
    fun p q h1 h2 => sum_limit_lower hT hK0' (fun n => lay_mono _ _) h1.le h2
      (limA' _ p h1.le (fl p h1.le)) (limA' _ q (h1.le.trans h2) (fl q (h1.le.trans h2)))
      (limB _ p h1 (fl p h1.le))
  have upV : ∀ p q : ℝ, 0 ≤ p → p ≤ q →
      profileVolume α q - profileVolume α p ≤ (q - p) * A q :=
    fun p q h1 h2 => sum_limit_upper hT hK0 (fun n => lay_mono _ _) h1 h2
      (limV _ p h1 (fl p h1)) (limV _ q (h1.trans h2) (fl q (h1.trans h2)))
      (limA _ q (h1.trans h2) (fl q (h1.trans h2)))
  have loV : ∀ p q : ℝ, 0 ≤ p → p ≤ q →
      (q - p) * A p ≤ profileVolume α q - profileVolume α p :=
    fun p q h1 h2 => sum_limit_lower hT hK0 (fun n => lay_mono _ _) h1 h2
      (limV _ p h1 (fl p h1)) (limV _ q (h1.trans h2) (fl q (h1.trans h2)))
      (limA _ p h1 (fl p h1))
  have B0 : ∀ r : ℝ, 0 < r → 0 < B r := fun r h => profileVolume_pos hT hp'' hr'' h
  have Bmono : ∀ p q : ℝ, 0 < p → p ≤ q → B p ≤ B q := fun p q h1 h2 =>
    profileVolume_mono_of_limit hT hp'' hr'' h1 h2
  -- values at zero
  have lay0 : ∀ (m : Fin d → ℕ) (k : Fin d), (∀ i, 0 < m i) → lay m k 0 = 1 := by
    intro m k hm
    unfold lay ballCount
    rw [Finset.card_eq_one]
    refine ⟨fun _ => 0, ?_⟩
    ext v
    simp only [Finset.mem_filter, mem_box_update, Finset.mem_singleton, funext_iff,
      nonpos_iff_eq_zero, Finset.sum_eq_zero_iff, Finset.mem_univ, true_imp_iff]
    exact ⟨fun h => h.2, fun h => ⟨⟨by simp [h], fun i _ => by simp [h, hm]⟩, h⟩⟩
  have zero0 : Tendsto (fun n => ((0 : ℕ) : ℝ) / T n) L (𝓝 0) := by simp
  have hTK' : Tendsto (fun n => T n * K' n) L atTop := by
    refine tendsto_atTop_mono' L ?_ hT
    filter_upwards [hp'', hT.eventually_ge_atTop 1] with n h1 h2
    refine le_mul_of_one_le_right (by linarith) (Finset.one_le_prod₀ fun k _ => le_min h2 ?_)
    exact_mod_cast h1 k
  have hTK : Tendsto (fun n => T n * K n) L atTop := by
    refine tendsto_atTop_mono' L ?_ hT
    filter_upwards [hp', hT.eventually_ge_atTop 1] with n h1 h2
    refine le_mul_of_one_le_right (by linarith) (Finset.one_le_prod₀ fun k _ => le_min h2 ?_)
    exact_mod_cast h1 k
  have A00 : A 0 = 0 := by
    refine tendsto_nhds_unique (limA' (fun _ => 0) 0 le_rfl zero0) ?_
    refine (hTK'.const_div_atTop 1).congr' ?_
    filter_upwards [hp'] with n hn
    rw [show ray (ℓ' n) j 0 = 1 by rw [ray, Finset.sum_range_one, lay0 _ _ hn], Nat.cast_one]
  have V00 : profileVolume α 0 = 0 := by
    refine tendsto_nhds_unique (limV (fun _ => 0) 0 le_rfl zero0) ?_
    refine (hTK.const_div_atTop 1).congr' ?_
    filter_upwards [hℓ] with n hn
    rw [show ray (ℓ n) i 0 = 1 by rw [ray, Finset.sum_range_one, lay0 _ _ hn], Nat.cast_one]
  -- monotonicity and continuity of the density
  have Alt : ∀ p q : ℝ, 0 < p → p < q → A p < A q := fun p q h1 h2 => by
    have := loA p q h1 h2.le
    have := mul_pos (sub_pos.2 h2) (B0 p h1)
    linarith
  have A0le : ∀ r : ℝ, 0 ≤ r → 0 ≤ A r := fun r _ => by
    rw [hA]; unfold profileVolume; positivity
  have Asm : StrictMonoOn A (Set.Ici 0) := by
    intro p hp q hq hpq
    rcases (Set.mem_Ici.1 hp).eq_or_lt with h | h
    · rw [← h, A00]
      have hq0 : 0 < q := h ▸ hpq
      exact (A0le (q / 2) (by linarith)).trans_lt (Alt (q / 2) q (by linarith) (by linarith))
    · exact Alt p q h hpq
  have Aabs : ∀ R : ℝ, 0 < R → ∀ p ∈ Set.Icc 0 R, ∀ q ∈ Set.Icc 0 R,
      |A p - A q| ≤ B R * |p - q| := by
    intro R hR p hp q hq
    wlog hpq : p ≤ q generalizing p q with H
    · rw [abs_sub_comm, abs_sub_comm p]
      exact H q hq p hp (le_of_not_ge hpq)
    rcases hq.1.eq_or_lt with h | h
    · have : p = q := le_antisymm hpq (h ▸ hp.1)
      simp [this]
    · rw [abs_sub_comm, abs_sub_comm p, abs_of_nonneg (sub_nonneg.2 hpq),
        abs_of_nonneg (sub_nonneg.2 (Asm.monotoneOn hp.1 hq.1 hpq))]
      refine (upA p q hp.1 hpq h).trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (Bmono q R h hq.2) (sub_nonneg.2 hpq)
  have Acont : ContinuousOn A (Set.Ici 0) := by
    intro p hp
    have hp0 : 0 ≤ p := hp
    have h1 : Tendsto (fun q => B (p + 1) * |q - p|) (𝓝[Set.Ici 0] p) (𝓝 0) := by
      have : Continuous fun q : ℝ => B (p + 1) * |q - p| := by fun_prop
      simpa using (this.tendsto p).mono_left nhdsWithin_le_nhds
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ =>
      dist_nonneg) ?_ h1)
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_add_one p))] with q h2 h3
    rw [Real.dist_eq]
    exact Aabs (p + 1) (by linarith) q ⟨h2, h3.le⟩ p ⟨hp0, by linarith⟩
  have Aunb : Tendsto A atTop atTop := by
    refine tendsto_atTop_mono' _ (f₁ := fun r : ℝ => (r - 1) * B 1) ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with r hr1
      have := loA 1 r one_pos hr1
      linarith [A0le 1 zero_le_one]
    · exact (tendsto_atTop_add_const_right _ (-1) tendsto_id).atTop_mul_const (B0 1 one_pos)
  -- the derivative
  have hder : ∀ r : ℝ, 0 ≤ r → HasDerivWithinAt (profileVolume α) (A r) (Set.Ici 0) r := by
    intro r hr0
    rw [hasDerivWithinAt_iff_isLittleO, isLittleO_iff]
    intro c hc
    have h1 := Metric.tendsto_nhdsWithin_nhds.1 (Acont r hr0) c hc
    obtain ⟨δ, hδ, h1⟩ := h1
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds r hδ)] with y hy hyδ
    have h2 : |A y - A r| < c := h1 hy hyδ
    rw [smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    rw [abs_lt] at h2
    rcases le_total r y with h | h
    · have h3 := upV r y hr0 h
      have h4 := loV r y hr0 h
      have h5 : 0 ≤ y - r := sub_nonneg.2 h
      rw [abs_of_nonneg h5, abs_of_nonneg (by linarith)]
      nlinarith
    · have h3 := upV y r hy h
      have h4 := loV y r hy h
      have h5 : 0 ≤ r - y := sub_nonneg.2 h
      rw [abs_sub_comm y r, abs_of_nonneg h5, abs_of_nonneg (by linarith)]
      nlinarith
  have hEq : Set.EqOn (layerDensity α) A (Set.Ici 0) := fun r hr0 =>
    (hder r hr0).derivWithin (uniqueDiffOn_Ici 0 r hr0)
  refine ⟨⟨fun r h => (hEq h).symm ▸ hder r h, Acont.congr hEq, Asm.congr hEq.symm,
    (hEq (Set.mem_Ici.2 le_rfl)).trans A00, Aunb.congr' ?_, V00, fun r h => ?_, ?_⟩, hEq⟩
  · filter_upwards [eventually_ge_atTop 0] with r h
    exact (hEq h).symm
  · rw [hEq h]
    have := upV 0 r le_rfl h
    rw [V00] at this
    linarith
  · -- the ratio
    intro r r' h0 h
    rw [hEq (show (0 : ℝ) ≤ r' by linarith), hEq h0.le]
    set δ := (r' - r) / 2 with hδ
    have hδ0 : 0 < δ := by linarith
    have hVδ : 0 < profileVolume α δ := profileVolume_pos hT hℓ hr hδ0
    have hAr : 0 < A r := profileVolume_pos hT hp' hr' h0
    have key : profileVolume α r * A r' + profileVolume α δ * A r ≤ profileVolume α r' * A r := by
      refine le_of_tendsto_of_tendsto
        (((limV _ r h0.le (fl r h0.le)).mul (limA _ r' (by linarith) (fl r' (by linarith)))).add
          ((limV _ δ hδ0.le (fl δ hδ0.le)).mul (limA _ r h0.le (fl r h0.le))))
        ((limV _ r' (by linarith) (fl r' (by linarith))).mul (limA _ r h0.le (fl r h0.le))) ?_
      filter_upwards [hK0, hT.eventually_gt_atTop 0, hT.eventually_ge_atTop (1 / δ)]
        with n h1 h2 h3
      have h4 : 1 ≤ δ * T n := by rwa [div_le_iff₀' hδ0] at h3
      have h5 : ⌊r * T n⌋₊ + ⌊δ * T n⌋₊ < ⌊r' * T n⌋₊ := by
        have e1 := Nat.floor_le (show 0 ≤ r * T n by positivity)
        have e2 := Nat.floor_le (show 0 ≤ δ * T n by positivity)
        have e3 := Nat.lt_floor_add_one (r' * T n)
        have e4 : r' * T n = r * T n + δ * T n + δ * T n := by rw [hδ]; ring
        have e5 : ((⌊r * T n⌋₊ + ⌊δ * T n⌋₊ : ℕ) : ℝ) < (⌊r' * T n⌋₊ : ℕ) := by
          push_cast; linarith
        exact_mod_cast e5
      have h6 := ray_mul_lay (ℓ n) i h5
      have h7 : (ray (ℓ n) i ⌊r * T n⌋₊ : ℝ) * lay (ℓ n) i ⌊r' * T n⌋₊ +
          ray (ℓ n) i ⌊δ * T n⌋₊ * lay (ℓ n) i ⌊r * T n⌋₊ ≤
          ray (ℓ n) i ⌊r' * T n⌋₊ * lay (ℓ n) i ⌊r * T n⌋₊ := by exact_mod_cast h6
      rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, ← add_div]
      gcongr
    have := mul_pos hVδ hAr
    linarith

/-- In the setting of the theorems the volume function and its density have all the properties
collected in `NiceDensity`. -/
theorem niceDensity_of_ratios [L.NeBot] (hr : RatiosAlong L N M α) (hL : L ≤ atTop)
    (hQ : ScaledBoxes N s a z) (hM : Tendsto M atTop atTop)
    (hs : (fun n : ℕ => (n : ℝ) * M n) =o[atTop] fun n => ((box (N n)).card : ℝ)) :
    NiceDensity α := by
  obtain ⟨i, hi⟩ := hQ.macroscopic
  obtain ⟨j, hj, hjt⟩ := ratio_second hr hL hQ hM hs hi
  have hℓ : ∀ᶠ n in L, ∀ i, 0 < N n i :=
    ((eventually_ge_atTop 1).mono fun n hn => hQ.side_pos n hn).filter_mono hL
  exact (density_facts ((scale_tendsto hQ hM hs).mono_left hL) hℓ hr
    (ratio_macroscopic hr hL hQ hM hs hi) hjt hj).1

/-- The limits (3) for a macroscopic coordinate. -/
theorem countLimits_of_ratios [L.NeBot] (hr : RatiosAlong L N M α) (hL : L ≤ atTop)
    (hQ : ScaledBoxes N s a z) (hM : Tendsto M atTop atTop)
    (hs : (fun n : ℕ => (n : ℝ) * M n) =o[atTop] fun n => ((box (N n)).card : ℝ))
    {i : Fin d} (hi : 0 < a i) : CountLimits L N M α i := by
  obtain ⟨j, hj, hjt⟩ := ratio_second hr hL hQ hM hs hi
  have hit := ratio_macroscopic hr hL hQ hM hs hi
  have hℓ : ∀ᶠ n in L, ∀ i, 0 < N n i :=
    ((eventually_ge_atTop 1).mono fun n hn => hQ.side_pos n hn).filter_mono hL
  have hT := (scale_tendsto hQ hM hs).mono_left hL
  have hEq := (density_facts hT hℓ hr hit hjt hj).2
  -- the budget scale is the product of the cut-off sides other than side `i`
  have hMeq : ∀ᶠ n in L, ∏ k, min (firstScale (N n) (M n)) (Function.update (N n) i 1 k : ℝ)
      = M n := by
    filter_upwards [(scale_volume hQ hM hs).filter_mono hL,
      ratio_eventually_ge hr hL hQ hM hs hit zero_le_one] with n h1 h2
    have h3 := h1.2
    rw [boxVolume, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      min_eq_left (by simpa using h2)] at h3
    rw [prod_min_update h1.1]
    exact mul_left_cancel₀ (by linarith [h1.1]) h3
  have hpos : ∀ᶠ n in L, ∀ k, 0 < Function.update (N n) i 1 k := by
    filter_upwards [hℓ] with n hn k
    by_cases h : k = i
    · subst h; simp
    · simpa [Function.update_of_ne h] using hn k
  constructor
  · intro h r h0 hh
    rw [hEq h0]
    refine (ballCount_tendsto hT hpos (ratio_update hT hr i) hh
      (Or.inr ⟨j, by rw [Function.update_of_ne hj, hjt]; exact ENNReal.zero_lt_top⟩)).congr' ?_
    filter_upwards [hMeq] with n hn
    rw [hn]; rfl
  · intro h r h0 hh
    refine (ray_limit hT hℓ hr hit h0 hh).congr' ?_
    filter_upwards [hMeq] with n hn
    rw [hn]

end ratios

/-! ### The function `savedMass` -/

/-- Used for the continuity of the limit functions. -/
theorem continuousOn_of_strictMonoOn_surjOn {f : ℝ → ℝ} (hf : StrictMonoOn f (Set.Ici 0))
    (hs : Set.SurjOn f (Set.Ici 0) (Set.Ici 0)) (hm : Set.MapsTo f (Set.Ici 0) (Set.Ici 0)) :
    ContinuousOn f (Set.Ici 0) := by
  intro x hx
  refine tendsto_order.2 ⟨fun u hu => ?_, fun u hu => ?_⟩
  · rcases lt_or_ge u 0 with h | h
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact h.trans_le (hm hy)
    · obtain ⟨y0, h1, h2⟩ := hs (Set.mem_Ici.2 h)
      have h3 : y0 < x := (hf.lt_iff_lt h1 hx).1 (h2 ▸ hu)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h3)]
        with y hy hy2
      exact h2 ▸ hf h1 hy hy2
  · obtain ⟨y0, h1, h2⟩ := hs (Set.mem_Ici.2 ((hm hx).trans hu.le))
    have h3 : x < y0 := (hf.lt_iff_lt hx h1).1 (h2 ▸ hu)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h3)]
      with y hy hy2
    exact h2 ▸ hf hy h1 hy2

namespace NiceDensity
variable {α : Fin d → ℝ≥0∞} (hD : NiceDensity α)
include hD

theorem density_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ layerDensity α r := by
  rw [← hD.zero]; exact hD.strictMono.monotoneOn Set.self_mem_Ici hr hr

theorem density_pos {r : ℝ} (hr : 0 < r) : 0 < layerDensity α r := by
  rw [← hD.zero]; exact hD.strictMono Set.self_mem_Ici hr.le hr

theorem bijOn : Set.BijOn (layerDensity α) (Set.Ici 0) (Set.Ici 0) := by
  refine ⟨fun r hr => hD.density_nonneg hr, hD.strictMono.injOn, fun b hb => ?_⟩
  obtain ⟨R, h1, h2⟩ := ((eventually_ge_atTop 0).and (hD.unbounded.eventually_ge_atTop b)).exists
  obtain ⟨r, h3, h4⟩ := intermediate_value_Icc h1 (hD.cont.mono Set.Icc_subset_Ici_self)
    ⟨hD.zero.le.trans hb, h2⟩
  exact ⟨r, h3.1, h4⟩

theorem volume_continuousOn : ContinuousOn (profileVolume α) (Set.Ici 0) := fun r hr =>
  (hD.deriv r hr).continuousWithinAt

theorem volume_strictMonoOn : StrictMonoOn (profileVolume α) (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) hD.volume_continuousOn fun r hr => ?_
  rw [interior_Ici, Set.mem_Ioi] at hr
  rw [((hD.deriv r hr.le).hasDerivAt (Ici_mem_nhds hr)).deriv]
  exact hD.density_pos hr

theorem volume_pos {r : ℝ} (hr : 0 < r) : 0 < profileVolume α r := by
  rw [← hD.vol_zero]; exact hD.volume_strictMonoOn Set.self_mem_Ici hr.le hr

theorem volume_unbounded : Tendsto (profileVolume α) atTop atTop := by
  have h1 : 0 < profileVolume α 1 / layerDensity α 1 :=
    div_pos (hD.volume_pos one_pos) (hD.density_pos one_pos)
  refine tendsto_atTop_mono' _ ?_ (hD.unbounded.const_mul_atTop h1)
  filter_upwards [eventually_gt_atTop 1] with r hr
  rw [div_mul_eq_mul_div, div_le_iff₀ (hD.density_pos one_pos)]
  exact (hD.ratio 1 r one_pos hr).le

theorem layerInverse_density {r : ℝ} (hr : 0 ≤ r) : layerInverse α (layerDensity α r) = r :=
  hD.strictMono.injOn.leftInvOn_invFunOn hr

theorem savedMass_apply {r : ℝ} (hr : 0 ≤ r) (q : ℕ) :
    savedMass α q (2 ^ q * layerDensity α r) = 2 ^ q * profileVolume α r := by
  rw [savedMass, mul_div_cancel_left₀ _ (by positivity), hD.layerInverse_density hr]

/-- Used to write a cost as a radius in the facts on `savedMass`. -/
theorem exists_radius {b : ℝ} (hb : 0 ≤ b) (q : ℕ) :
    ∃ r, 0 ≤ r ∧ 2 ^ q * layerDensity α r = b ∧ savedMass α q b = 2 ^ q * profileVolume α r := by
  obtain ⟨r, h1, h2⟩ := hD.bijOn.surjOn (show b / 2 ^ q ∈ Set.Ici 0 by
    exact div_nonneg hb (by positivity))
  have h3 : 2 ^ q * layerDensity α r = b := by rw [h2]; field_simp
  exact ⟨r, h1, h3, by rw [← h3, hD.savedMass_apply h1]⟩

theorem savedMass_zero (q : ℕ) : savedMass α q 0 = 0 := by
  have := hD.savedMass_apply le_rfl q
  rwa [hD.zero, hD.vol_zero, mul_zero] at this

theorem savedMass_strictMonoOn (q : ℕ) : StrictMonoOn (savedMass α q) (Set.Ici 0) := by
  intro b hb b' hb' hlt
  obtain ⟨r, h1, h2, h3⟩ := hD.exists_radius hb q
  obtain ⟨r', h1', h2', h3'⟩ := hD.exists_radius hb' q
  rw [h3, h3']
  have h4 : layerDensity α r < layerDensity α r' := by
    rw [← h2, ← h2'] at hlt
    exact lt_of_mul_lt_mul_left hlt (by positivity)
  exact mul_lt_mul_of_pos_left
    (hD.volume_strictMonoOn h1 h1' ((hD.strictMono.lt_iff_lt h1 h1').1 h4)) (by positivity)

theorem savedMass_nonneg (q : ℕ) {b : ℝ} (hb : 0 ≤ b) : 0 ≤ savedMass α q b := by
  rw [← hD.savedMass_zero q]
  exact (hD.savedMass_strictMonoOn q).monotoneOn Set.self_mem_Ici hb hb

theorem savedMass_pos (q : ℕ) {b : ℝ} (hb : 0 < b) : 0 < savedMass α q b := by
  rw [← hD.savedMass_zero q]
  exact hD.savedMass_strictMonoOn q Set.self_mem_Ici hb.le hb

theorem savedMass_surjOn (q : ℕ) : Set.SurjOn (savedMass α q) (Set.Ici 0) (Set.Ici 0) := by
  intro v hv
  obtain ⟨R, h1, h2⟩ := ((eventually_ge_atTop 0).and
    (hD.volume_unbounded.eventually_ge_atTop (v / 2 ^ q))).exists
  obtain ⟨r, h3, h4⟩ := intermediate_value_Icc h1
    (hD.volume_continuousOn.mono Set.Icc_subset_Ici_self)
    ⟨hD.vol_zero.le.trans (div_nonneg hv (by positivity)), h2⟩
  refine ⟨2 ^ q * layerDensity α r, mul_nonneg (by positivity) (hD.density_nonneg h3.1), ?_⟩
  rw [hD.savedMass_apply h3.1, h4]
  field_simp

theorem savedMass_continuousOn (q : ℕ) : ContinuousOn (savedMass α q) (Set.Ici 0) :=
  continuousOn_of_strictMonoOn_surjOn (hD.savedMass_strictMonoOn q) (hD.savedMass_surjOn q)
    fun _ hb => hD.savedMass_nonneg q hb

/-- The efficiency comparison (4) of the written proof. -/
theorem savedMass_lt_mul {q : ℕ} {b B : ℝ} (hb : 0 < b) (hB : b ≤ B) (h : b < B ∨ 0 < q) :
    savedMass α q b * B < b * savedMass α 0 B := by
  obtain ⟨r, h1, h2, h3⟩ := hD.exists_radius hb.le q
  obtain ⟨R, h1', h2', h3'⟩ := hD.exists_radius (hb.le.trans hB) 0
  rw [pow_zero, one_mul] at h2' h3'
  have hq : (1 : ℝ) ≤ 2 ^ q := one_le_pow₀ one_le_two
  have hA : 0 < layerDensity α r := by
    rcases h1.eq_or_lt with h0 | h0
    · rw [← h0, hD.zero, mul_zero] at h2; exact absurd h2 hb.ne
    · exact hD.density_pos h0
  have hr0 : 0 < r := by
    rcases h1.eq_or_lt with h0 | h0
    · rw [← h0, hD.zero] at hA; exact absurd hA (lt_irrefl _)
    · exact h0
  have hlt : layerDensity α r < layerDensity α R := by
    rw [h2']
    rcases h with h | h
    · nlinarith
    · have : (1 : ℝ) < 2 ^ q := one_lt_pow₀ one_lt_two h.ne'
      nlinarith
  have hrR : r < R := (hD.strictMono.lt_iff_lt h1 h1').1 hlt
  have := hD.ratio r R hr0 hrR
  rw [h3, h3', ← h2, ← h2', mul_assoc, mul_assoc, mul_comm (layerDensity α r)]
  exact mul_lt_mul_of_pos_left this (by positivity)

theorem savedMass_le_mul {q : ℕ} {b B : ℝ} (hb : 0 < b) (hB : b ≤ B) :
    savedMass α q b * B ≤ b * savedMass α 0 B := by
  by_cases h : b < B ∨ 0 < q
  · exact (hD.savedMass_lt_mul hb hB h).le
  · push Not at h
    have h1 : b = B := le_antisymm hB h.1
    have h2 : q = 0 := by omega
    rw [h1, h2, mul_comm]

theorem savedMass_small {ε : ℝ} (hε : 0 < ε) :
    ∃ b0 > 0, ∀ b, 0 ≤ b → b ≤ b0 → savedMass α 0 b ≤ ε * b := by
  refine ⟨layerDensity α ε, hD.density_pos hε, fun b hb hb0 => ?_⟩
  obtain ⟨r, h1, h2, h3⟩ := hD.exists_radius hb 0
  rw [pow_zero, one_mul] at h2 h3
  have h4 : r ≤ ε := (hD.strictMono.le_iff_le h1 (Set.mem_Ici.2 hε.le)).1 (h2 ▸ hb0)
  rw [h3, ← h2]
  exact (hD.vol_le r h1).trans (mul_le_mul_of_nonneg_right h4 (hD.density_nonneg h1))

end NiceDensity

/-- **The layer density.** If the ratios `N n i / T_n` tend to `α i`, then at least two `α i` are
infinite, `V` has derivative `A` on `[0, ∞)`, which at `0` is a right derivative, and `A` is a
continuous strictly increasing bijection of `[0, ∞)` onto itself. -/
theorem layer_density_bijection {d : ℕ} (hd : 2 ≤ d) (N : ℕ → Fin d → ℕ)
    (s : ℕ → Vertex d) (a z : Fin d → ℝ) (hQ : ScaledBoxes N s a z)
    (g : ℕ → ℕ → ℕ) (M : ℕ → ℝ) (F : ℝ → ℝ) (hB : BudgetLimit N g M F)
    (α : Fin d → ℝ≥0∞) (hα : SideRatios N M α) :
    (∃ i j, i ≠ j ∧ α i = ⊤ ∧ α j = ⊤) ∧
    (∀ r : ℝ, 0 ≤ r →
      HasDerivWithinAt (profileVolume α) (layerDensity α r) (Set.Ici 0) r) ∧
    ContinuousOn (layerDensity α) (Set.Ici 0) ∧
    StrictMonoOn (layerDensity α) (Set.Ici 0) ∧
    Set.BijOn (layerDensity α) (Set.Ici 0) (Set.Ici 0) := by
  have _ := hd
  obtain ⟨i, hi⟩ := hQ.macroscopic
  obtain ⟨j, hj, hjt⟩ := ratio_second hα le_rfl hQ hB.scale_tendsto hB.scale_small hi
  have hD := niceDensity_of_ratios hα le_rfl hQ hB.scale_tendsto hB.scale_small
  exact ⟨⟨i, j, hj.symm, ratio_macroscopic hα le_rfl hQ hB.scale_tendsto hB.scale_small hi, hjt⟩,
    hD.deriv, hD.cont, hD.strictMono, hD.bijOn⟩

end SharpClassificationSavingProfilesUnrestricted
