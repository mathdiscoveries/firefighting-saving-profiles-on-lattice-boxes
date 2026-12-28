/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpClassificationSavingProfilesUnrestricted.Elementary
public import SharpClassificationSavingProfilesUnrestricted.Main
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Witnesses and tests

The witnesses use the cubes `P_n × P_n × P_n` with the fire starting at a corner, the budget scale
`M n = n` and one firefighter per turn, and the fire escapes when nothing is defended. The witness
for the slab has thickness `⌊√n⌋`. The other theorems test the definitions and predicates in `Defs`
with statements that hold and statements that fail.
-/

@[expose] public section

namespace SharpClassificationSavingProfilesUnrestricted.Sanity

open Filter Topology MeasureTheory Asymptotics
open scoped Classical ENNReal BoundedContinuousFunction

/-! ## The cube -/

/-- The cube with side `n` in dimension three. -/
def cube (n : ℕ) : Fin 3 → ℕ := fun _ => n

/-- Defend nothing. -/
def idle (d : ℕ) : Strategy d := fun _ => ∅

theorem mem_box {d : ℕ} {N : Fin d → ℕ} {v : Vertex d} : v ∈ box N ↔ ∀ i, v i < N i := by
  simp [box]

theorem card_box {d : ℕ} (N : Fin d → ℕ) : (box N).card = ∏ i, N i := by
  simp [box]

theorem card_cube (n : ℕ) : (box (cube n)).card = n ^ 3 := by
  simp [card_box, cube]

theorem idle_legal {d : ℕ} (N : Fin d → ℕ) (s : Vertex d) (g : ℕ → ℕ) :
    IsLegal N s g (idle d) := by
  constructor <;> simp [idle]

theorem defended_idle {d : ℕ} (t : ℕ) : defended (idle d) t = ∅ := by
  ext v
  simp [defended, idle]

/-- With no defenses, a fire from the corner `0` reaches every vertex of coordinate sum at most `t`
in `t` spreads. -/
theorem mem_burning_idle {d : ℕ} (N : Fin d → ℕ) (t : ℕ) :
    ∀ v ∈ box N, ∑ i, v i ≤ t → v ∈ burning N 0 (idle d) t := by
  induction t with
  | zero =>
    intro v _ hv
    have : v = 0 := by
      funext i
      have := Finset.single_le_sum (f := v) (fun i _ => Nat.zero_le _) (Finset.mem_univ i)
      simp only [Pi.zero_apply]; omega
    simp [burning, this]
  | succ t ih =>
    intro v hv hs
    rcases Nat.lt_or_ge t (∑ i, v i) with h | h
    · obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
        by_contra hc
        push Not at hc
        simp [hc] at h
      have hsum : ∑ j, Function.update v i (v i - 1) j + 1 = ∑ j, v j := by
        rw [Finset.sum_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase,
          ← Finset.add_sum_erase _ v (Finset.mem_univ i)]
        omega
      have hmem : Function.update v i (v i - 1) ∈ box N := by
        rw [mem_box] at hv ⊢
        intro j
        by_cases hj : j = i
        · subst hj; have := hv j; simp; omega
        · simpa [hj] using hv j
      simp only [burning, Finset.mem_union, Finset.mem_filter, defended_idle]
      refine Or.inr ⟨hv, by simp, _, ih _ hmem (by omega), i, Or.inl (by simp; omega), ?_⟩
      intro j hj
      simp [hj]
    · exact Finset.mem_union_left _ (ih v hv h)

theorem card_burning_idle_cube {n m : ℕ} (h : m < n) :
    (m + 1) ^ 3 ≤ (burning (cube n) 0 (idle 3) (3 * m)).card := by
  have : (box (cube (m + 1))).card = (m + 1) ^ 3 := card_cube _
  rw [← this]
  apply Finset.card_le_card
  intro v hv
  rw [mem_box] at hv
  apply mem_burning_idle
  · rw [mem_box]; intro i; have := hv i; simp only [cube] at *; omega
  · have h0 := hv 0; have h1 := hv 1; have h2 := hv 2
    simp only [cube, Fin.sum_univ_three] at *; omega

theorem firstScale_isLeast_cube {n : ℕ} (hn : 1 ≤ n) :
    IsLeast {t : ℝ | 1 ≤ t ∧ boxVolume (cube n) t / t = n} (√n) := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.2 h1
  have hsq : √(n : ℝ) * √n = n := Real.mul_self_sqrt (by linarith)
  have hle : √(n : ℝ) ≤ n := by nlinarith
  refine ⟨⟨hs, ?_⟩, ?_⟩
  · simp only [boxVolume, cube, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      min_eq_left hle]
    field_simp
    nlinarith
  · rintro t ⟨ht, hV⟩
    by_contra hlt
    push Not at hlt
    have htn : t ≤ n := by linarith
    simp only [boxVolume, cube, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      min_eq_left htn] at hV
    have : t * t = n := by
      have ht0 : t ≠ 0 := by linarith
      field_simp at hV
      nlinarith
    nlinarith

theorem firstScale_cube {n : ℕ} (hn : 1 ≤ n) : firstScale (cube n) n = √n :=
  (firstScale_isLeast_cube hn).csInf_eq

theorem cube_scaled : ScaledBoxes cube (fun _ => 0) 1 0 where
  side_pos n hn i := hn
  side_tendsto i := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (n : ℝ) ≠ 0 := by positivity
    simp [cube, this]
  macroscopic := ⟨0, by simp⟩
  ignition_mem n hn := by rw [mem_box]; intro i; exact hn
  ignition_tendsto i := by simp

theorem cube_square_small :
    (fun n : ℕ => (n : ℝ) ^ 2) =o[atTop] fun n => ((box (cube n)).card : ℝ) := by
  simp only [card_cube, Nat.cast_pow]
  exact (isLittleO_pow_pow_atTop_of_lt (𝕜 := ℝ) (by norm_num : 2 < 3)).comp_tendsto
    tendsto_natCast_atTop_atTop

theorem cube_budget :
    BudgetLimit cube (fun _ _ => 1) (fun n => (n : ℝ)) (fun r => r) where
  scale_pos n hn := by positivity
  scale_tendsto := tendsto_natCast_atTop_atTop
  scale_small := by simpa [sq] using cube_square_small
  supply_tendsto u hu := supply_one u hu
  limit_continuous := continuousOn_id
  limit_monotone := monotoneOn_id
  limit_zero := rfl

theorem cube_ratios : SideRatios cube (fun n => (n : ℝ)) (fun _ => ⊤) := by
  intro i
  have h : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  refine (ENNReal.tendsto_ofReal_atTop.comp h).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp only [Function.comp_apply]
  rw [firstScale_cube hn]
  simp [cube, Real.div_sqrt]

theorem cube_escaping : Escaping cube (fun _ => 0) (fun n => (n : ℝ)) (fun _ => idle 3) := by
  refine ⟨fun n => 3 * ⌊(n : ℝ) ^ (3 / 4 : ℝ)⌋₊, ?_, ?_⟩
  · have h : (fun n : ℕ => (n : ℝ) ^ (3 / 4 : ℝ)) =o[atTop] fun n : ℕ => (n : ℝ) := by
      have h1 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 4) : ℝ)) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
      refine (isLittleO_iff_tendsto' ?_).2 (h1.congr' ?_)
      · filter_upwards [eventually_ge_atTop 1] with n hn h0
        exact absurd h0 (by positivity)
      · filter_upwards [eventually_ge_atTop 1] with n hn
        have h0 : (0 : ℝ) < n := by positivity
        rw [← Real.rpow_sub_one h0.ne']
        norm_num
    refine IsBigO.trans_isLittleO ?_ h
    refine IsBigO.of_bound 3 (Eventually.of_forall fun n => ?_)
    have h0 : (0 : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) := by positivity
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg h0]
    push_cast
    linarith [Nat.floor_le h0]
  · have h : Tendsto (fun n : ℕ => (n : ℝ) ^ (3 / 4 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    refine tendsto_atTop_mono' _ ?_ h
    filter_upwards [eventually_ge_atTop 2] with n hn
    have h2 : (1 : ℝ) < n := by exact_mod_cast hn
    have h0 : (0 : ℝ) < n := by linarith
    have hlt : ⌊(n : ℝ) ^ (3 / 4 : ℝ)⌋₊ < n := by
      rw [Nat.floor_lt (by positivity)]
      simpa using Real.rpow_lt_rpow_of_exponent_lt h2 (by norm_num : (3 / 4 : ℝ) < 1)
    have hc : (((⌊(n : ℝ) ^ (3 / 4 : ℝ)⌋₊ + 1) ^ 3 : ℕ) : ℝ) ≤
        ((burning (cube n) 0 (idle 3) (3 * ⌊(n : ℝ) ^ (3 / 4 : ℝ)⌋₊)).card : ℝ) := by
      exact_mod_cast card_burning_idle_cube hlt
    rw [firstScale_cube (by omega), le_div_iff₀ (by positivity)]
    refine le_trans ?_ hc
    have hf := (Nat.lt_floor_add_one ((n : ℝ) ^ (3 / 4 : ℝ))).le
    calc (n : ℝ) ^ (3 / 4 : ℝ) * (√n * n) = ((n : ℝ) ^ (3 / 4 : ℝ)) ^ 3 := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h0.le]
          nth_rw 3 [← Real.rpow_one (n : ℝ)]
          rw [← Real.rpow_add h0, ← Real.rpow_add h0]
          norm_num
      _ ≤ _ := by
          push_cast
          exact pow_le_pow_left₀ (by positivity) hf 3


/-! ## Witnesses: every hypothesis of each theorem holds together -/

theorem first_scale_and_ratio_subsequence_nonvacuous :
    ∃ (d : ℕ), ∃ (_ : 2 ≤ d), ∃ (N : ℕ → Fin d → ℕ), ∃ (s : ℕ → Vertex d),
      ∃ (a : Fin d → ℝ), ∃ (z : Fin d → ℝ), ∃ (_ : ScaledBoxes N s a z),
      ∃ (g : ℕ → ℕ → ℕ), ∃ (M : ℕ → ℝ), ∃ (F : ℝ → ℝ), ∃ (_ : BudgetLimit N g M F), True :=
  ⟨3, by norm_num, cube, fun _ => 0, 1, 0, cube_scaled, fun _ _ => 1, fun n => n, fun r => r,
    cube_budget, trivial⟩

theorem layer_density_bijection_nonvacuous :
    ∃ (d : ℕ), ∃ (_ : 2 ≤ d), ∃ (N : ℕ → Fin d → ℕ), ∃ (s : ℕ → Vertex d),
      ∃ (a : Fin d → ℝ), ∃ (z : Fin d → ℝ), ∃ (_ : ScaledBoxes N s a z),
      ∃ (g : ℕ → ℕ → ℕ), ∃ (M : ℕ → ℝ), ∃ (F : ℝ → ℝ), ∃ (_ : BudgetLimit N g M F),
      ∃ (α : Fin d → ℝ≥0∞), ∃ (_ : SideRatios N M α), True :=
  ⟨3, by norm_num, cube, fun _ => 0, 1, 0, cube_scaled, fun _ _ => 1, fun n => n, fun r => r,
    cube_budget, fun _ => ⊤, cube_ratios, trivial⟩

theorem saving_profile_classification_nonvacuous :
    ∃ (d : ℕ), ∃ (_ : 2 ≤ d), ∃ (N : ℕ → Fin d → ℕ), ∃ (s : ℕ → Vertex d),
      ∃ (a : Fin d → ℝ), ∃ (z : Fin d → ℝ), ∃ (_ : ScaledBoxes N s a z),
      ∃ (g : ℕ → ℕ → ℕ), ∃ (M : ℕ → ℝ), ∃ (F : ℝ → ℝ), ∃ (_ : BudgetLimit N g M F),
      ∃ (α : Fin d → ℝ≥0∞), ∃ (_ : SideRatios N M α),
      ∃ (_ : ∃ σ : ℕ → Strategy d, LegalSequence N s g σ ∧ Escaping N s M σ), True :=
  ⟨3, by norm_num, cube, fun _ => 0, 1, 0, cube_scaled, fun _ _ => 1, fun n => n, fun r => r,
    cube_budget, fun _ => ⊤, cube_ratios,
    ⟨fun _ => idle 3, fun _ _ => idle_legal _ _ _, cube_escaping⟩, trivial⟩

theorem constant_strength_escape_and_optimum_nonvacuous :
    ∃ (d : ℕ), ∃ (_ : 3 ≤ d), ∃ (N : ℕ → Fin d → ℕ), ∃ (s : ℕ → Vertex d),
      ∃ (a : Fin d → ℝ), ∃ (z : Fin d → ℝ), ∃ (_ : ScaledBoxes N s a z),
      ∃ (_ : ∀ i, Tendsto (fun n => N n i) atTop atTop),
      ∃ (_ : (fun n : ℕ => (n : ℝ) ^ 2) =o[atTop] fun n => ((box (N n)).card : ℝ)),
      ∃ (f : ℕ), ∃ (_ : f ≤ (freeCoordinates N s).card),
      ∃ (k : ℕ), ∃ (_ : 1 ≤ k), ∃ (_ : k ≤ d + f - 2), True :=
  ⟨3, le_rfl, cube, fun _ => 0, 1, 0, cube_scaled, fun _ => tendsto_id, cube_square_small,
    0, Nat.zero_le _, 1, le_rfl, by norm_num, trivial⟩

theorem exact_next_strengths_nonvacuous :
    ∃ (d : ℕ), ∃ (_ : 2 ≤ d), ∃ (N : ℕ → Fin d → ℕ), ∃ (s : ℕ → Vertex d),
      ∃ (_ : ∀ n, 1 ≤ n → s n ∈ box (N n)),
      ∃ (_ : ∀ i, Tendsto (fun n => N n i) atTop atTop),
      ∃ (_ : ∀ i ∉ freeCoordinates N s, ∀ n, 1 ≤ n → s n i = 0 ∨ s n i = N n i - 1), True :=
  ⟨3, by norm_num, cube, fun _ => 0, cube_scaled.ignition_mem,
    fun _ => tendsto_id, fun _ _ _ _ => Or.inl rfl, trivial⟩

theorem slab_crossover_nonvacuous :
    ∃ (w : ℕ → ℕ), ∃ (s : ℕ → Vertex 3), ∃ (z : Fin 3 → ℝ),
      ∃ (_ : ∀ n, 1 ≤ n → 0 < w n), ∃ (_ : Tendsto w atTop atTop),
      ∃ (_ : (fun n => (w n : ℝ)) =o[atTop] fun n : ℕ => (n : ℝ)),
      ∃ (_ : ∀ n, 1 ≤ n → s n ∈ box ![n, n, w n]),
      ∃ (_ : ∀ i, Tendsto (fun n : ℕ => (s n i : ℝ) / n) atTop (𝓝 (z i))), True := by
  have hs : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨Nat.sqrt, fun _ => 0, 0, fun n hn => Nat.sqrt_pos.2 hn, ?_, ?_, ?_, ?_, trivial⟩
  · refine tendsto_atTop_atTop.2 fun b => ⟨b * b, fun n hn => Nat.le_sqrt.2 hn⟩
  · have h1 : (fun n : ℕ => √(n : ℝ)) =o[atTop] fun n : ℕ => (n : ℝ) := by
      refine (isLittleO_iff_tendsto' ?_).2 (hs.inv_tendsto_atTop.congr' ?_)
      · filter_upwards [eventually_ge_atTop 1] with n hn h0
        exact absurd h0 (by positivity)
      · filter_upwards with n
        simp [Real.sqrt_div_self]
    refine IsBigO.trans_isLittleO (IsBigO.of_bound 1 (Eventually.of_forall fun n => ?_)) h1
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
    exact Real.nat_sqrt_le_real_sqrt
  · intro n hn
    have : 0 < Nat.sqrt n := Nat.sqrt_pos.2 hn
    rw [mem_box, Fin.forall_fin_succ, Fin.forall_fin_two]
    exact ⟨hn, hn, this⟩
  · intro i
    simp

theorem saving_profiles_on_boxes_nonvacuous :
    ∃ (d : ℕ), ∃ (_ : 2 ≤ d), ∃ (N : ℕ → Fin d → ℕ), ∃ (s : ℕ → Vertex d),
      ∃ (a : Fin d → ℝ), ∃ (z : Fin d → ℝ), ∃ (_ : ScaledBoxes N s a z), True :=
  ⟨3, by norm_num, cube, fun _ => 0, 1, 0, cube_scaled, trivial⟩

/-! ## Tests of the process -/

theorem box_holds : (![1, 0] : Vertex 2) ∈ box ![2, 1] := by
  rw [mem_box, Fin.forall_fin_two]; simp

theorem box_fails : ¬ (![2, 0] : Vertex 2) ∈ box ![2, 1] := by
  rw [mem_box, Fin.forall_fin_two]; simp

theorem adj_holds : Adj (![1, 0] : Vertex 2) ![1, 1] :=
  ⟨1, Or.inl rfl, fun j hj => by fin_cases j <;> simp_all⟩

/-- A diagonal step changes two coordinates. -/
theorem adj_fails : ¬ Adj (![0, 0] : Vertex 2) ![1, 1] := by
  rintro ⟨i, -, h⟩
  fin_cases i
  · simpa using h 1 (by simp)
  · simpa using h 0 (by simp)

/-- The path with two vertices. -/
def path2 : Fin 1 → ℕ := fun _ => 2

/-- Defend the vertex `1` of the path on turn `0`, and nothing later. -/
def guard : Strategy 1 := fun t => if t = 0 then {fun _ => 1} else ∅

theorem defended_holds : (fun _ => 1 : Vertex 1) ∈ defended guard 3 := by
  simp only [defended, Finset.mem_biUnion, Finset.mem_range]
  exact ⟨0, by omega, by simp [guard]⟩

theorem defended_fails : ¬ (0 : Vertex 1) ∈ defended guard 3 := by
  simp only [defended, Finset.mem_biUnion, Finset.mem_range]
  rintro ⟨t, -, h⟩
  by_cases ht : t = 0
  · simp only [guard, ht, ite_true, Finset.mem_singleton] at h
    exact absurd (congrFun h 0) (by simp)
  · simp [guard, ht] at h

theorem mem_defended_guard (t : ℕ) : (fun _ => 1 : Vertex 1) ∈ defended guard t := by
  simp only [defended, Finset.mem_biUnion, Finset.mem_range]
  exact ⟨0, by omega, by simp [guard]⟩

/-- The defended vertex stops the fire at the ignition. -/
theorem burning_guard (t : ℕ) : burning path2 0 guard t = {0} := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [burning, ih]
    ext v
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter]
    refine ⟨?_, Or.inl⟩
    rintro (h | ⟨hv, hd, -⟩)
    · exact h
    · have h2 := mem_box.1 hv 0
      simp only [path2] at h2
      rcases (by omega : v 0 = 0 ∨ v 0 = 1) with h | h
      · funext i; rw [Subsingleton.elim i 0]; simpa using h
      · refine absurd ?_ hd
        have : v = fun _ => 1 := by funext i; rw [Subsingleton.elim i 0]; exact h
        rw [this]
        exact mem_defended_guard t

/-- Without defenses the neighbour of the ignition burns after one spread. -/
theorem burning_holds : (fun _ => 1 : Vertex 1) ∈ burning path2 0 (idle 1) 1 :=
  mem_burning_idle _ 1 _ (mem_box.2 fun _ => by simp [path2]) (by simp)

theorem burning_fails : ¬ (fun _ => 1 : Vertex 1) ∈ burning path2 0 guard 5 := by
  rw [burning_guard, Finset.mem_singleton]
  intro h
  exact absurd (congrFun h 0) (by simp)

theorem isLegal_holds : IsLegal path2 0 (fun _ => 1) guard where
  card_le t := by by_cases h : t = 0 <;> simp [guard, h]
  subset_box t := by
    by_cases h : t = 0
    · intro v hv
      simp only [guard, h, ite_true, Finset.mem_singleton] at hv
      rw [mem_box, hv]; intro i; simp [path2]
    · simp [guard, h]
  unburnt t v hv := by
    rw [burning_guard, Finset.mem_singleton]
    rintro rfl
    by_cases h : t = 0
    · simp only [guard, h, ite_true, Finset.mem_singleton] at hv
      exact absurd (congrFun hv 0) (by simp)
    · simp [guard, h] at hv
  undefended t t' h v hv := by
    have ht : t ≠ 0 := by omega
    simp [guard, ht] at hv

/-- The ignition cannot be defended. -/
theorem isLegal_fails :
    ¬ IsLegal path2 0 (fun _ => 1) (fun t => if t = 0 then {0} else ∅) :=
  fun h => h.unburnt 0 0 (by simp) (by simp [burning])

/-- A plan that needs capacity left over from an earlier turn is not legal. -/
theorem isLegal_fails_expired : ¬ IsLegal path2 0 (fun t => if t = 0 then 1 else 0)
    (fun t => if t = 1 then {fun _ => 1} else ∅) :=
  fun h => absurd (h.card_le 1) (by simp)

theorem saved_guard : saved path2 0 guard = {fun _ => 1} := by
  ext v
  simp only [saved, Finset.mem_filter, burning_guard, Finset.mem_singleton, mem_box, path2]
  constructor
  · rintro ⟨h, h'⟩
    have h2 := h 0
    funext i
    rw [Subsingleton.elim i 0]
    by_contra hc
    exact h' 0 (by funext j; rw [Subsingleton.elim j 0]; simp only [Pi.zero_apply]; omega)
  · rintro rfl
    exact ⟨fun _ => by norm_num, fun _ h => absurd (congrFun h 0) (by simp)⟩

theorem saved_holds : (fun _ => 1 : Vertex 1) ∈ saved path2 0 guard := by simp [saved_guard]

theorem saved_fails : ¬ (fun _ => 1 : Vertex 1) ∈ saved path2 0 (idle 1) :=
  fun h => (Finset.mem_filter.1 h).2 1 burning_holds

theorem ignition_mem_burning {d : ℕ} (N : Fin d → ℕ) (s : Vertex d) (σ : Strategy d) (t : ℕ) :
    s ∈ burning N s σ t := by
  induction t with
  | zero => simp [burning]
  | succ t ih => exact Finset.mem_union_left _ ih

theorem saved_path2_le (σ : Strategy 1) : (saved path2 0 σ).card ≤ 1 := by
  have hs : saved path2 0 σ ⊆ (box path2).erase 0 := by
    intro v hv
    rw [saved, Finset.mem_filter] at hv
    exact Finset.mem_erase.2 ⟨fun h => hv.2 0 (h ▸ ignition_mem_burning _ _ _ _), hv.1⟩
  refine (Finset.card_le_card hs).trans ?_
  rw [Finset.card_erase_of_mem (mem_box.2 fun _ => by simp [path2]), card_box]
  simp [path2]

/-- One firefighter saves the other vertex of the path. -/
theorem maxSaved_holds : maxSaved path2 0 (fun _ => 1) = 1 := by
  refine IsGreatest.csSup_eq ⟨⟨guard, isLegal_holds, by simp [saved_guard]⟩, ?_⟩
  rintro m ⟨σ, -, rfl⟩
  exact saved_path2_le σ

/-- With no firefighters the other vertex burns. -/
theorem maxSaved_fails : maxSaved path2 0 (fun _ => 0) ≠ 1 := by
  have : maxSaved path2 0 (fun _ => 0) = 0 := by
    refine IsGreatest.csSup_eq ⟨⟨idle 1, idle_legal _ _ _, ?_⟩, ?_⟩
    · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro v hv
      rw [saved, Finset.mem_filter] at hv
      exact hv.2 _ (mem_burning_idle _ _ v hv.1 le_rfl)
    · rintro m ⟨σ, hσ, rfl⟩
      have hσ' : σ = idle 1 := by
        funext t
        exact Finset.card_eq_zero.1 (Nat.le_zero.1 (hσ.card_le t))
      subst hσ'
      rw [Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro v hv
      rw [saved, Finset.mem_filter] at hv
      exact hv.2 _ (mem_burning_idle _ _ v hv.1 le_rfl)
  rw [this]
  norm_num

theorem layerCount_holds : layerCount ![2, 2] 1 = 2 := by decide

theorem layerCount_fails : layerCount ![2, 2] 2 ≠ 2 := by decide

theorem ballCount_holds : ballCount ![2, 2] 1 = 3 := by decide

theorem ballCount_fails : ballCount ![2, 2] 1 ≠ 2 := by decide

theorem firstLayer_holds : firstLayer ![2, 2] 2 = 1 := by
  refine IsLeast.csInf_eq ⟨by simp [layerCount_holds], fun h hh => ?_⟩
  by_contra hc
  have h0 : h = 0 := by omega
  subst h0
  have h1 : layerCount ![2, 2] 0 = 1 := by decide
  rw [Set.mem_ofPred_eq, h1] at hh
  norm_num at hh

theorem firstLayer_fails : firstLayer ![2, 2] 2 ≠ 0 := by
  rw [firstLayer_holds]; norm_num

/-! ## Tests of the scales and of the limit functions -/

theorem l1Dist_holds : l1Dist ![1, 2] ![0, 4] = 3 := by
  rw [l1Dist, Fin.sum_univ_two]
  change |(1 : ℝ) - 0| + |(2 : ℝ) - 4| = 3
  rw [abs_of_pos (by norm_num), abs_of_neg (by norm_num)]
  norm_num

theorem l1Dist_fails : l1Dist ![1, 2] ![0, 4] ≠ 1 := by
  rw [l1Dist_holds]; norm_num

/-- A side shorter than `t` counts with its own length. -/
theorem boxVolume_holds : boxVolume ![3, 1] 2 = 2 := by
  simp only [boxVolume, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

theorem boxVolume_fails : boxVolume ![3, 1] 2 ≠ 4 := by
  rw [boxVolume_holds]; norm_num

/-- For the cube of side `4` and `M = 4`, both `2` and `16` solve `V(t) / t = M`. The first scale
is the smaller one. -/
theorem firstScale_holds : firstScale (cube 4) 4 = 2 := by
  have h := firstScale_cube (n := 4) (by norm_num)
  have h2 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  simpa [h2] using h

theorem firstScale_fails : firstScale (cube 4) 4 ≠ 16 := by
  rw [firstScale_holds]; norm_num

theorem radius_holds : radius (1 : Fin 3 → ℝ) 0 = 3 := by
  refine IsGreatest.csSup_eq ⟨⟨1, by simp, by simp [l1Dist]⟩, ?_⟩
  rintro _ ⟨x, ⟨h0, h1⟩, rfl⟩
  have h (i) : |x i - (0 : Fin 3 → ℝ) i| ≤ 1 := by
    have := h0 i; have := h1 i
    simp only [Pi.zero_apply, Pi.one_apply] at *
    rw [abs_le]; constructor <;> linarith
  calc l1Dist x 0 ≤ ∑ _i : Fin 3, (1 : ℝ) := Finset.sum_le_sum fun i _ => h i
    _ = 3 := by simp

theorem radius_fails : radius (1 : Fin 3 → ℝ) 0 ≠ 1 := by
  rw [radius_holds]; norm_num

theorem interiorCount_holds : interiorCount ![1, 1, 0] ![1 / 2, 1, 0] = 1 := by
  rw [interiorCount, Finset.card_eq_one]
  refine ⟨0, ?_⟩
  ext i
  fin_cases i <;> simp
  norm_num

theorem interiorCount_fails : interiorCount ![1, 1, 0] ![1 / 2, 1, 0] ≠ 2 := by
  rw [interiorCount_holds]; norm_num

theorem isCorner_holds : IsCorner ![1, 0] ![1, 0] := fun _ => Or.inr rfl

theorem isCorner_fails : ¬ IsCorner ![1, 0] ![1 / 2, 0] := by
  intro h
  have := h 0
  norm_num at this

/-- Two unbounded coordinates, as for a square whose sides are much longer than `T`. -/
def plane : Fin 2 → ℝ≥0∞ := fun _ => ⊤

theorem profileVolume_plane {r : ℝ} (hr : 0 ≤ r) : profileVolume plane r = r ^ 2 / 2 := by
  let e : {i : Fin 2 // 0 < plane i} ≃ Fin 2 := Equiv.subtypeUnivEquiv fun _ => by simp [plane]
  have h1 := volume_measurePreserving_piCongrLeft (fun _ : Fin 2 => ℝ) e
  have h2 := h1.trans (volume_preserving_finTwoArrow ℝ)
  have hm : MeasurableSet {p : ℝ × ℝ | (0 ≤ p.1 ∧ 0 ≤ p.2) ∧ p.1 + p.2 ≤ r} := by
    apply IsClosed.measurableSet
    exact ((isClosed_le continuous_const continuous_fst).inter
      (isClosed_le continuous_const continuous_snd)).inter
      (isClosed_le (continuous_fst.add continuous_snd) continuous_const)
  have h3 := h2.measure_preimage hm.nullMeasurableSet
  have hset : (((MeasurableEquiv.piCongrLeft (fun _ : Fin 2 => ℝ) e).trans
      MeasurableEquiv.finTwoArrow) ⁻¹' {p : ℝ × ℝ | (0 ≤ p.1 ∧ 0 ≤ p.2) ∧ p.1 + p.2 ≤ r}) =
      {y : {i : Fin 2 // 0 < plane i} → ℝ |
        (∀ i, 0 ≤ y i ∧ ENNReal.ofReal (y i) ≤ plane i) ∧ ∑ i, y i ≤ r} := by
    ext y
    have hy (i : Fin 2) : (MeasurableEquiv.piCongrLeft (fun _ : Fin 2 => ℝ) e) y i =
        y (e.symm i) := by
      simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, Equiv.piCongrLeft']
    have hsum : ∑ i, y i = y (e.symm 0) + y (e.symm 1) := by
      rw [← e.symm.sum_comp, Fin.sum_univ_two]
    have hall : (∀ i, 0 ≤ y i ∧ ENNReal.ofReal (y i) ≤ plane i) ↔
        0 ≤ y (e.symm 0) ∧ 0 ≤ y (e.symm 1) := by
      rw [← e.symm.forall_congr_right, Fin.forall_fin_two]
      simp [plane]
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, MeasurableEquiv.trans_apply, hsum, hall]
    simp only [MeasurableEquiv.finTwoArrow, MeasurableEquiv.piFinTwo_apply, hy]
  rw [profileVolume]
  have hden : ∏ i : {i : Fin 2 // 0 < plane i}, (min 1 (plane i)).toReal = 1 := by simp [plane]
  rw [hden, div_one, ← hset]
  erw [h3]
  rw [volume_triangle hr, ENNReal.toReal_ofReal (by positivity)]

theorem profileVolume_holds : profileVolume plane 2 = 2 := by
  rw [profileVolume_plane (by norm_num)]; norm_num

theorem profileVolume_fails : profileVolume plane 2 ≠ 4 := by
  rw [profileVolume_holds]; norm_num

/-- A short side with ratio `1 / 2`: the length `1 / 2` of the slice is divided by
`min(1, 1 / 2)`. -/
theorem profileVolume_holds_short :
    profileVolume (fun _ : Fin 1 => ENNReal.ofReal (1 / 2)) 1 = 1 := by
  have hp : 0 < ENNReal.ofReal (1 / 2) := by simp
  let e : {i : Fin 1 // 0 < ENNReal.ofReal (1 / 2)} ≃ Fin 1 := Equiv.subtypeUnivEquiv fun _ => hp
  let _ : Unique {i : Fin 1 // 0 < ENNReal.ofReal (1 / 2)} := e.unique
  have hset : {y : {i : Fin 1 // 0 < ENNReal.ofReal (1 / 2)} → ℝ |
      (∀ i, 0 ≤ y i ∧ ENNReal.ofReal (y i) ≤ ENNReal.ofReal (1 / 2)) ∧ ∑ i, y i ≤ 1} =
      Set.pi Set.univ fun _ => Set.Icc 0 (1 / 2) := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, Set.mem_Icc,
      Unique.forall_iff, Fintype.sum_unique,
      ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    constructor
    · exact fun h => h.1
    · exact fun h => ⟨h, by linarith [h.2]⟩
  have hmin : min 1 (ENNReal.ofReal (1 / 2)) = ENNReal.ofReal (1 / 2) :=
    min_eq_right (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num))
  rw [profileVolume, hset, volume_pi_pi]
  simp only [Real.volume_Icc, Fintype.prod_unique, hmin, sub_zero]
  exact div_self (by rw [ENNReal.toReal_ofReal (by norm_num)]; norm_num)

theorem layerDensity_plane {r : ℝ} (hr : 0 ≤ r) : layerDensity plane r = r := by
  have hc : derivWithin (profileVolume plane) (Set.Ici 0) r =
      derivWithin (fun x : ℝ => x ^ 2 / 2) (Set.Ici 0) r :=
    derivWithin_congr (fun x hx => profileVolume_plane hx) (profileVolume_plane hr)
  rw [layerDensity, hc]
  have h : HasDerivAt (fun x : ℝ => x ^ 2 / 2) r r := by
    have := (hasDerivAt_pow 2 r).div_const 2
    simpa using this
  exact h.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 r hr)

/-- At `0` the value is the right derivative. -/
theorem layerDensity_holds : layerDensity plane 0 = 0 ∧ layerDensity plane 3 = 3 :=
  ⟨layerDensity_plane le_rfl, layerDensity_plane (by norm_num)⟩

theorem layerDensity_fails : layerDensity plane 3 ≠ 9 / 2 := by
  rw [layerDensity_plane (by norm_num)]; norm_num

theorem layerInverse_plane {b : ℝ} (hb : 0 ≤ b) : layerInverse plane b = b := by
  have h : ∃ r ∈ Set.Ici (0 : ℝ), layerDensity plane r = b := ⟨b, hb, layerDensity_plane hb⟩
  have h1 := Function.invFunOn_mem h
  have h2 := Function.invFunOn_eq h
  rwa [layerDensity_plane h1] at h2

theorem layerInverse_holds : layerInverse plane 3 = 3 := layerInverse_plane (by norm_num)

theorem layerInverse_fails : layerInverse plane 3 ≠ 0 := by
  rw [layerInverse_holds]; norm_num

theorem savedMass_plane {b : ℝ} (hb : 0 ≤ b) (q : ℕ) :
    savedMass plane q b = 2 ^ q * ((b / 2 ^ q) ^ 2 / 2) := by
  have : 0 ≤ b / 2 ^ q := by positivity
  rw [savedMass, layerInverse_plane this, profileVolume_plane this]

/-- A corner with cost `2` saves mass `2`, and a point inside one side saves mass `1`. -/
theorem savedMass_holds : savedMass plane 0 2 = 2 ∧ savedMass plane 1 2 = 1 := by
  rw [savedMass_plane (by norm_num), savedMass_plane (by norm_num)]; norm_num

theorem savedMass_fails : savedMass plane 1 2 ≠ 2 := by
  rw [savedMass_holds.2]; norm_num

theorem slabLambda_holds : slabLambda 2 1 = 2 + 1 / 24 := by
  have h : (1 : ℝ) ≤ √(2 * 2) := by
    rw [Real.sqrt_mul_self (by norm_num)]; norm_num
  rw [slabLambda, ite_eq_left h]; norm_num

theorem slabLambda_fails : slabLambda 2 1 ≠ 2 := by
  rw [slabLambda_holds]; norm_num

/-- The two expressions agree at `c = √(2b)`. -/
theorem slabLambda_at_switch {b : ℝ} (hb : 0 < b) :
    slabLambda b √(2 * b) = √2 / 3 * b ^ (3 / 2 : ℝ) := by
  rw [slabLambda, ite_eq_left le_rfl]
  have h32 : b ^ (3 / 2 : ℝ) = b * √b := by
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hb,
      Real.rpow_one]
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hbb : √b * √b = b := Real.mul_self_sqrt hb.le
  have p2 : 0 < √(2 : ℝ) := by positivity
  have pb : 0 < √b := by positivity
  rw [h32, Real.sqrt_mul (by norm_num)]
  generalize √(2 : ℝ) = x at *
  generalize √b = y at *
  subst hbb
  field_simp
  ring_nf
  have hx2 : x ^ 2 = 2 := by rw [sq]; exact h2
  have hx4 : x ^ 4 = 4 := by rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, hx2]; norm_num
  simp only [hx2, hx4]
  ring

/-! ## Tests of sequences and measures -/

theorem scaledBoxes_holds : ScaledBoxes cube (fun _ => 0) 1 0 := cube_scaled

theorem scaledBoxes_fails : ¬ ScaledBoxes cube (fun _ => 0) (fun _ => 2) 0 := by
  intro h
  have := tendsto_nhds_unique (h.side_tendsto 0) (cube_scaled.side_tendsto 0)
  norm_num at this

theorem budgetLimit_holds :
    BudgetLimit cube (fun _ _ => 1) (fun n => (n : ℝ)) (fun r => r) := cube_budget

theorem budgetLimit_fails :
    ¬ BudgetLimit cube (fun _ _ => 1) (fun n => (n : ℝ)) (fun r => 2 * r) := by
  intro h
  have := tendsto_nhds_unique (h.supply_tendsto 1 zero_le_one) (supply_one 1 zero_le_one)
  norm_num at this

/-- For a square `n² = o(|Q_n|)` is false, so `M n = n` is not an allowed scale for it. -/
theorem budgetLimit_fails_square :
    ¬ BudgetLimit (fun n (_ : Fin 2) => n) (fun _ _ => 1) (fun n => (n : ℝ)) (fun r => r) := by
  intro h
  have h1 := h.scale_small
  have h2 : (fun n : ℕ => ((box (fun _ : Fin 2 => n)).card : ℝ)) = fun n : ℕ => (n : ℝ) * n := by
    funext n; simp [card_box, sq]
  rw [h2] at h1
  obtain ⟨n, hn, hn1⟩ :=
    (((isLittleO_iff.1 h1) (by norm_num : (0 : ℝ) < 1 / 2)).and (eventually_ge_atTop 1)).exists
  have hpos : 0 < ‖(n : ℝ) * n‖ := by
    have : (0 : ℝ) < n := by exact_mod_cast hn1
    exact norm_pos_iff.2 (by positivity)
  linarith

theorem sideRatios_holds : SideRatios cube (fun n => (n : ℝ)) (fun _ => ⊤) := cube_ratios

theorem sideRatios_fails : ¬ SideRatios cube (fun n => (n : ℝ)) (fun _ => 1) := by
  intro h
  have := tendsto_nhds_unique (h 0) (cube_ratios 0)
  simp at this

theorem legalSequence_holds :
    LegalSequence cube (fun _ => 0) (fun _ _ => 1) (fun _ => idle 3) :=
  fun _ _ => idle_legal _ _ _

/-- The ignition cannot be defended. -/
theorem legalSequence_fails :
    ¬ LegalSequence cube (fun _ => 0) (fun _ _ => 1) (fun _ _ => {0}) :=
  fun h => (h 1 le_rfl).unburnt 0 0 (by simp) (by simp [burning])

theorem escaping_holds :
    Escaping cube (fun _ => 0) (fun n => (n : ℝ)) (fun _ => idle 3) := cube_escaping

theorem burning_subset {d : ℕ} {N : Fin d → ℕ} {s : Vertex d} (hs : s ∈ box N) (σ : Strategy d)
    (t : ℕ) : burning N s σ t ⊆ box N := by
  induction t with
  | zero => simpa [burning] using hs
  | succ t ih => exact Finset.union_subset ih (Finset.filter_subset _ _)

/-- With `M n = 1` and boxes that have a single vertex, `T = 1` and at most one vertex burns. -/
theorem escaping_fails : ¬ Escaping (fun _ (_ : Fin 1) => 1) (fun _ => 0) (fun _ => 1)
    (fun _ => idle 1) := by
  rintro ⟨u, -, h⟩
  have hT : firstScale (fun _ : Fin 1 => 1) 1 = 1 := by
    refine IsLeast.csInf_eq ⟨⟨le_rfl, by simp [boxVolume]⟩, fun t ht => ht.1⟩
  obtain ⟨n, hn⟩ := (h.eventually_ge_atTop 2).exists
  have hc : (burning (fun _ : Fin 1 => 1) 0 (idle 1) (u n)).card ≤ 1 := by
    refine (Finset.card_le_card (burning_subset (mem_box.2 fun _ => by simp) _ _)).trans ?_
    simp [card_box]
  rw [hT, one_mul, div_one] at hn
  have : (2 : ℝ) ≤ 1 := hn.trans (by exact_mod_cast hc)
  norm_num at this

theorem firstScale_path2 : firstScale path2 1 = 1 :=
  IsLeast.csInf_eq ⟨⟨le_rfl, by simp [boxVolume, path2]⟩, fun _ ht => ht.1⟩

/-- For `n = 2` the saved vertex `1` of the path sits at the point `1 / 2`. -/
theorem savedMeasure_holds :
    savedMeasure path2 0 guard 2 1 = Measure.dirac fun _ => 1 / 2 := by
  simp [savedMeasure, saved_guard, firstScale_path2]

theorem savedMeasure_fails : savedMeasure path2 0 guard 2 1 ≠ 0 := by
  rw [savedMeasure_holds]
  exact NeZero.ne _

theorem weaklyConverges_holds :
    WeaklyConverges (fun j : ℕ => Measure.dirac fun _ : Fin 1 => (1 : ℝ) / (j + 1))
      (Measure.dirac 0) := by
  refine ⟨inferInstance, fun h => ?_⟩
  simp only [integral_dirac]
  refine (h.continuous.tendsto 0).comp (tendsto_pi_nhds.2 fun _ => ?_)
  simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

theorem weaklyConverges_mass {d : ℕ} {μ : Measure (Fin d → ℝ)}
    {μs : ℕ → Measure (Fin d → ℝ)} {c : ℝ} (h : WeaklyConverges μs μ)
    (hc : ∀ᶠ j in atTop, (μs j).real Set.univ = c) : μ.real Set.univ = c := by
  have h1 := h.2 (BoundedContinuousFunction.const _ 1)
  simp only [BoundedContinuousFunction.const_apply, integral_const, smul_eq_mul, mul_one] at h1
  exact tendsto_nhds_unique h1 (tendsto_const_nhds.congr' (hc.mono fun _ h => h.symm))

/-- Mass cannot disappear in a weak limit. -/
theorem weaklyConverges_fails :
    ¬ WeaklyConverges (fun _ : ℕ => Measure.dirac (0 : Fin 1 → ℝ)) 0 := by
  intro h
  have := weaklyConverges_mass (c := 1) h (Eventually.of_forall fun _ => by simp)
  simp at this

theorem savedMeasure_idle {d : ℕ} (N : Fin d → ℕ) (n : ℕ) (M : ℝ) :
    savedMeasure N 0 (idle d) n M = 0 := by
  have : saved N 0 (idle d) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro v hv
    rw [saved, Finset.mem_filter] at hv
    exact hv.2 _ (mem_burning_idle _ _ v hv.1 le_rfl)
  simp [savedMeasure, this]

/-- Defending nothing gives the zero measure. -/
theorem escapingLimits_holds :
    0 ∈ escapingLimits cube (fun _ => 0) (fun _ _ => 1) (fun n => (n : ℝ)) := by
  refine ⟨fun _ => idle 3, legalSequence_holds, cube_escaping, id, strictMono_id, ?_⟩
  refine ⟨inferInstance, fun h => ?_⟩
  simp [savedMeasure_idle]

/-- With no firefighters nothing is saved, so a point mass is not a limit. -/
theorem escapingLimits_fails :
    ¬ Measure.dirac 1 ∈ escapingLimits cube (fun _ => 0) (fun _ _ => 0) (fun n => (n : ℝ)) := by
  rintro ⟨σ, hσ, -, φ, hφ, h⟩
  have hidle : ∀ n, 1 ≤ n → σ n = idle 3 := fun n hn => by
    funext t
    exact Finset.card_eq_zero.1 (Nat.le_zero.1 ((hσ n hn).card_le t))
  have := weaklyConverges_mass (c := 0) h (by
    filter_upwards [eventually_ge_atTop 1] with j hj
    rw [hidle _ (hj.trans (hφ.id_le j)), savedMeasure_idle]
    simp)
  simp at this

/-- One corner at distance `2` with cost `2` is allowed when `F r = r`, and it saves mass `2`. -/
theorem deadlineProfiles_holds :
    ENNReal.ofReal 2 • Measure.dirac 1 ∈ deadlineProfiles 1 0 plane (fun r => r) := by
  have hd : l1Dist (1 : Fin 2 → ℝ) 0 = 2 := by simp [l1Dist]
  have hq : interiorCount (1 : Fin 2 → ℝ) 1 = 0 := by simp [interiorCount]
  refine ⟨{1}, fun _ => 2, Set.countable_singleton _, by simp, by simp, fun r hr => ?_, ?_⟩
  · by_cases h : 2 ≤ r
    · have : ∀ x : {x : Fin 2 → ℝ // x ∈ ({1} : Set (Fin 2 → ℝ)) ∧ l1Dist x 0 ≤ r},
          x = ⟨1, rfl, hd.trans_le h⟩ := fun x => Subtype.ext x.2.1
      rw [tsum_eq_single ⟨1, rfl, hd.trans_le h⟩ fun x hx => absurd (this x) hx]
      exact ENNReal.ofReal_le_ofReal h
    · have : IsEmpty {x : Fin 2 → ℝ // x ∈ ({1} : Set (Fin 2 → ℝ)) ∧ l1Dist x 0 ≤ r} :=
        ⟨fun x => h (by rw [← hd, ← show (x : Fin 2 → ℝ) = 1 from x.2.1]; exact x.2.2)⟩
      simp
  · rw [Measure.sum_fintype]
    simp [hq, savedMass_holds.1]

/-- Without any allowance no point can carry mass. -/
theorem deadlineProfiles_fails :
    ¬ Measure.dirac 1 ∈ deadlineProfiles 1 0 plane (fun _ => 0) := by
  rintro ⟨X, b, -, -, hb, hF, h⟩
  have hX : IsEmpty X := by
    refine ⟨fun x => ?_⟩
    have h0 : 0 ≤ l1Dist (x : Fin 2 → ℝ) 0 := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h1 : ENNReal.ofReal (b x) ≤ ENNReal.ofReal 0 :=
      (ENNReal.le_tsum (f := fun y : {y // y ∈ X ∧ l1Dist y 0 ≤ l1Dist (x : Fin 2 → ℝ) 0} =>
        ENNReal.ofReal (b y)) ⟨x, x.2, le_rfl⟩).trans (hF _ h0)
    simp only [ENNReal.ofReal_zero, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h1
    exact absurd (hb x x.2) (not_lt.2 h1)
  rw [Measure.sum_of_isEmpty] at h
  exact absurd h (NeZero.ne _)

/-- The midpoint of a long path recedes from both endpoints. -/
theorem freeCoordinates_holds :
    0 ∈ freeCoordinates (fun n (_ : Fin 1) => n) (fun n _ => n / 2) := by
  simp only [freeCoordinates, Finset.mem_filter, Finset.mem_univ, true_and]
  refine tendsto_atTop_atTop.2 fun b => ⟨2 * b + 2, fun n hn => ?_⟩
  rw [le_min_iff]
  omega

/-- An ignition at an endpoint does not recede from it. -/
theorem freeCoordinates_fails : ¬ 0 ∈ freeCoordinates cube (fun _ => 0) := by
  simp only [freeCoordinates, Finset.mem_filter, Finset.mem_univ, true_and]
  intro h
  obtain ⟨n, hn⟩ := (h.eventually_ge_atTop 1).exists
  simp at hn

end SharpClassificationSavingProfilesUnrestricted.Sanity
