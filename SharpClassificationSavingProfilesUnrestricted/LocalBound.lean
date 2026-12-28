/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpClassificationSavingProfilesUnrestricted.CrudePhase

/-!
# Savings near a point are paid for by early defences near it

The estimate (9) of the written proof. After the crude phase the sharp boundary bound forces a
fixed loss in every turn until the claimed bound holds.
-/

@[expose] public section

namespace SharpClassificationSavingProfilesUnrestricted

open Filter Topology MeasureTheory Asymptotics
open scoped Classical ENNReal BoundedContinuousFunction

variable {d : ℕ}

namespace Setting

variable {L : Filter ℕ} {N : ℕ → Fin d → ℕ} {s : ℕ → Vertex d} {a z : Fin d → ℝ}
  {g : ℕ → ℕ → ℕ} {M : ℕ → ℝ} {F : ℝ → ℝ} {α : Fin d → ℝ≥0∞}

set_option maxHeartbeats 1000000 in
/-- **The local bound.** The estimate (9) of the written proof for windows around one point. -/
theorem local_bound [L.NeBot] (E : Setting L N s a z g M F α) (hd : 2 ≤ d)
    {σ : ℕ → Strategy d} (hσ : LegalSequence N s g σ) (hesc : Escaping N s M σ) {x : Fin d → ℝ}
    (hx : x ∈ Set.Icc 0 a) {η : ℝ} (hη : 0 < η) (hηa : ∀ i, 0 < a i → 8 * η ≤ a i)
    (J : Finset (Fin d)) (hJ : ∀ j ∈ J, 3 * η ≤ x j ∧ x j + 3 * η < a j) {β δ : ℝ} (hβ : 0 ≤ β)
    (hδ : 0 < δ) : ∀ᶠ n : ℕ in L,
      ((defended (σ n) ⌊(l1Dist x z + 3 * d * η + 2 * η) * n⌋₊ ∩
        window (N n) a x n (2 * η * n)).card : ℝ) ≤ β * M n →
      ((saved (N n) (s n) (σ n) ∩ window (N n) a x n (η * n)).card : ℝ) ≤
        (savedMass α J.card (β + δ) + δ) * (firstScale (N n) (M n) * M n) := by
  obtain ⟨i0, hi0⟩ := E.boxes.macroscopic
  have hD := niceDensity_of_ratios E.ratios E.le E.boxes E.budget.scale_tendsto
    E.budget.scale_small
  have hC := countLimits_of_ratios E.ratios E.le E.boxes E.budget.scale_tendsto
    E.budget.scale_small hi0
  have hρ : 0 ≤ l1Dist x z := Finset.sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨r, hr0, hrb, hrH⟩ := hD.exists_radius (b := β + δ) (by linarith) J.card
  have hr : 0 < r := by
    rcases hr0.lt_or_eq with h | h
    · exact h
    · rw [← h, hD.zero, mul_zero] at hrb; linarith
  obtain ⟨δ', hδ', hiso⟩ := E.iso_limit hd hD hC hη J hr (δ / 2) (half_pos hδ)
  obtain ⟨K, hK, hcrude⟩ := E.crude_phase hσ hesc hx hη hηa
  have hH0 : 0 ≤ savedMass α J.card (β + δ) := hD.savedMass_nonneg _ (by linarith)
  have hJN : ∀ᶠ n : ℕ in L, ∀ j ∈ J, (x j + 3 * η) * n + 1 ≤ N n j := by
    rw [Finset.eventually_all]
    intro j hj
    exact E.side_ge (hJ j hj).2
  filter_upwards [hiso, hcrude, E.scale, E.M_pos, E.ge 1, E.ge (2 / η), hJN,
    E.side_ge (show a i0 * (7 / 8) < a i0 by linarith), E.scale_top.eventually_ge_atTop (β / δ),
    E.scale_le (show 0 < δ * η / (16 * K) by positivity), E.ignition]
    with n hiso ⟨j1, hj1, hy1⟩ hT hM hn1 hnη hJN hNi hTβ hTs hsn hdef
  set T := firstScale (N n) (M n) with hTdef
  have hn0 : (0 : ℝ) < n := by linarith
  have hT0 : 0 < T := by linarith [hT.1]
  have hP : 0 < T * M n := by positivity
  have hηn : 2 ≤ η * n := by rwa [div_le_iff₀' hη] at hnη
  set m := ⌊η * n⌋₊ with hm
  have hm1 : (m : ℝ) ≤ η * n := Nat.floor_le (by positivity)
  have hm2 : η * n < m + 1 := Nat.lt_floor_add_one _
  set t0 := ⌊(l1Dist x z + 3 * d * η + η) * n⌋₊ with ht0
  set H := savedMass α J.card (β + δ) with hH
  let Y : ℕ → Finset (Vertex d) := fun j =>
    window (N n) a x n (2 * η * n - j) \ burning (N n) (s n) (σ n) (t0 + j)
  by_contra hcon
  push Not at hcon
  -- the saved vertices stay in all shrinking windows
  have hYE : ∀ j ≤ m, (H + δ) * (T * M n) < (Y j).card := by
    intro j hj
    refine hcon.trans_le ?_
    have h2 : (j : ℝ) ≤ m := by exact_mod_cast hj
    refine Nat.cast_le.2 (Finset.card_le_card fun v hv => ?_)
    rw [Finset.mem_inter] at hv
    exact Finset.mem_sdiff.2 ⟨window_mono (by linarith) hv.2, (mem_saved.1 hv.1).2 _⟩
  have hUt : ∀ j ≤ m, t0 + j ≤ ⌊(l1Dist x z + 3 * d * η + 2 * η) * n⌋₊ := by
    intro j hj
    refine Nat.le_floor ?_
    have h1 : (t0 : ℝ) ≤ (l1Dist x z + 3 * d * η + η) * n := Nat.floor_le (by positivity)
    have h2 : (j : ℝ) ≤ m := by exact_mod_cast hj
    push_cast
    linarith
  have hstep : ∀ j < m, ((Y (j + 1)).card : ℝ) ≤ (Y j).card - δ / 2 * M n := by
    intro j hj
    have h5 := unburnt_window_step (N := N n) (a := a) (x := x) (n := n) (s := s n) (σ := σ n)
      (w := 2 * η * n - j) (w0 := 2 * η * n) (t := t0 + j) (by linarith [j.cast_nonneg (α := ℝ)])
      (hUt j hj.le)
    set Z := (Y j).filter fun v => ∀ u ∈ box (N n), Adj v u → u ∈ Y j with hZ
    have h8 : ((Y (j + 1)).card : ℝ) ≤ Z.card + β * M n := by
      have h9 : Y (j + 1) = window (N n) a x n (2 * η * n - j - 1) \
          burning (N n) (s n) (σ n) (t0 + j + 1) := by
        simp only [Y]; push_cast; rw [sub_sub, add_assoc]
      rw [h9]
      refine le_trans (Nat.cast_le.2 h5) ?_
      push_cast
      exact add_le_add le_rfl hdef
    have hZbig : H * (T * M n) ≤ Z.card := by
      have h1 := hYE (j + 1) hj
      have h2 : β * M n ≤ δ * (T * M n) := by
        rw [div_le_iff₀ hδ] at hTβ
        nlinarith
      linarith
    have hreg : reg (fun _ => 0) (N n) = box (N n) := by ext v; simp [mem_reg, mem_box]
    have hZw : ∀ v ∈ Z, v ∈ window (N n) a x n (2 * η * n) := fun v hv =>
      window_mono (by linarith [j.cast_nonneg (α := ℝ)])
        (Finset.mem_sdiff.1 (Finset.mem_filter.1 hv).1).1
    have hZb : Z ⊆ box (N n) := fun v hv => (Finset.mem_filter.1 (hZw v hv)).1
    have h6 := hiso (fun _ => 0) (N n) (fun i => (Nat.zero_le _).trans_lt (mem_box.1 hsn i))
      (fun i => by simp) (fun i => by simp) Z (by rw [hreg]; exact hZb) (by
        have hw : ∀ v ∈ Z, |(v i0 : ℝ) - x i0 * n| ≤ 2 * η * n := fun v hv =>
          (Finset.mem_filter.1 (hZw v hv)).2 i0 hi0
        have hηi : 8 * η * n ≤ a i0 * n := mul_le_mul_of_nonneg_right (hηa i0 hi0) hn0.le
        have hai : 0 < a i0 * n := mul_pos hi0 hn0
        rcases le_or_gt (x i0 * n) (a i0 * n / 2) with h | h
        · left
          intro v hv
          have h1 := (abs_le.1 (hw v hv)).2
          have h3 : (v i0 : ℝ) + 1 < N n i0 := by linarith
          exact_mod_cast h3
        · right
          intro v hv
          have h1 := (abs_le.1 (hw v hv)).1
          have h3 : (0 : ℝ) < v i0 := by linarith
          exact_mod_cast h3) (by
        intro i hi v hv
        have hai : 0 < a i := by have := hJ i hi; linarith
        have h1 := abs_le.1 ((Finset.mem_filter.1 (hZw v hv)).2 i hai)
        have h2 := hJN i hi
        have h3 : 3 * η * n ≤ x i * n := mul_le_mul_of_nonneg_right (hJ i hi).1 hn0.le
        constructor
        · have : (m : ℝ) ≤ v i := by linarith
          simpa using this
        · have : (v i : ℝ) + m < N n i := by linarith
          exact_mod_cast this) (by
        refine le_trans (mul_le_mul_of_nonneg_right ?_ hP.le) hZbig
        rw [hrH]; linarith)
    rw [hreg, hrb] at h6
    have h7 : Z.card + (outer (box (N n)) Z).card ≤ (Y j).card := by
      rw [← Finset.card_union_of_disjoint]
      · refine Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) fun v hv => ?_)
        obtain ⟨h1, _, u, hu, huv⟩ := mem_outer.1 hv
        exact (Finset.mem_filter.1 hu).2 v h1 huv
      · exact Finset.disjoint_left.2 fun v hv hv' => (mem_outer.1 hv').2.1 hv
    have h7' : (Z.card : ℝ) + (outer (box (N n)) Z).card ≤ (Y j).card := by exact_mod_cast h7
    nlinarith
  -- the loss in the remaining turns exceeds what is left
  have hloss : ∀ k, j1 + k ≤ m → ((Y (j1 + k)).card : ℝ) ≤ K * (T * M n) - k * (δ / 2 * M n) := by
    intro k
    induction k with
    | zero => intro _; simpa using hy1
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := hstep (j1 + k) (by omega)
      rw [add_assoc] at h2
      push_cast
      linarith
  have h1 := hloss (m - j1) (by omega)
  have h2 : (0 : ℝ) ≤ (Y (j1 + (m - j1))).card := Nat.cast_nonneg _
  have h3 : (m : ℝ) / 2 ≤ ((m - j1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    have : (2 * j1 : ℝ) ≤ m := by exact_mod_cast hj1
    linarith
  have h4 : K * T ≤ δ * η / 16 * n := by
    calc K * T ≤ K * (δ * η / (16 * K) * n) := by gcongr
      _ = _ := by field_simp
  have h5 : η * n / 4 ≤ (m : ℝ) / 2 := by linarith
  have h6 : (η * n / 4) * (δ / 2 * M n) ≤ ((m - j1 : ℕ) : ℝ) * (δ / 2 * M n) :=
    mul_le_mul_of_nonneg_right (h5.trans h3) (by positivity)
  have h7 : K * T * M n ≤ δ * η / 16 * n * M n := mul_le_mul_of_nonneg_right h4 hM.le
  have h8 : 0 < δ * η * n * M n := by positivity
  nlinarith

end Setting

end SharpClassificationSavingProfilesUnrestricted
