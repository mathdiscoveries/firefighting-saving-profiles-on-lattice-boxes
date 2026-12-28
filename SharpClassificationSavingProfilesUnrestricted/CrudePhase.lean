/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpClassificationSavingProfilesUnrestricted.Local

/-!
# The crude phase of the local bound

In shrinking windows around a point the number of unburnt vertices falls to a multiple of `T M` by
the cut estimate. This is the first part of the proof of the estimate (9) of the written proof.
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
/-- The time `j₁` in the proof of (9). -/
theorem crude_phase [L.NeBot] (E : Setting L N s a z g M F α) {σ : ℕ → Strategy d}
    (hσ : LegalSequence N s g σ) (hesc : Escaping N s M σ) {x : Fin d → ℝ}
    (hx : x ∈ Set.Icc 0 a) {η : ℝ} (hη : 0 < η) (hηa : ∀ i, 0 < a i → 8 * η ≤ a i) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ n : ℕ in L, ∃ j : ℕ, 2 * j ≤ ⌊η * n⌋₊ ∧
      ((window (N n) a x n (2 * η * n - j) \ burning (N n) (s n) (σ n)
        (⌊(l1Dist x z + 3 * d * η + η) * n⌋₊ + j)).card : ℝ) ≤
          K * (firstScale (N n) (M n) * M n) := by
  obtain ⟨i0, hi0⟩ := E.boxes.macroscopic
  obtain ⟨B, hB1, hB⟩ := E.sides
  have hdpos : (0 : ℝ) < d := by exact_mod_cast E.dim_pos
  have hρ : 0 ≤ l1Dist x z := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set c1 : ℝ := ((cutConst d : ℕ) : ℝ) with hc1
  have hc1' : 0 < cutConst d := by unfold cutConst; have := E.dim_pos; positivity
  have hc1pos : 0 < c1 := by rw [hc1]; exact Nat.cast_pos.2 hc1'
  set C2 : ℝ := 2 ^ (d + 2) * c1 with hC2
  have hC2pos : 0 < C2 := by positivity
  set U : ℝ := l1Dist x z + 3 * d * η + 2 * η with hU
  have hU0 : 0 ≤ U := by positivity
  have hFU : 0 ≤ F U := E.F_nonneg hU0
  set K : ℝ := 1 + 8 * c1 * (F U + 1) with hKdef
  have hK : 1 ≤ K := by
    have : 0 ≤ 8 * c1 * (F U + 1) := by positivity
    linarith
  set ε : ℝ := min (η / (16 * C2 + 4)) 1 with hε
  have hε0 : 0 < ε := lt_min (by positivity) one_pos
  have hεη : (16 * C2 + 4) * ε ≤ η := by
    calc _ ≤ (16 * C2 + 4) * (η / (16 * C2 + 4)) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      _ = η := by field_simp
  have hε1 : ε ≤ 1 := min_le_right _ _
  refine ⟨(2 * K + 1) ^ d, one_le_pow₀ (by linarith), ?_⟩
  filter_upwards [E.volume_lower hi0 hK, E.volume_upper (by linarith : (1 : ℝ) ≤ 2 * K + 1),
    E.scale, E.M_pos, E.defended_le hσ hU0 one_pos, E.ge 1, E.ge (4 / ε),
    E.side_ge (show η < a i0 by linarith [hηa i0 hi0]), E.ignition,
    E.scale_le (show 0 < ε / (4 * K) by positivity), E.window_near hx hη, E.window_sides hx hη hηa,
    E.burn_most hσ hesc hη (show 0 < (ε / B) ^ d / 2 by positivity), hB, E.ge (4 / η)]
    with n hVl hVu hT hM hD hn1 hnε hNi hsn hTs hnear hsides hburn hB hnη
  set T := firstScale (N n) (M n) with hTdef
  have hn0 : (0 : ℝ) < n := by linarith
  have hT0 : 0 < T := by linarith [hT.1]
  have hεn : 4 ≤ ε * n := by rwa [div_le_iff₀' hε0] at hnε
  have hηn : 4 ≤ η * n := by rwa [div_le_iff₀' hη] at hnη
  set m := ⌊η * n⌋₊ with hm
  have hm1 : (m : ℝ) ≤ η * n := Nat.floor_le (by positivity)
  have hm2 : η * n < m + 1 := Nat.lt_floor_add_one _
  set h0 := ⌈K * T⌉₊ with hh0
  have hh1 : K * T ≤ h0 := Nat.le_ceil _
  have hh2 : (h0 : ℝ) < K * T + 1 := Nat.ceil_lt_add_one (by positivity)
  have hh0pos : 0 < h0 := Nat.ceil_pos.2 (by positivity)
  set q := ⌈ε * n⌉₊ with hq
  have hq1 : ε * n ≤ q := Nat.le_ceil _
  have hq2 : (q : ℝ) < ε * n + 1 := Nat.ceil_lt_add_one (by positivity)
  have hh0q : h0 ≤ q := by
    refine Nat.ceil_le_ceil ?_
    calc K * T ≤ K * (ε / (4 * K) * n) := by gcongr
      _ = ε * n / 4 := by field_simp
      _ ≤ _ := by linarith
  obtain ⟨J, hJ1, hJ2, hJ3⟩ := exists_doubling hh0pos hh0q
  have hS : 2 * (2 ^ (d + 2) * cutConst d * (2 ^ J * h0)) ≤ m := by
    refine Nat.le_floor ?_
    have h1 : ((2 ^ J * h0 : ℕ) : ℝ) ≤ 2 * q := by exact_mod_cast hJ2
    have h2 : ((2 ^ J * h0 : ℕ) : ℝ) ≤ 4 * (ε * n) := by linarith
    push_cast at h2 ⊢
    calc 2 * (2 ^ (d + 2) * (cutConst d : ℝ) * (2 ^ J * h0)) = 2 * C2 * (2 ^ J * h0) := by
          rw [hC2, hc1]; ring
      _ ≤ 2 * C2 * (4 * (ε * n)) := by gcongr
      _ ≤ (16 * C2 + 4) * ε * n := by nlinarith [mul_pos hC2pos (mul_pos hε0 hn0)]
      _ ≤ η * n := by gcongr
  -- the smallest window
  have hx0 : ∀ i, 0 ≤ x i := hx.1
  set lo := winLo a x n (η * n) with hlo
  set hi := winHi (N n) a x n (η * n) with hhi
  have hNpos : ∀ i, 0 < N n i := fun i => (Nat.zero_le _).trans_lt (mem_box.1 hsn i)
  have hside : ∀ i, min (N n i) (⌊η / 2 * n⌋₊ + 1) ≤ hi i - lo i := hsides _ le_rfl
  have hlohi : ∀ i, lo i < hi i := fun i => by have := hside i; have := hNpos i; omega
  have hqη : (q : ℝ) ≤ η / 2 * n := by nlinarith [mul_pos hC2pos hε0]
  have hlow : ∀ h : ℕ, h ≤ q → boxVolume (N n) h ≤ cutVol lo hi h := by
    intro h hh
    refine boxVolume_le_cutVol (Nat.cast_nonneg _) le_rfl fun i => ?_
    refine le_trans ?_ (Nat.cast_le.2 (hside i))
    push_cast
    rw [min_comm]
    refine min_le_min_left _ ?_
    have h1 : (h : ℝ) ≤ q := by exact_mod_cast hh
    have h2 := (Nat.lt_floor_add_one (η / 2 * n)).le
    linarith
  set t0 := ⌊(l1Dist x z + 3 * d * η + η) * n⌋₊ with ht0
  let Y : ℕ → Finset (Vertex d) := fun j =>
    window (N n) a x n (2 * η * n - j) \ burning (N n) (s n) (σ n) (t0 + j)
  have hUt : ∀ j ≤ m, t0 + j ≤ ⌊U * n⌋₊ := by
    intro j hj
    refine Nat.le_floor ?_
    have h1 : (t0 : ℝ) ≤ (l1Dist x z + 3 * d * η + η) * n := Nat.floor_le (by positivity)
    have h2 : (j : ℝ) ≤ m := by exact_mod_cast hj
    push_cast
    rw [hU]
    linarith
  have hwin : ∀ j ≤ m, η * n ≤ 2 * η * n - j := by
    intro j hj
    have h2 : (j : ℝ) ≤ m := by exact_mod_cast hj
    linarith
  obtain ⟨j, hj1, hj2⟩ := fall (e := d) (c := cutConst d) (h0 := h0) hc1' hh0pos
    (V := fun j => cutVol lo hi (2 ^ j * h0)) (G := (F U + 1) * M n)
    (fun j => Nat.cast_pos.2 (cutVol_pos hlohi (by positivity)))
    (fun j => by
      have := cutVol_two_mul lo hi (2 ^ j * h0)
      rw [← mul_assoc, ← pow_succ'] at this
      exact_mod_cast this) J (fun j hj => by
      have hjq := (hJ3 j hj).le
      have hjq' : ((2 ^ j * h0 : ℕ) : ℝ) ≤ q := by exact_mod_cast hjq
      refine le_trans ?_ (hlow _ hjq)
      have hh0h : (h0 : ℝ) ≤ ((2 ^ j * h0 : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_mul_of_pos_left h0 (by positivity)
      refine le_trans ?_ (hVl _ (hh1.trans hh0h) (by nlinarith))
      set h := ((2 ^ j * h0 : ℕ) : ℝ) with hh
      have h3 : ((2 ^ (j + 1) * h0 : ℕ) : ℝ) = 2 * h := by rw [hh]; push_cast; ring
      rw [h3]
      have h4 : 8 * c1 * (F U + 1) ≤ K := by linarith
      have hhnn : 0 ≤ h := by rw [hh]; positivity
      calc 4 * (c1 * (2 * h)) * ((F U + 1) * M n) = h * (8 * c1 * (F U + 1) * M n) := by ring
        _ ≤ _ := by gcongr) (fun j => ((Y j).card : ℝ)) (fun t ht j _ hj => by
      have htm : t < m := by omega
      set lt := winLo a x n (2 * η * n - t) with hlt
      set ht' := winHi (N n) a x n (2 * η * n - t) with hht
      have hreg : reg lt ht' = window (N n) a x n (2 * η * n - t) :=
        window_eq hx0 (by have := hwin t htm.le; have : 0 ≤ η * n := by positivity
                          linarith)
      have h1 : cutVol lo hi (2 ^ j * h0) ≤ cutVol lt ht' (2 ^ j * h0) :=
        Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun i _ =>
          min_le_min_left _ (win_side_mono (hwin t htm.le) i)
      have h2 : 2 * (Y t).card ≤ cutVol lo hi (2 ^ j * h0) := by exact_mod_cast hj
      have h3 := cut_inner (lo := lt) (hi := ht') (A := Y t)
        (by rw [hreg]; exact Finset.sdiff_subset)
        (h := 2 ^ j * h0) (Nat.one_le_iff_ne_zero.2 (by positivity)) (h2.trans h1)
      have h4 : ((Y t).card : ℝ) / (c1 * (2 ^ j * h0 : ℕ)) ≤ (inner (reg lt ht') (Y t)).card := by
        rw [div_le_iff₀ (by positivity)]
        calc ((Y t).card : ℝ) ≤ (cutConst d * (2 ^ j * h0) *
              (inner (reg lt ht') (Y t)).card : ℕ) := by exact_mod_cast h3
          _ = _ := by rw [hc1]; push_cast; ring
      have h5 := unburnt_window_step (N := N n) (a := a) (x := x) (n := n) (s := s n) (σ := σ n)
        (w := 2 * η * n - t) (t := t0 + t) (τ := t0 + t) le_rfl le_rfl
      have h6 : ((Y t).filter fun v => ∀ u ∈ box (N n), Adj v u → u ∈ Y t).card +
          (inner (reg lt ht') (Y t)).card ≤ (Y t).card := by
        rw [← Finset.card_union_of_disjoint]
        · refine Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
            fun v hv => (mem_inner.1 hv).1)
        · refine Finset.disjoint_left.2 fun v hv hv' => ?_
          obtain ⟨_, w, hw, hwY, hvw⟩ := mem_inner.1 hv'
          rw [hreg] at hw
          exact hwY ((Finset.mem_filter.1 hv).2 w (Finset.mem_filter.1 hw).1 hvw)
      have h7 : ((defended (σ n) (t0 + t) ∩ window (N n) a x n (2 * η * n - t)).card : ℝ) ≤
          (F U + 1) * M n := by
        refine le_trans ?_ (hD (t0 + t) (hUt t htm.le))
        exact_mod_cast Finset.card_le_card Finset.inter_subset_left
      have h8 : (Y (t + 1)).card ≤ ((Y t).filter fun v => ∀ u ∈ box (N n), Adj v u →
          u ∈ Y t).card + (defended (σ n) (t0 + t) ∩ window (N n) a x n (2 * η * n - t)).card := by
        have h9 : Y (t + 1) = window (N n) a x n (2 * η * n - t - 1) \
            burning (N n) (s n) (σ n) (t0 + t + 1) := by
          simp only [Y]; push_cast; rw [sub_sub, add_assoc]
        rw [h9]; exact h5
      have h10 : ((Y (t + 1)).card : ℝ) + (inner (reg lt ht') (Y t)).card ≤ (Y t).card +
          (defended (σ n) (t0 + t) ∩ window (N n) a x n (2 * η * n - t)).card := by
        exact_mod_cast (by omega : (Y (t + 1)).card + (inner (reg lt ht') (Y t)).card ≤ (Y t).card +
          (defended (σ n) (t0 + t) ∩ window (N n) a x n (2 * η * n - t)).card)
      linarith) (by
      have h1 : (Y 0).card ≤ ((box (N n)).filter fun v =>
          v ∉ burning (N n) (s n) (σ n) (nd (s n) v + ⌊η * n⌋₊)).card := by
        refine Finset.card_le_card fun v hv => ?_
        simp only [Y, Nat.cast_zero, sub_zero, add_zero, Finset.mem_sdiff] at hv
        refine Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hv.1).1, fun h => hv.2
          (burning_mono (Nat.le_floor ?_) h)⟩
        push_cast
        have := hnear v hv.1
        rw [← hm]
        linarith
      have h2 : ((ε / B) ^ d) * (box (N n)).card ≤ boxVolume (N n) q := by
        rw [card_box, boxVolume]
        push_cast
        calc (ε / B) ^ d * ∏ i, (N n i : ℝ) = ∏ i, ε / B * (N n i : ℝ) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => le_min ?_ ?_
        · calc ε / B * (N n i : ℝ) ≤ ε / B * (B * n) := by gcongr; exact hB i
            _ = ε * n := by field_simp
            _ ≤ q := hq1
        · exact mul_le_of_le_one_left (Nat.cast_nonneg _)
            ((div_le_one (by linarith)).2 (hε1.trans hB1))
      have h3 : (cutVol lo hi q : ℝ) ≤ cutVol lo hi (2 ^ J * h0) := by
        exact_mod_cast cutVol_mono lo hi hJ1
      have h4 := hlow q le_rfl
      have h5 : ((Y 0).card : ℝ) ≤ (ε / B) ^ d / 2 * (box (N n)).card :=
        le_trans (by exact_mod_cast h1) hburn
      linarith)
  refine ⟨j, by omega, ?_⟩
  have h1 : (cutVol lo hi h0 : ℝ) ≤ (2 * K + 1) ^ d * (T * M n) := by
    refine (cutVol_le_boxVolume (N := N n) (fun i => ?_) h0).trans ?_
    · rw [hhi]; unfold winHi
      split
      · exact min_le_left _ _
      · exact le_rfl
    · refine hVu h0 (by positivity) ?_
      nlinarith [hT.1]
  rw [pow_zero, one_mul] at hj2
  have h2 : (0 : ℝ) ≤ (Y j).card := Nat.cast_nonneg _
  have h3 : ((Y j).card : ℝ) ≤ (2 * K + 1) ^ d * (T * M n) := by linarith
  exact h3

end Setting

end SharpClassificationSavingProfilesUnrestricted
