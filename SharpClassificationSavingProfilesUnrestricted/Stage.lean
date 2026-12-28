/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpClassificationSavingProfilesUnrestricted.Cut
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# Growth and erosion in doubling stages

The time estimates of Section 3 of the written proof. Radii double from stage to stage and each
stage lasts a number of steps proportional to its radius, so the last stage dominates the total.
The estimate is applied to the burning part of a box (`patch_burn`) and to shrinking patches.
-/

@[expose] public section

namespace SharpClassificationSavingProfilesUnrestricted

open scoped Classical

/-- One halving interval in the erosion estimate of Section 3. -/
theorem fall_stage {e c h : ℕ} (hc : 0 < c) (hh : 0 < h) {V V' G : ℝ} (hV : 0 < V)
    (hVV : V' ≤ 2 ^ e * V) (hG : 4 * (c * h : ℝ) * G ≤ V) {y : ℕ → ℝ}
    (hrec : ∀ t < 2 ^ (e + 1) * c * h, 2 * y t ≤ V' → y (t + 1) ≤ y t - y t / (c * h) + G)
    (h0 : 2 * y 0 ≤ V') : ∃ t ≤ 2 ^ (e + 1) * c * h, 2 * y t ≤ V := by
  by_contra hcon
  push Not at hcon
  have hch : (0 : ℝ) < c * h := by positivity
  have key : ∀ t ≤ 2 ^ (e + 1) * c * h, 2 * y t ≤ V' - t * (V / (2 * (c * h))) := by
    intro t
    induction t with
    | zero => intro _; simpa using h0
    | succ t ih =>
      intro ht
      have h1 := ih (by omega)
      have h2 := hcon t (by omega)
      have h3 : (0 : ℝ) ≤ t * (V / (2 * (c * h))) := by positivity
      have h4 := hrec t (by omega) (by linarith)
      have h5 : V / 2 / (c * h) ≤ y t / (c * h) := by gcongr; linarith
      have h6 : G ≤ V / (4 * (c * h)) := by rw [le_div_iff₀ (by positivity)]; linarith
      have h7 : V / 2 / (c * h) = V / (4 * (c * h)) + V / (4 * (c * h)) := by field_simp; ring
      have h8 : V / (2 * (c * h)) = V / (4 * (c * h)) + V / (4 * (c * h)) := by field_simp; ring
      push_cast
      rw [add_mul, one_mul]
      linarith
  have h1 := key _ le_rfl
  have h2 := hcon _ le_rfl
  have h3 : ((2 ^ (e + 1) * c * h : ℕ) : ℝ) * (V / (2 * (c * h))) = 2 ^ e * V := by
    push_cast; field_simp; ring
  rw [h3] at h1
  linarith

/-- The sum over the halving intervals in the erosion estimate. -/
theorem fall {e c h0 : ℕ} (hc : 0 < c) (hh : 0 < h0) {V : ℕ → ℝ} {G : ℝ} (hV : ∀ j, 0 < V j)
    (hVV : ∀ j, V (j + 1) ≤ 2 ^ e * V j) (J : ℕ)
    (hG : ∀ j < J, 4 * (c * (2 ^ (j + 1) * h0 : ℕ) : ℝ) * G ≤ V j) (y : ℕ → ℝ)
    (hrec : ∀ t < 2 ^ (e + 2) * c * (2 ^ J * h0), ∀ j ≤ J, 2 * y t ≤ V j →
      y (t + 1) ≤ y t - y t / (c * (2 ^ j * h0 : ℕ)) + G)
    (hy : 2 * y 0 ≤ V J) : ∃ t ≤ 2 ^ (e + 2) * c * (2 ^ J * h0), 2 * y t ≤ V 0 := by
  induction J generalizing y with
  | zero => exact ⟨0, Nat.zero_le _, hy⟩
  | succ J ih =>
    have hsplit : 2 ^ (e + 2) * c * (2 ^ (J + 1) * h0) =
        2 ^ (e + 1) * c * (2 ^ (J + 1) * h0) + 2 ^ (e + 2) * c * (2 ^ J * h0) := by ring
    obtain ⟨t1, ht1, h1⟩ := fall_stage hc (h := 2 ^ (J + 1) * h0) (by positivity) (hV J) (hVV J)
      (hG J (by omega)) (y := y) (fun t ht h => hrec t (by omega) (J + 1) le_rfl h) hy
    obtain ⟨t2, ht2, h2⟩ := ih (fun j hj => hG j (by omega)) (fun t => y (t1 + t))
      (fun t ht j hj h => hrec (t1 + t) (by omega) j (by omega) h) h1
    exact ⟨t1 + t2, by omega, h2⟩

/-- One doubling interval in the growth estimate of Section 3. -/
theorem climb_stage {e c h : ℕ} (hc : 0 < c) (hh : 0 < h) {V V' G : ℝ} (hV : 0 < V)
    (hVV : V' ≤ 2 ^ e * V) (hG : 4 * (c * h : ℝ) * G ≤ V) {x : ℕ → ℝ}
    (hrec : ∀ t < 2 ^ (e + 1) * c * h, 2 * x t ≤ V' → x t + x t / (c * h) - G ≤ x (t + 1))
    (h0 : V ≤ 2 * x 0) : ∃ t ≤ 2 ^ (e + 1) * c * h, V' ≤ 2 * x t := by
  by_contra hcon
  push Not at hcon
  have hch : (0 : ℝ) < c * h := by positivity
  have key : ∀ t ≤ 2 ^ (e + 1) * c * h, V + t * (V / (2 * (c * h))) ≤ 2 * x t := by
    intro t
    induction t with
    | zero => intro _; simpa using h0
    | succ t ih =>
      intro ht
      have h1 := ih (by omega)
      have h2 := hcon t (by omega)
      have h3 : (0 : ℝ) ≤ t * (V / (2 * (c * h))) := by positivity
      have h4 := hrec t (by omega) h2.le
      have h5 : V / 2 / (c * h) ≤ x t / (c * h) := by gcongr; linarith
      have h6 : G ≤ V / (4 * (c * h)) := by rw [le_div_iff₀ (by positivity)]; linarith
      have h7 : V / 2 / (c * h) = V / (4 * (c * h)) + V / (4 * (c * h)) := by field_simp; ring
      have h8 : V / (2 * (c * h)) = V / (4 * (c * h)) + V / (4 * (c * h)) := by field_simp; ring
      push_cast
      rw [add_mul, one_mul]
      linarith
  have h1 := key _ le_rfl
  have h2 := hcon _ le_rfl
  have h3 : ((2 ^ (e + 1) * c * h : ℕ) : ℝ) * (V / (2 * (c * h))) = 2 ^ e * V := by
    push_cast; field_simp; ring
  rw [h3] at h1
  linarith

/-- The sum over the doubling intervals in the growth estimate. -/
theorem climb {e c h0 : ℕ} (hc : 0 < c) (hh : 0 < h0) {V : ℕ → ℝ} {G : ℝ} (hV : ∀ j, 0 < V j)
    (hVV : ∀ j, V (j + 1) ≤ 2 ^ e * V j) (J : ℕ)
    (hG : ∀ j < J, 4 * (c * (2 ^ (j + 1) * h0 : ℕ) : ℝ) * G ≤ V j) (x : ℕ → ℝ)
    (hrec : ∀ t < 2 ^ (e + 2) * c * (2 ^ J * h0), ∀ j ≤ J, 2 * x t ≤ V j →
      x t + x t / (c * (2 ^ j * h0 : ℕ)) - G ≤ x (t + 1))
    (hx : V 0 ≤ 2 * x 0) : ∃ t ≤ 2 ^ (e + 2) * c * (2 ^ J * h0), V J ≤ 2 * x t := by
  induction J with
  | zero => exact ⟨0, Nat.zero_le _, hx⟩
  | succ J ih =>
    have hsplit : 2 ^ (e + 2) * c * (2 ^ (J + 1) * h0) =
        2 ^ (e + 1) * c * (2 ^ (J + 1) * h0) + 2 ^ (e + 2) * c * (2 ^ J * h0) := by ring
    obtain ⟨t1, ht1, h1⟩ := ih (fun j hj => hG j (by omega))
      (fun t ht j hj h => hrec t (by omega) j (by omega) h)
    obtain ⟨t2, ht2, h2⟩ := climb_stage hc (h := 2 ^ (J + 1) * h0) (by positivity) (hV J) (hVV J)
      (hG J (by omega)) (x := fun t => x (t1 + t))
      (fun t ht h => hrec (t1 + t) (by omega) (J + 1) le_rfl h) h1
    exact ⟨t1 + t2, by omega, h2⟩

variable {d : ℕ}

/-- The number of vertices in a box of the shape of `reg lo hi` cut down to sides at most `h`. -/
def cutVol (lo hi : Fin d → ℕ) (h : ℕ) : ℕ := ∏ i, min h (hi i - lo i)

theorem cutVol_pos {lo hi : Fin d → ℕ} (hlo : ∀ i, lo i < hi i) {h : ℕ} (hh : 0 < h) :
    0 < cutVol lo hi h := Finset.prod_pos fun i _ => by have := hlo i; omega

theorem cutVol_two_mul (lo hi : Fin d → ℕ) (h : ℕ) :
    cutVol lo hi (2 * h) ≤ 2 ^ d * cutVol lo hi h := by
  unfold cutVol
  calc ∏ i, min (2 * h) (hi i - lo i) ≤ ∏ i, 2 * min h (hi i - lo i) :=
        Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun i _ => by omega
    _ = _ := by rw [Finset.prod_mul_distrib]; simp

theorem cutVol_mono (lo hi : Fin d → ℕ) : Monotone (cutVol lo hi) := fun _ _ hab =>
  Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun _ _ => min_le_min_right _ hab

theorem cutVol_eq_card {lo hi : Fin d → ℕ} {h : ℕ} (hh : ∀ i, hi i - lo i ≤ h) :
    cutVol lo hi h = (reg lo hi).card := by
  rw [card_reg]
  exact Finset.prod_congr rfl fun i _ => min_eq_right (hh i)

/-- The constant of the cut estimate. -/
def cutConst (d : ℕ) : ℕ := d * 2 ^ (d + 1)

variable {N : Fin d → ℕ} {s : Vertex d} {g : ℕ → ℕ} {σ : Strategy d}

/-- The growth step in the proof of (5). -/
theorem burning_outer_le {U : Finset (Vertex d)} (hU : U ⊆ box N) (t : ℕ) :
    (burning N s σ t ∩ U).card + (outer U (burning N s σ t ∩ U)).card ≤
      (burning N s σ (t + 1) ∩ U).card + (defended σ t).card := by
  rw [← Finset.card_union_of_disjoint]
  · refine (Finset.card_le_card (t := (burning N s σ (t + 1) ∩ U) ∪ defended σ t) ?_).trans
      (Finset.card_union_le _ _)
    intro w hw
    rcases Finset.mem_union.1 hw with h | h
    · rw [Finset.mem_inter] at h
      exact Finset.mem_union_left _ (Finset.mem_inter.2 ⟨burning_mono (Nat.le_succ t) h.1, h.2⟩)
    · obtain ⟨h1, _, v, hv, hvw⟩ := mem_outer.1 h
      by_cases hD : w ∈ defended σ t
      · exact Finset.mem_union_right _ hD
      · exact Finset.mem_union_left _ (Finset.mem_inter.2
          ⟨burning_step (Finset.mem_inter.1 hv).1 hvw (hU h1) hD, h1⟩)
  · exact Finset.disjoint_left.2 fun w h1 h2 => (mem_outer.1 h2).2.1 h1

/-- The erosion step in the proof of (5). -/
theorem unburnt_inner_le {U : Finset (Vertex d)} (hU : U ⊆ box N) (t : ℕ) :
    (U \ burning N s σ (t + 1)).card + (inner U (U \ burning N s σ t)).card ≤
      (U \ burning N s σ t).card + (defended σ t).card := by
  have h1 : (U \ burning N s σ (t + 1)) ∪ (inner U (U \ burning N s σ t)) ⊆
      U \ burning N s σ t := by
    refine Finset.union_subset ?_ fun v hv => (mem_inner.1 hv).1
    exact Finset.sdiff_subset_sdiff le_rfl (burning_mono (Nat.le_succ t))
  have h2 : (U \ burning N s σ (t + 1)) ∩ (inner U (U \ burning N s σ t)) ⊆ defended σ t := by
    intro v hv
    rw [Finset.mem_inter, Finset.mem_sdiff, mem_inner] at hv
    obtain ⟨⟨hvU, hvB⟩, _, w, hw, hwB, hvw⟩ := hv
    by_contra hD
    have hwb : w ∈ burning N s σ t := by
      by_contra h; exact hwB (Finset.mem_sdiff.2 ⟨hw, h⟩)
    exact hvB (burning_step hwb hvw.symm (hU hvU) hD)
  rw [← Finset.card_union_add_card_inter]
  exact add_le_add (Finset.card_le_card h1) (Finset.card_le_card h2)

/-- **Burning of a patch.** The two time estimates in the proof of (5), one after the other. -/
theorem patch_burn (hd : 0 < d) {lo hi : Fin d → ℕ} (hlo : ∀ i, lo i < hi i)
    (hU : reg lo hi ⊆ box N) {h0 J : ℕ} (hh : 0 < h0) (hJ : ∀ i, hi i - lo i ≤ 2 ^ J * h0)
    {G : ℝ} {t0 : ℕ}
    (hD : ∀ t < t0 + 2 * (2 ^ (d + 2) * cutConst d * (2 ^ J * h0)), ((defended σ t).card : ℝ) ≤ G)
    (hG : ∀ j < J, 4 * (cutConst d * (2 ^ (j + 1) * h0 : ℕ) : ℝ) * G ≤ cutVol lo hi (2 ^ j * h0))
    (h0' : cutVol lo hi h0 ≤ 2 * (burning N s σ t0 ∩ reg lo hi).card) :
    2 * (reg lo hi \ burning N s σ (t0 + 2 * (2 ^ (d + 2) * cutConst d * (2 ^ J * h0)))).card ≤
      cutVol lo hi h0 := by
  set U := reg lo hi with hUdef
  set S := 2 ^ (d + 2) * cutConst d * (2 ^ J * h0) with hS
  have hc : 0 < cutConst d := by unfold cutConst; positivity
  have hVpos : ∀ j, (0 : ℝ) < cutVol lo hi (2 ^ j * h0) := fun j => by
    exact_mod_cast cutVol_pos hlo (by positivity)
  have hV2 : ∀ j, (cutVol lo hi (2 ^ (j + 1) * h0) : ℝ) ≤ 2 ^ d * cutVol lo hi (2 ^ j * h0) := by
    intro j
    have := cutVol_two_mul lo hi (2 ^ j * h0)
    rw [← mul_assoc, ← pow_succ'] at this
    exact_mod_cast this
  have hcut : ∀ (k b h : ℕ), 0 < h → k ≤ cutConst d * h * b → (k : ℝ) / (cutConst d * h) ≤ b := by
    intro k b h hpos hk
    rw [div_le_iff₀ (by positivity)]
    calc (k : ℝ) ≤ (cutConst d * h * b : ℕ) := by exact_mod_cast hk
      _ = _ := by push_cast; ring
  obtain ⟨t1, ht1, h1⟩ := climb (e := d) hc hh hVpos hV2 J hG
    (fun t => ((burning N s σ (t0 + t) ∩ U).card : ℝ)) (fun t ht j _ hj => by
      have h2 := burning_outer_le (s := s) (σ := σ) hU (t0 + t)
      have h3 := cut_outer (A := burning N s σ (t0 + t) ∩ U) Finset.inter_subset_right
        (h := 2 ^ j * h0) (Nat.one_le_iff_ne_zero.2 (by positivity)) (by exact_mod_cast hj)
      have h4 := hcut _ _ _ (by positivity) h3
      have h5 := hD (t0 + t) (by omega)
      have h6 : ((burning N s σ (t0 + t) ∩ U).card : ℝ)
          + (outer U (burning N s σ (t0 + t) ∩ U)).card
        ≤ (burning N s σ (t0 + t + 1) ∩ U).card + (defended σ (t0 + t)).card := by exact_mod_cast h2
      rw [add_assoc] at h6
      linarith) (by
      simp only [pow_zero, one_mul, add_zero]
      exact_mod_cast h0')
  have hUJ : cutVol lo hi (2 ^ J * h0) = U.card := cutVol_eq_card hJ
  have hsplit : ∀ t, (U \ burning N s σ t).card + (burning N s σ t ∩ U).card = U.card := fun t => by
    rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter _ _
  obtain ⟨t2, ht2, h2⟩ := fall (e := d) hc hh hVpos hV2 J hG
    (fun t => ((U \ burning N s σ (t0 + t1 + t)).card : ℝ)) (fun t ht j _ hj => by
      have h2 := unburnt_inner_le (s := s) (σ := σ) hU (t0 + t1 + t)
      have h3 := cut_inner (A := U \ burning N s σ (t0 + t1 + t)) Finset.sdiff_subset
        (h := 2 ^ j * h0) (Nat.one_le_iff_ne_zero.2 (by positivity)) (by exact_mod_cast hj)
      have h4 := hcut _ _ _ (by positivity) h3
      have h5 := hD (t0 + t1 + t) (by omega)
      have h6 : ((U \ burning N s σ (t0 + t1 + t + 1)).card : ℝ) +
        (inner U (U \ burning N s σ (t0 + t1 + t))).card
        ≤ (U \ burning N s σ (t0 + t1 + t)).card + (defended σ (t0 + t1 + t)).card := by
          exact_mod_cast h2
      rw [add_assoc (t0 + t1)] at h6
      linarith) (by
      have h3 := hsplit (t0 + t1)
      rw [hUJ] at h1 ⊢
      have h4 : ((U \ burning N s σ (t0 + t1)).card : ℝ) + (burning N s σ (t0 + t1) ∩ U).card
        = U.card := by exact_mod_cast h3
      simp only [add_zero] at *
      linarith)
  have h3 : 2 * (U \ burning N s σ (t0 + t1 + t2)).card ≤ cutVol lo hi (2 ^ 0 * h0) := by
    exact_mod_cast h2
  rw [pow_zero, one_mul] at h3
  refine le_trans (Nat.mul_le_mul_left 2 (Finset.card_le_card ?_)) h3
  exact Finset.sdiff_subset_sdiff le_rfl (burning_mono (by omega))

end SharpClassificationSavingProfilesUnrestricted
