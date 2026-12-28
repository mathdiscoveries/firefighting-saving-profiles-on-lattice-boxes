/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpClassificationSavingProfilesUnrestricted.Process

/-!
# A cut estimate that does not depend on the shape of the box

Section 3 of the written proof bounds both boundaries of a cut of a box from below by counting
paths with a fixed displacement. This file proves the same estimate, `cut_outer` for the vertices
just outside a set and `cut_inner` for the vertices just inside.
-/

@[expose] public section

namespace SharpClassificationSavingProfilesUnrestricted

open scoped Classical

variable {d : ℕ}

/-- The vertices of `A` that are adjacent to a vertex of `U` outside `A`. -/
noncomputable def inner (U A : Finset (Vertex d)) : Finset (Vertex d) :=
  A.filter fun v => ∃ w ∈ U, w ∉ A ∧ Adj v w

theorem mem_inner {U A : Finset (Vertex d)} {v : Vertex d} :
    v ∈ inner U A ↔ v ∈ A ∧ ∃ w ∈ U, w ∉ A ∧ Adj v w := by simp [inner]

/-- The path counting step of the cut estimate. -/
theorem cut_core {lo hi : Fin d → ℕ} {A : Finset (Vertex d)} (hA : A ⊆ reg lo hi) {h : ℕ}
    (hc : 2 * A.card ≤ ∏ i, min h (hi i - lo i)) (B : ℕ)
    (hB : ∀ δ : Fin d → ℤ, (A.filter fun p => ∃ q ∈ reg lo hi, q ∉ A ∧
      ∀ i, (q i : ℤ) = p i + δ i).card ≤ (∑ i, (δ i).natAbs) * B) :
    A.card ≤ d * 2 ^ (d + 1) * h * B := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨p0, hp0⟩
  · simp
  set m : Fin d → ℕ := fun i => min h (hi i - lo i) with hm
  have hAc : 0 < A.card := Finset.card_pos.2 ⟨p0, hp0⟩
  have hVpos : 0 < ∏ i, m i := lt_of_lt_of_le (by omega) hc
  have hmpos : ∀ i, 0 < m i := fun i =>
    Nat.pos_of_ne_zero fun h0 => hVpos.ne' (Finset.prod_eq_zero (Finset.mem_univ i) h0)
  set Δ : Finset (Fin d → ℤ) :=
    Fintype.piFinset fun i => Finset.Icc (-((m i : ℤ) - 1)) ((m i : ℤ) - 1) with hΔ
  have hΔc : Δ.card ≤ 2 ^ d * ∏ i, m i := by
    rw [hΔ, Fintype.card_piFinset]
    calc ∏ i, (Finset.Icc (-((m i : ℤ) - 1)) ((m i : ℤ) - 1)).card
        ≤ ∏ i : Fin d, 2 * m i := Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun i _ => by
          rw [Int.card_Icc]; have := hmpos i; omega
      _ = _ := by rw [Finset.prod_mul_distrib]; simp
  let R : Vertex d → (Fin d → ℤ) → Prop := fun p δ =>
    ∃ q ∈ reg lo hi, q ∉ A ∧ ∀ i, (q i : ℤ) = p i + δ i
  -- each point of `A` sees many displacements that leave `A`
  have h1 : ∀ p ∈ A, ∏ i, m i ≤ 2 * (Δ.filter fun δ => R p δ).card := by
    intro p hp
    have hpR := mem_reg.1 (hA hp)
    set c : Fin d → ℕ := fun i => min (p i) (hi i - m i) with hcdef
    set K := reg c (fun i => c i + m i) with hK
    have hKc : K.card = ∏ i, m i := by rw [hK, card_reg]; simp
    have hKsub : (K \ A).card ≤ (Δ.filter fun δ => R p δ).card := by
      refine Finset.card_le_card_of_injOn (fun q i => (q i : ℤ) - p i) ?_ ?_
      · intro q hq
        rw [Finset.mem_coe, Finset.mem_sdiff] at hq
        have hqK := mem_reg.1 hq.1
        rw [Finset.mem_coe, Finset.mem_filter]
        have hmi : ∀ i, m i ≤ hi i - lo i := fun i => min_le_right _ _
        refine ⟨?_, q, mem_reg.2 fun i => ?_, hq.2, fun i => by ring⟩
        · rw [hΔ, Fintype.mem_piFinset]
          intro i
          rw [Finset.mem_Icc]
          have := hqK i; have := hpR i; have := hmi i
          simp only [hcdef] at *
          omega
        · have := hqK i; have := hpR i; have := hmi i
          simp only [hcdef] at *
          omega
      · intro q _ q' _ hqq
        funext i
        have := congrFun hqq i
        simp only at this
        omega
    have h5 := Finset.le_card_sdiff A K
    have h6 : 2 * A.card ≤ K.card := by rw [hKc]; exact hc
    rw [← hKc]
    omega
  have h2 : A.card * ∏ i, m i ≤ 2 * ∑ p ∈ A, (Δ.filter fun δ => R p δ).card := by
    rw [Finset.mul_sum, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum h1
  have h3 : ∑ p ∈ A, (Δ.filter fun δ => R p δ).card = ∑ δ ∈ Δ, (A.filter fun p => R p δ).card :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R
  have h4 : ∑ δ ∈ Δ, (A.filter fun p => R p δ).card ≤ Δ.card * (d * h * B) := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun δ hδ => (hB δ).trans (Nat.mul_le_mul_right _ ?_)
    calc ∑ i, (δ i).natAbs ≤ ∑ _i : Fin d, h := Finset.sum_le_sum fun i _ => by
          have := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hδ i)
          have h5 : m i ≤ h := min_le_left _ _
          omega
      _ = d * h := by simp
  refine Nat.le_of_mul_le_mul_right ?_ hVpos
  calc A.card * ∏ i, m i ≤ 2 * (Δ.card * (d * h * B)) := by rw [h3] at h2; omega
    _ ≤ 2 * ((2 ^ d * ∏ i, m i) * (d * h * B)) := by gcongr
    _ = d * 2 ^ (d + 1) * h * B * ∏ i, m i := by ring

/-- The cut estimate of Section 3 for the vertices outside the set. -/
theorem cut_outer {lo hi : Fin d → ℕ} {A : Finset (Vertex d)} (hA : A ⊆ reg lo hi) {h : ℕ}
    (_h1 : 1 ≤ h) (hc : 2 * A.card ≤ ∏ i, min h (hi i - lo i)) :
    A.card ≤ d * 2 ^ (d + 1) * h * (outer (reg lo hi) A).card := by
  refine cut_core hA hc _ fun δ => ?_
  exact card_blocked_le _ δ rfl (fun _ => A) _
    (fun _ _ v hv w hw hvw hwA => mem_outer.2 ⟨hw, hwA, v, hv, hvw⟩) fun _ _ => hA

/-- The cut estimate of Section 3 for the vertices inside the set. -/
theorem cut_inner {lo hi : Fin d → ℕ} {A : Finset (Vertex d)} (hA : A ⊆ reg lo hi) {h : ℕ}
    (_h1 : 1 ≤ h) (hc : 2 * A.card ≤ ∏ i, min h (hi i - lo i)) :
    A.card ≤ d * 2 ^ (d + 1) * h * (inner (reg lo hi) A).card := by
  refine cut_core hA hc _ fun δ => ?_
  have h2 := card_blocked_le (lo := lo) (hi := hi) _ (fun i => -δ i) rfl
    (fun _ => reg lo hi \ A) (inner (reg lo hi) A)
    (fun _ _ v hv w hw hvw hwA => by
      rw [Finset.mem_sdiff] at hv hwA
      refine mem_inner.2 ⟨by tauto, v, hv.1, hv.2, hvw.symm⟩) fun _ _ => Finset.sdiff_subset
  simp only [Int.natAbs_neg] at h2
  refine le_trans ?_ h2
  refine Finset.card_le_card_of_forall_subsingleton
    (fun p q => ∀ i, (q i : ℤ) = p i + δ i) ?_ ?_
  · intro p hp
    obtain ⟨hpA, q, hq, hqA, hqe⟩ := Finset.mem_filter.1 hp
    refine ⟨q, Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨hq, hqA⟩, p, hA hpA, ?_, ?_⟩, hqe⟩
    · simp [hpA]
    · intro i; rw [hqe i]; ring
  · intro q _ p hp p' hp'
    funext i
    have h1 := hp.2 i
    have h2 := hp'.2 i
    omega

end SharpClassificationSavingProfilesUnrestricted
