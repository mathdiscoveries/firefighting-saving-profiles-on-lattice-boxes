/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpClassificationSavingProfilesUnrestricted.Density
public import Mathlib.Data.Finset.Powerset

/-!
# Balls and spheres around endpoints and interior points

Section 2 of the written proof. Let `h` be smaller than the side in coordinate `a`, and let the
centre be an endpoint in every coordinate outside `J`. Then the sphere of radius `h` has at most
`2 ^ |J|` times as many vertices as the corner layer `h`. If also `|J| ≤ h` and there is room for
`h` steps in both directions in every coordinate of `J`, then the ball of radius `h` has at least
`2 ^ |J|` times as many vertices as the corner ball of radius `h - |J|`.
-/

@[expose] public section

namespace SharpClassificationSavingProfilesUnrestricted

open Filter Topology MeasureTheory Asymptotics
open scoped Classical ENNReal BoundedContinuousFunction

variable {d : ℕ}

/-- The upper bound for spheres in Section 2, by absolute displacements and signs. -/
theorem card_sphere_le {N : Fin d → ℕ} {p : Vertex d} (hp : p ∈ box N) (J : Finset (Fin d))
    {h : ℕ} (hJ : ∀ i ∉ J, p i = 0 ∨ p i + 1 = N i) {a : Fin d} (ha : h < N a) :
    ((box N).filter fun v => nd p v = h).card ≤ 2 ^ J.card * lay N a h := by
  rw [← layerCount_eq_lay ha, ← Finset.card_powerset, layerCount, ← Finset.card_product]
  rw [mem_box] at hp
  refine Finset.card_le_card_of_injOn
    (fun v => (J.filter fun i => v i < p i, fun i => (p i - v i) + (v i - p i))) ?_ ?_
  · intro v hv
    simp only [Finset.mem_coe, Finset.mem_filter, mem_box, Finset.mem_product,
      Finset.mem_powerset] at *
    refine ⟨Finset.filter_subset _ _, fun i => ?_, hv.2⟩
    have := hv.1 i
    have := hp i
    omega
  · intro v hv w hw hvw
    simp only [Finset.mem_coe, Finset.mem_filter, mem_box] at hv hw
    simp only [Prod.mk.injEq] at hvw
    funext i
    have h1 := congrFun hvw.2 i
    have h2 := hv.1 i
    have h3 := hw.1 i
    by_cases hi : i ∈ J
    · have h4 := Finset.ext_iff.1 hvw.1 i
      simp only [Finset.mem_filter, hi, true_and] at h4
      by_cases h5 : v i < p i
      · have := h4.1 h5; omega
      · have : ¬ w i < p i := fun h => h5 (h4.2 h)
        omega
    · rcases hJ i hi with h4 | h4 <;> omega

/-- The lower bound for balls in Section 2, by raising the coordinates in `J` and giving them signs.
-/
theorem le_card_ball {N : Fin d → ℕ} {p : Vertex d} (hp : p ∈ box N) (J : Finset (Fin d))
    {h : ℕ} (hJ : ∀ i ∈ J, h ≤ p i ∧ p i + h < N i) (hJ' : ∀ i ∉ J, p i = 0 ∨ p i + 1 = N i)
    {a : Fin d} (ha : h < N a) (hq : J.card ≤ h) :
    2 ^ J.card * ray N a (h - J.card) ≤ ((box N).filter fun v => nd p v ≤ h).card := by
  rw [← ballCount_eq_ray (by omega), ← Finset.card_powerset, ballCount, ← Finset.card_product]
  rw [mem_box] at hp
  refine Finset.card_le_card_of_injOn (fun x i => if i ∈ J then
      (if i ∈ x.1 then p i - (x.2 i + 1) else p i + (x.2 i + 1))
      else (if p i = 0 then x.2 i else p i - x.2 i)) ?_ ?_
  · rintro ⟨A, w⟩ hw
    simp only [Finset.mem_coe, Finset.mem_filter, mem_box, Finset.mem_product,
      Finset.mem_powerset] at *
    obtain ⟨hA, hwb, hws⟩ := hw
    have hwi : ∀ i, w i ≤ h - J.card := fun i =>
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hws
    have hJp : ∀ i ∈ J, 1 ≤ J.card := fun i hi => Finset.card_pos.2 ⟨i, hi⟩
    refine ⟨fun i => ?_, ?_⟩
    · have h1 := hwi i
      have h2 := hp i
      have h3 := hwb i
      by_cases hi : i ∈ J
      · have := hJp i hi
        have := hJ i hi
        simp only [hi, ite_true]
        split_ifs <;> omega
      · simp only [hi, ite_false]
        split_ifs <;> omega
    · have hsum : ∑ i, (w i + if i ∈ J then 1 else 0) ≤ h := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const]
        simp only [smul_eq_mul, mul_one]
        omega
      refine le_trans (Finset.sum_le_sum fun i _ => ?_) hsum
      by_cases hi : i ∈ J
      · simp only [hi, ite_true]
        split_ifs <;> omega
      · simp only [hi, ite_false]
        split_ifs <;> omega
  · rintro ⟨A, w⟩ hw ⟨A', w'⟩ hw' hEq
    simp only [Finset.mem_coe, Finset.mem_filter, mem_box, Finset.mem_product,
      Finset.mem_powerset] at hw hw'
    have hb : ∀ (w : Vertex d), ∑ i, w i ≤ h - J.card → ∀ i ∈ J, w i + 1 ≤ h := fun w hw i hi => by
      have h1 : w i ≤ ∑ i, w i :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have h2 : 1 ≤ J.card := Finset.card_pos.2 ⟨i, hi⟩
      omega
    have key : ∀ i, (i ∈ A ↔ i ∈ A') ∧ w i = w' i := by
      intro i
      have h1 := congrFun hEq i
      simp only at h1
      by_cases hi : i ∈ J
      · have h2 := hb w hw.2.2 i hi
        have h3 := hb w' hw'.2.2 i hi
        have h4 := hJ i hi
        simp only [hi, ite_true] at h1
        split_ifs at h1 with h5 h6 h6 <;> simp only [h5, h6, true_and] <;> omega
      · have h5 : i ∉ A := fun h => hi (hw.1 h)
        have h6 : i ∉ A' := fun h => hi (hw'.1 h)
        refine ⟨iff_of_false h5 h6, ?_⟩
        simp only [hi, ite_false] at h1
        have h7 := hw.2.1 i
        have h8 := hw'.2.1 i
        rcases hJ' i hi with h9 | h9 <;> split_ifs at h1 <;> omega
    exact Prod.ext (Finset.ext fun i => (key i).1) (funext fun i => (key i).2)

end SharpClassificationSavingProfilesUnrestricted
