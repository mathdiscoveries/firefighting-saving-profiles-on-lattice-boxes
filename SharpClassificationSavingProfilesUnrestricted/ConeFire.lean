/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpClassificationSavingProfilesUnrestricted.Cone

/-!
# Growth of the fire in a cone

The recurrence (14) of the written proof in summed form, and its consequences for a legal strategy
and a cone with `f` free coordinates that fits in the box through norm `l`. If `d ≥ 3` and at most
`d + f - 2` vertices are defended per turn, then for `2 ≤ t ≤ l` the lower bound `coneMass` for the
layer `t`, taken at the allowance `d + f - 2`, is at least `t - 1`, and `4 |B_t| ≥ t²`, which is the
quadratic bound (19). If `d ≥ 1` and at most `d - 1` vertices are defended per turn, then every
layer of the cone through `l` has a burning vertex.
-/

@[expose] public section

namespace SharpClassificationSavingProfilesUnrestricted

open scoped Classical

variable {d : ℕ}

/-- The cone at `s` with signs `sg` and free coordinates `Fr` stays in the box through norm `l`. -/
structure Fits (N : Fin d → ℕ) (s : Vertex d) (Fr : Finset (Fin d)) (sg : Fin d → ℤ) (l : ℕ) :
    Prop where
  mem : ∀ i, s i < N i
  free : ∀ i ∈ Fr, l ≤ s i ∧ s i + l < N i
  sign : ∀ i, (sg i = 1 ∧ s i + l < N i) ∨ (sg i = -1 ∧ l ≤ s i)

/-- The vertex of the box at displacement `x` from `s`, with signs `sg`. -/
def pos (s : Vertex d) (sg : Fin d → ℤ) (x : Fin d → ℤ) : Vertex d :=
  fun i => ((s i : ℤ) + sg i * x i).toNat

section fits
variable {N : Fin d → ℕ} {s : Vertex d} {Fr : Finset (Fin d)} {sg : Fin d → ℤ} {l : ℕ}

theorem Fits.pos_spec (h : Fits N s Fr sg l) {t : ℕ} (ht : t ≤ l) {x : Fin d → ℤ}
    (hx : x ∈ cone Fr t) (i : Fin d) :
    ((pos s sg x i : ℕ) : ℤ) = s i + sg i * x i ∧ pos s sg x i < N i := by
  obtain ⟨h1, h2⟩ := mem_cone.1 hx
  have h3 := natAbs_le_of_sum h2 i
  have h4 := h.mem i
  unfold pos
  by_cases hi : i ∈ Fr
  · have h5 := h.free i hi
    rcases h.sign i with ⟨h6, _⟩ | ⟨h6, _⟩ <;> rw [h6] <;> omega
  · have h5 := h1 i hi
    rcases h.sign i with ⟨h6, h7⟩ | ⟨h6, h7⟩ <;> rw [h6] <;> omega

theorem Fits.pos_mem_box (h : Fits N s Fr sg l) {t : ℕ} (ht : t ≤ l) {x : Fin d → ℤ}
    (hx : x ∈ cone Fr t) : pos s sg x ∈ box N :=
  mem_box.2 fun i => (h.pos_spec ht hx i).2

theorem Fits.pos_inj (h : Fits N s Fr sg l) {t t' : ℕ} (ht : t ≤ l) (ht' : t' ≤ l)
    {x y : Fin d → ℤ} (hx : x ∈ cone Fr t) (hy : y ∈ cone Fr t')
    (hxy : pos s sg x = pos s sg y) : x = y := by
  funext i
  have h1 := (h.pos_spec ht hx i).1
  have h2 := (h.pos_spec ht' hy i).1
  rw [hxy] at h1
  rcases h.sign i with ⟨h6, _⟩ | ⟨h6, _⟩ <;> rw [h6] at h1 h2 <;> omega

theorem Fits.pos_adj (h : Fits N s Fr sg l) {t : ℕ} (ht : t + 1 ≤ l) {x y : Fin d → ℤ}
    (hx : x ∈ cone Fr t) (hy : y ∈ cone Fr (t + 1)) (hxy : Step x y) :
    Adj (pos s sg x) (pos s sg y) := by
  obtain ⟨i, h1, h2⟩ := hxy
  refine ⟨i, ?_, fun j hj => by simp only [pos, h2 j hj]⟩
  have h3 := (h.pos_spec (by omega) hx i).1
  have h4 := (h.pos_spec ht hy i).1
  rcases h.sign i with ⟨h6, _⟩ | ⟨h6, _⟩ <;> rw [h6] at h3 h4 <;> omega

theorem cone_disjoint {t t' : ℕ} (h : t ≠ t') : Disjoint (cone Fr t) (cone Fr t') := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  exact h ((mem_cone.1 hx).2.symm.trans (mem_cone.1 hx').2)

variable {g : ℕ → ℕ} {σ : Strategy d}

/-- The displacements of norm `t` in the cone whose vertices burn after `t` spreads. -/
noncomputable def fireLayer (N : Fin d → ℕ) (s : Vertex d) (σ : Strategy d)
    (Fr : Finset (Fin d)) (sg : Fin d → ℤ) (t : ℕ) : Finset (Fin d → ℤ) :=
  (cone Fr t).filter fun x => pos s sg x ∈ burning N s σ t

/-- The displacements of norm `t + 1` in the cone whose vertices are defended by turn `t`. -/
noncomputable def wallLayer (s : Vertex d) (σ : Strategy d)
    (Fr : Finset (Fin d)) (sg : Fin d → ℤ) (t : ℕ) : Finset (Fin d → ℤ) :=
  (cone Fr (t + 1)).filter fun x => pos s sg x ∈ defended σ t

theorem fireLayer_subset (t : ℕ) : fireLayer N s σ Fr sg t ⊆ cone Fr t := Finset.filter_subset _ _

theorem Fits.fireLayer_zero (_h : Fits N s Fr sg l) : fireLayer N s σ Fr sg 0 = {0} := by
  have h0 : pos s sg 0 = s := by funext i; simp [pos]
  rw [fireLayer, cone_zero, Finset.filter_singleton, ite_eq_left]
  rw [h0]; exact ignition_mem_burning 0

theorem Fits.card_up_le (h : Fits N s Fr sg l) {t : ℕ} (ht : t + 1 ≤ l) :
    (up Fr t (fireLayer N s σ Fr sg t)).card ≤
      (fireLayer N s σ Fr sg (t + 1)).card + (wallLayer s σ Fr sg t).card := by
  refine (Finset.card_le_card fun y hy => ?_).trans (Finset.card_union_le _ _)
  obtain ⟨hyc, x, hx, hxy⟩ := mem_up.1 hy
  obtain ⟨hxc, hxB⟩ := Finset.mem_filter.1 hx
  rw [Finset.mem_union]
  by_cases hD : pos s sg y ∈ defended σ t
  · exact Or.inr (Finset.mem_filter.2 ⟨hyc, hD⟩)
  · exact Or.inl (Finset.mem_filter.2 ⟨hyc,
      burning_step hxB (h.pos_adj ht hxc hyc hxy) (h.pos_mem_box ht hyc) hD⟩)

/-- Used in place of the count `Y_t` of advance defences in (14). -/
theorem Fits.sum_wall_le (h : Fits N s Fr sg l) {k : ℕ} (hσ : IsLegal N s (fun _ => k) σ) {t : ℕ}
    (ht : t ≤ l) : ∑ j ∈ Finset.range t, (wallLayer s σ Fr sg j).card ≤ k * t := by
  rcases Nat.eq_zero_or_pos t with rfl | htpos
  · simp
  have hdis : ∀ i ∈ Finset.range t, ∀ j ∈ Finset.range t, i ≠ j →
      Disjoint (wallLayer s σ Fr sg i) (wallLayer s σ Fr sg j) := fun i _ j _ hij =>
    Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
      (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) (cone_disjoint (by omega)))
  rw [← Finset.card_biUnion hdis]
  have hle := hσ.card_defended (t - 1)
  have he : t - 1 + 1 = t := by omega
  rw [he, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm] at hle
  refine le_trans ?_ hle
  refine Finset.card_le_card_of_injOn (pos s sg) ?_ ?_
  · intro x hx
    obtain ⟨j, hj, hx⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hx)
    have := Finset.mem_range.1 hj
    exact Finset.mem_coe.2 (defended_mono (by omega) (Finset.mem_filter.1 hx).2)
  · intro x hx y hy hxy
    obtain ⟨j, hj, hx⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hx)
    obtain ⟨j', hj', hy⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hy)
    have := Finset.mem_range.1 hj
    have := Finset.mem_range.1 hj'
    exact h.pos_inj (t := j + 1) (t' := j' + 1) (by omega) (by omega) (Finset.mem_filter.1 hx).1
      (Finset.mem_filter.1 hy).1 hxy

/-- The disjointness of the layers, used for (19). -/
theorem Fits.sum_fire_le (h : Fits N s Fr sg l) {t : ℕ} (ht : t ≤ l) :
    ∑ j ∈ Finset.range (t + 1), (fireLayer N s σ Fr sg j).card ≤ (burning N s σ t).card := by
  have hdis : ∀ i ∈ Finset.range (t + 1), ∀ j ∈ Finset.range (t + 1), i ≠ j →
      Disjoint (fireLayer N s σ Fr sg i) (fireLayer N s σ Fr sg j) := fun i _ j _ hij =>
    Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
      (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) (cone_disjoint hij))
  rw [← Finset.card_biUnion hdis]
  refine Finset.card_le_card_of_injOn (pos s sg) ?_ ?_
  · intro x hx
    obtain ⟨j, hj, hx⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hx)
    have := Finset.mem_range.1 hj
    exact Finset.mem_coe.2 (burning_mono (by omega) (Finset.mem_filter.1 hx).2)
  · intro x hx y hy hxy
    obtain ⟨j, hj, hx⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hx)
    obtain ⟨j', hj', hy⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hy)
    have := Finset.mem_range.1 hj
    have := Finset.mem_range.1 hj'
    exact h.pos_inj (t := j) (t' := j') (by omega) (by omega) (Finset.mem_filter.1 hx).1
      (Finset.mem_filter.1 hy).1 hxy

/-- A lower bound for the number of burning vertices in layer `t`: one, plus the excesses of the
earlier layers, minus `k t`. It takes the place of the number `m_t` of the written proof. -/
noncomputable def coneMass (N : Fin d → ℕ) (s : Vertex d) (σ : Strategy d) (Fr : Finset (Fin d))
    (sg : Fin d → ℤ) (k t : ℕ) : ℤ :=
  1 + ∑ j ∈ Finset.range t, (((up Fr j (fireLayer N s σ Fr sg j)).card : ℤ) -
    (fireLayer N s σ Fr sg j).card) - k * t

theorem coneMass_succ (k t : ℕ) : coneMass N s σ Fr sg k (t + 1) = coneMass N s σ Fr sg k t +
    (up Fr t (fireLayer N s σ Fr sg t)).card - (fireLayer N s σ Fr sg t).card - k := by
  unfold coneMass
  rw [Finset.sum_range_succ]
  push_cast
  ring

theorem Fits.coneMass_le (h : Fits N s Fr sg l) {k : ℕ} (hσ : IsLegal N s (fun _ => k) σ) {t : ℕ}
    (ht : t ≤ l) : coneMass N s σ Fr sg k t ≤ (fireLayer N s σ Fr sg t).card := by
  have key : ∀ t ≤ l, 1 + ∑ j ∈ Finset.range t, (((up Fr j (fireLayer N s σ Fr sg j)).card : ℤ) -
      (fireLayer N s σ Fr sg j).card) ≤ (fireLayer N s σ Fr sg t).card +
        ∑ j ∈ Finset.range t, ((wallLayer s σ Fr sg j).card : ℤ) := by
    intro t ht
    induction t with
    | zero => rw [h.fireLayer_zero]; simp
    | succ t ih =>
      have h1 := ih (by omega)
      have h2 := h.card_up_le (σ := σ) ht
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      omega
  have h1 := key t ht
  have h2 := h.sum_wall_le hσ ht
  have h3 : (∑ j ∈ Finset.range t, ((wallLayer s σ Fr sg j).card : ℤ)) ≤ k * t := by
    exact_mod_cast h2
  unfold coneMass
  omega

theorem Fits.coneMass_one (h : Fits N s Fr sg l) (k : ℕ) :
    (d : ℤ) + Fr.card - k ≤ coneMass N s σ Fr sg k 1 := by
  have h1 := up_zero Fr
  rw [coneMass_succ, h.fireLayer_zero]
  simp only [coneMass, Finset.range_zero, Finset.sum_empty, Finset.card_singleton]
  push_cast
  omega

/-- The induction for `f = 0` and `k = d - 1` in Section 9. -/
theorem Fits.fire_persists (h : Fits N s Fr sg l) (hd : 1 ≤ d)
    (hσ : IsLegal N s (fun _ => d - 1) σ) : ∀ t ≤ l, 1 ≤ coneMass N s σ Fr sg (d - 1) t := by
  intro t ht
  induction t with
  | zero => simp [coneMass]
  | succ t ih =>
    have h1 := ih (by omega)
    have h2 := h.coneMass_le hσ (show t ≤ l by omega)
    have h3 := up_one hd (fireLayer_subset (N := N) (s := s) (σ := σ) (Fr := Fr) (sg := sg) t)
      (by omega)
    rw [coneMass_succ]
    omega

theorem Fits.burning_lower (h : Fits N s Fr sg l) (hd : 1 ≤ d)
    (hσ : IsLegal N s (fun _ => d - 1) σ) : l + 1 ≤ (burning N s σ l).card := by
  refine le_trans ?_ (h.sum_fire_le le_rfl)
  calc l + 1 = ∑ _j ∈ Finset.range (l + 1), 1 := by simp
    _ ≤ _ := Finset.sum_le_sum fun j hj => by
        have hj' : j ≤ l := by have := Finset.mem_range.1 hj; omega
        have h1 := h.fire_persists hd hσ j hj'
        have h2 := h.coneMass_le hσ hj'
        omega

/-- The case distinction at the start of the growth argument in Section 8. -/
theorem up_large (hd : 3 ≤ d) (hx : ¬ (d = 3 ∧ Fr.card = 3)) {t : ℕ} {A : Finset (Fin d → ℤ)}
    (hA : A ⊆ cone Fr t) (h : d + Fr.card ≤ A.card + 1) :
    A.card + (d + Fr.card) ≤ (up Fr t A).card + 1 := by
  have hf : Fr.card ≤ d := by simpa using Finset.card_le_univ Fr
  rcases Nat.eq_zero_or_pos Fr.card with h1 | h1
  · have := up_one (by omega) hA (by omega)
    omega
  · have h3 := up_three (by omega) hA (by omega)
    by_cases h5 : 5 ≤ d
    · omega
    · by_cases h4 : d = 4
      · subst h4
        by_cases hF : Fr.card = 4
        · have := up_dim_four hA (by omega)
          omega
        · omega
      · obtain rfl : d = 3 := by omega
        rcases Nat.lt_or_ge Fr.card 2 with h2 | h2
        · omega
        · have := (up_dim_three hA).1 (by omega)
          omega

/-- The growth of `coneMass` in Section 8. -/
theorem Fits.coneMass_grow (h : Fits N s Fr sg l) (hd : 3 ≤ d)
    (hσ : IsLegal N s (fun _ => d + Fr.card - 2) σ) :
    ∀ t, 2 ≤ t → t ≤ l → (t : ℤ) - 1 ≤ coneMass N s σ Fr sg (d + Fr.card - 2) t := by
  have hf : Fr.card ≤ d := by simpa using Finset.card_le_univ Fr
  -- the first two layers
  have p2 : 2 ≤ l → (d : ℤ) + Fr.card - 1 ≤ coneMass N s σ Fr sg (d + Fr.card - 2) 2 := by
    intro hl
    have h1 := h.coneMass_one (σ := σ) (d + Fr.card - 2)
    have h2 := h.coneMass_le hσ (show 1 ≤ l by omega)
    have h3 := up_first_layer (fireLayer_subset (N := N) (s := s) (σ := σ) (Fr := Fr) (sg := sg) 1)
      (by omega)
    have h4 : coneMass N s σ Fr sg (d + Fr.card - 2) 2 = _ :=
      coneMass_succ (d + Fr.card - 2) 1
    omega
  by_cases hx : d = 3 ∧ Fr.card = 3
  · obtain ⟨rfl, hF⟩ := hx
    have hFu : Fr = Finset.univ := Finset.card_eq_iff_eq_univ Fr |>.1 (by simpa using hF)
    have key : ∀ t, 3 ≤ t → t ≤ l → max ((t : ℤ) - 1) 7 ≤
        coneMass N s σ Fr sg (3 + Fr.card - 2) t := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base =>
        intro hl
        have h1 := p2 (by omega)
        have h2 := h.coneMass_le hσ (show 2 ≤ l by omega)
        have hA := fireLayer_subset (N := N) (s := s) (σ := σ) (Fr := Fr) (sg := sg) 2
        have h3 : (fireLayer N s σ Fr sg 2).card + 6 ≤
            (up Fr 2 (fireLayer N s σ Fr sg 2)).card := by
          rw [hFu] at hA h2 ⊢
          exact up_radius_two hA (by rw [hFu] at h1; simp at h1 h2; omega)
        have h4 : coneMass N s σ Fr sg (3 + Fr.card - 2) 3 = _ :=
          coneMass_succ (3 + Fr.card - 2) 2
        push_cast at h1 ⊢
        omega
      | succ t ht ih =>
        intro hl
        have h1 := ih (by omega)
        have h2 := h.coneMass_le hσ (show t ≤ l by omega)
        have h3 := (up_dim_three (fireLayer_subset (N := N) (s := s) (σ := σ) (Fr := Fr)
          (sg := sg) t)).2 (by omega)
        rw [coneMass_succ]
        push_cast
        omega
    intro t h2 hl
    rcases Nat.lt_or_ge t 3 with h3 | h3
    · obtain rfl : t = 2 := by omega
      have := p2 hl
      push_cast at this ⊢
      omega
    · exact (le_max_left _ _).trans (key t h3 hl)
  · have key : ∀ t, 2 ≤ t → t ≤ l → max ((t : ℤ) - 1) (d + Fr.card - 1) ≤
        coneMass N s σ Fr sg (d + Fr.card - 2) t := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base =>
        intro hl
        have := p2 hl
        push_cast
        omega
      | succ t ht ih =>
        intro hl
        have h1 := ih (by omega)
        have h2 := h.coneMass_le hσ (show t ≤ l by omega)
        have h3 := up_large hd hx (fireLayer_subset (N := N) (s := s) (σ := σ) (Fr := Fr)
          (sg := sg) t) (by omega)
        rw [coneMass_succ]
        push_cast
        omega
    exact fun t h2 hl => (le_max_left _ _).trans (key t h2 hl)

/-- The quadratic bound (19). -/
theorem Fits.burning_quadratic (h : Fits N s Fr sg l) (hd : 3 ≤ d)
    (hσ : IsLegal N s (fun _ => d + Fr.card - 2) σ) {t : ℕ} (h2 : 2 ≤ t) (ht : t ≤ l) :
    t ^ 2 ≤ 4 * (burning N s σ t).card := by
  have h1 := h.sum_fire_le (σ := σ) ht
  rw [Finset.sum_range_succ', h.fireLayer_zero, Finset.card_singleton] at h1
  have h3 : ∑ j ∈ Finset.range t, j ≤
      ∑ j ∈ Finset.range t, (fireLayer N s σ Fr sg (j + 1)).card := by
    refine Finset.sum_le_sum fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    rcases Nat.eq_zero_or_pos j with h4 | h4
    · omega
    · have h5 := h.coneMass_grow hd hσ (j + 1) (by omega) (by omega)
      have h6 := h.coneMass_le hσ (show j + 1 ≤ l by omega)
      push_cast at h5
      omega
  have h4 := Finset.sum_range_id_mul_two t
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h2
  have h5 : 2 + m - 1 = m + 1 := by omega
  rw [h5] at h4
  nlinarith

end fits

end SharpClassificationSavingProfilesUnrestricted
