/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpClassificationSavingProfilesUnrestricted.Expansion
public import SharpClassificationSavingProfilesUnrestricted.Process

/-!
# Fire in a cone

The first part of Section 8 of the written proof. From the ignition a cone of integer
displacements is followed: free coordinates may move both ways, every other coordinate moves away
from the ignition in one prescribed direction. The number of burning vertices in the layers of the
cone is bounded from below by the expansion facts and the total number of defended vertices.
-/

@[expose] public section

namespace SharpClassificationSavingProfilesUnrestricted

open scoped Classical

variable {d : ℕ}

/-! ### The cone and its layers -/

/-- The displacements of norm `t` that are nonnegative outside `Fr`. -/
noncomputable def cone (Fr : Finset (Fin d)) (t : ℕ) : Finset (Fin d → ℤ) :=
  (Fintype.piFinset fun _ : Fin d => Finset.Icc (-(t : ℤ)) t).filter fun x =>
    (∀ i ∉ Fr, 0 ≤ x i) ∧ ∑ i, (x i).natAbs = t

theorem natAbs_le_of_sum {x : Fin d → ℤ} {t : ℕ} (h : ∑ i, (x i).natAbs = t) (i : Fin d) :
    (x i).natAbs ≤ t :=
  h ▸ Finset.single_le_sum (f := fun i => (x i).natAbs) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)

theorem mem_cone {Fr : Finset (Fin d)} {t : ℕ} {x : Fin d → ℤ} :
    x ∈ cone Fr t ↔ (∀ i ∉ Fr, 0 ≤ x i) ∧ ∑ i, (x i).natAbs = t := by
  rw [cone, Finset.mem_filter, and_iff_right_iff_imp]
  intro h
  rw [Fintype.mem_piFinset]
  intro i
  have := natAbs_le_of_sum h.2 i
  rw [Finset.mem_Icc]
  omega

/-- One unit step between displacements. -/
def Step (x y : Fin d → ℤ) : Prop :=
  ∃ i, (y i = x i + 1 ∨ y i = x i - 1) ∧ ∀ j, j ≠ i → y j = x j

/-- The successors `ΓA` of a set `A` of displacements of norm `t` in the next layer. -/
noncomputable def up (Fr : Finset (Fin d)) (t : ℕ) (A : Finset (Fin d → ℤ)) :
    Finset (Fin d → ℤ) :=
  (cone Fr (t + 1)).filter fun y => ∃ x ∈ A, Step x y

theorem mem_up {Fr : Finset (Fin d)} {t : ℕ} {A : Finset (Fin d → ℤ)} {y : Fin d → ℤ} :
    y ∈ up Fr t A ↔ y ∈ cone Fr (t + 1) ∧ ∃ x ∈ A, Step x y := by simp [up]

/-! ### Labels by sign patterns -/

/-- The sign pattern and the absolute values of a displacement. A zero entry gets the sign `c`. -/
noncomputable def enc (c : Fin d → Bool) (x : Fin d → ℤ) : (Fin d → Bool) × (Fin d → ℕ) :=
  (fun i => decide (0 < x i ∨ (x i = 0 ∧ c i = true)), fun i => (x i).natAbs)

theorem enc_injective (c : Fin d → Bool) : Function.Injective (enc c) := by
  intro x y h
  funext i
  have h1 : (enc c x).1 i = (enc c y).1 i := by rw [h]
  have h2 : (enc c x).2 i = (enc c y).2 i := by rw [h]
  simp only [enc, decide_eq_decide] at h1 h2
  by_cases hc : c i = true <;>
    simp only [hc, and_true, and_false, or_false, Bool.false_eq_true] at h1 <;> omega

/-- The step in (16) from labelled successors to successors in the cone. -/
theorem card_plus_enc_le {Fr : Finset (Fin d)} {t : ℕ} {A : Finset (Fin d → ℤ)}
    (hA : A ⊆ cone Fr t) (c : Fin d → Bool) (hc : ∀ i ∉ Fr, c i = true) :
    (plus (A.image (enc c))).card ≤ (up Fr t A).card := by
  rw [← Finset.card_image_of_injective (up Fr t A) (enc_injective c)]
  refine Finset.card_le_card fun z hz => ?_
  obtain ⟨w, hw, i, rfl⟩ := mem_plus.1 hz
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hw
  obtain ⟨h1, h2⟩ := mem_cone.1 (hA hx)
  set e : ℤ := if 0 < x i ∨ (x i = 0 ∧ c i = true) then 1 else -1 with he
  have hen : (x i + e).natAbs = (x i).natAbs + 1 := by
    rw [he]; split_ifs with h <;> omega
  refine Finset.mem_image.2 ⟨Function.update x i (x i + e), mem_up.2 ⟨mem_cone.2 ⟨?_, ?_⟩, x, hx,
    i, ?_, fun j hj => Function.update_of_ne hj _ _⟩, ?_⟩
  · intro j hj
    by_cases hji : j = i
    · subst hji
      have := h1 j hj
      have hpos : 0 < x j ∨ (x j = 0 ∧ c j = true) := by
        rcases (h1 j hj).lt_or_eq with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h.symm, hc j hj⟩
      rw [Function.update_self, he, ite_eq_left hpos]
      omega
    · rw [Function.update_of_ne hji]; exact h1 j hj
  · rw [← h2, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase (a := i) _ (fun i => (x i).natAbs) (Finset.mem_univ i),
      Function.update_self, hen]
    have : ∑ j ∈ Finset.univ.erase i, (Function.update x i (x i + e) j).natAbs
        = ∑ j ∈ Finset.univ.erase i, (x j).natAbs := Finset.sum_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [this]; ring
  · rw [Function.update_self, he]
    split_ifs <;> omega
  · refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
    · by_cases hji : j = i
      · subst hji
        simp only [enc, sh_fst, Function.update_self, decide_eq_decide]
        rw [he]
        by_cases hcj : c j = true <;> simp only [hcj, and_true, and_false, or_false,
          Bool.false_eq_true] <;> split_ifs <;> omega
      · simp only [enc, sh_fst, Function.update_of_ne hji]
    · by_cases hji : j = i
      · subst hji
        rw [sh_self]
        simp only [enc, Function.update_self, hen]
      · rw [sh_ne hji]
        simp only [enc, Function.update_of_ne hji]

section expansion
variable {Fr : Finset (Fin d)} {t : ℕ} {A : Finset (Fin d → ℤ)}

theorem up_one (hd : 1 ≤ d) (hA : A ⊆ cone Fr t) (h : 1 ≤ A.card) :
    d + A.card ≤ (up Fr t A).card + 1 := by
  have h1 := card_plus_enc_le hA (fun _ => true) (fun _ _ => rfl)
  have h2 := excess_one (⟨0, hd⟩ : Fin d) (X := A.image (enc fun _ => true))
    (by rwa [Finset.card_image_of_injective _ (enc_injective _)])
  rw [Finset.card_image_of_injective _ (enc_injective _)] at h2
  omega

theorem up_three (hd : 1 ≤ d) (hA : A ⊆ cone Fr t) (h : 3 ≤ A.card) :
    3 * d + A.card ≤ (up Fr t A).card + 6 := by
  have h1 := card_plus_enc_le hA (fun _ => true) (fun _ _ => rfl)
  have h2 := excess_three (⟨0, hd⟩ : Fin d) (X := A.image (enc fun _ => true))
    (by rwa [Finset.card_image_of_injective _ (enc_injective _)])
  rw [Finset.card_image_of_injective _ (enc_injective _)] at h2
  omega

end expansion

theorem up_dim_three {Fr : Finset (Fin 3)} {t : ℕ} {A : Finset (Fin 3 → ℤ)} (hA : A ⊆ cone Fr t) :
    (4 ≤ A.card → A.card + 4 ≤ (up Fr t A).card) ∧
    (7 ≤ A.card → A.card + 5 ≤ (up Fr t A).card) := by
  have h1 := card_plus_enc_le hA (fun _ => true) (fun _ _ => rfl)
  have h2 := tri_excess_values (i := (0 : Fin 3)) (j := 1) (k := 2) (by decide) (by decide)
    (by decide) (A.image (enc fun _ => true))
  rw [Finset.card_image_of_injective _ (enc_injective _)] at h2
  have h3 := Finset.card_le_card (tri_subset_plus (0 : Fin 3) 1 2 (A.image (enc fun _ => true)))
  exact ⟨fun h => (h2.2.2.1 h).trans (h3.trans h1), fun h => (h2.2.2.2 h).trans (h3.trans h1)⟩

theorem up_dim_four {Fr : Finset (Fin 4)} {t : ℕ} {A : Finset (Fin 4 → ℤ)} (hA : A ⊆ cone Fr t)
    (h : 7 ≤ A.card) : A.card + 7 ≤ (up Fr t A).card := by
  have h1 := card_plus_enc_le hA (fun _ => true) (fun _ _ => rfl)
  have h2 := excess_four (X := A.image (enc fun _ => true))
    (by rwa [Finset.card_image_of_injective _ (enc_injective _)])
  rw [Finset.card_image_of_injective _ (enc_injective _)] at h2
  exact h2.trans h1

/-- The estimate (18). The sign given to a zero entry is chosen so that two of the points get
different labels. -/
theorem up_radius_two {A : Finset (Fin 3 → ℤ)} (hA : A ⊆ cone Finset.univ 2) (h : 5 ≤ A.card) :
    A.card + 6 ≤ (up Finset.univ 2 A).card := by
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.1 (show 1 < A.card by omega)
  have hu2 := (mem_cone.1 (hA hu)).2
  have hv2 := (mem_cone.1 (hA hv)).2
  rw [Fin.sum_univ_three] at hu2 hv2
  obtain ⟨i, hi⟩ : ∃ i, ¬ ((0 < u i ↔ 0 < v i) ∧ (u i < 0 ↔ v i < 0)) := by
    by_contra hcon
    push Not at hcon
    have h0 := hcon 0
    have h1 := hcon 1
    have h2 := hcon 2
    refine huv (funext fun i => ?_)
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega
  obtain ⟨b, hb⟩ : ∃ b : Bool, (enc (fun _ => b) u).1 i ≠ (enc (fun _ => b) v).1 i := by
    by_cases h0 : (0 < u i ↔ 0 < v i)
    · refine ⟨true, ?_⟩
      simp only [enc, ne_eq, decide_eq_decide, and_true]
      omega
    · refine ⟨false, ?_⟩
      simpa only [enc, ne_eq, decide_eq_decide, Bool.false_eq_true, and_false, or_false] using h0
  have h1 := card_plus_enc_le hA (fun _ => b) (fun i hi => absurd (Finset.mem_univ i) hi)
  have h2 := excess_two_labels (X := A.image (enc fun _ => b))
    (by rwa [Finset.card_image_of_injective _ (enc_injective _)])
    (Finset.mem_image_of_mem _ hu) (Finset.mem_image_of_mem _ hv) (fun h => hb (congrFun h i))
  rw [Finset.card_image_of_injective _ (enc_injective _)] at h2
  exact h2.trans h1

/-! ### The first two layers -/

theorem cone_zero (Fr : Finset (Fin d)) : cone Fr 0 = {0} := by
  ext x
  rw [mem_cone, Finset.mem_singleton]
  constructor
  · rintro ⟨_, h⟩
    funext i
    simpa using natAbs_le_of_sum h i
  · rintro rfl
    simp

theorem single_mem_cone {Fr : Finset (Fin d)} {i : Fin d} {a : ℤ}
    (h : a = 1 ∨ (a = -1 ∧ i ∈ Fr)) : Pi.single i a ∈ cone Fr 1 := by
  refine mem_cone.2 ⟨fun j hj => ?_, ?_⟩
  · by_cases hji : j = i
    · subst hji
      rcases h with h | h
      · simp [h]
      · exact absurd h.2 hj
    · simp [Pi.single_eq_of_ne hji]
  · rw [Finset.sum_eq_single i]
    · rcases h with h | h <;> simp [h]
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · simp

theorem exists_single {Fr : Finset (Fin d)} {u : Fin d → ℤ} (hu : u ∈ cone Fr 1) :
    ∃ i a, (a = 1 ∨ a = -1) ∧ (i ∉ Fr → a = 1) ∧ u = Pi.single i a := by
  obtain ⟨h1, h2⟩ := mem_cone.1 hu
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    simp [hcon] at h2
  have h3 := h2
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h3
  have h4 : ∑ j ∈ Finset.univ.erase i, (u j).natAbs = 0 := by omega
  have h5 : (u i).natAbs = 1 := by omega
  refine ⟨i, u i, by omega, fun hiF => by have := h1 i hiF; omega, funext fun j => ?_⟩
  by_cases hji : j = i
  · subst hji; simp
  · rw [Pi.single_eq_of_ne hji]
    have := (Finset.sum_eq_zero_iff.1 h4) j (Finset.mem_erase.2 ⟨hji, Finset.mem_univ j⟩)
    simpa using this

theorem card_cone_one (Fr : Finset (Fin d)) : d + Fr.card ≤ (cone Fr 1).card := by
  have hinj : ∀ a : ℤ, a ≠ 0 → Function.Injective fun i : Fin d => (Pi.single i a : Fin d → ℤ) := by
    intro a ha i j h
    by_contra hij
    have := congrFun h i
    simp only [Pi.single_eq_same, Pi.single_eq_of_ne hij] at this
    exact ha this
  have hdis : Disjoint (Finset.univ.image fun i : Fin d => (Pi.single i 1 : Fin d → ℤ))
      (Fr.image fun i => Pi.single i (-1)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j, _, h⟩ := Finset.mem_image.1 hx'
    have := congrFun h i
    rw [Pi.single_eq_same, Pi.single_apply] at this
    split_ifs at this; omega
  have h1 : (Finset.univ.image fun i : Fin d => (Pi.single i 1 : Fin d → ℤ)).card = d := by
    rw [Finset.card_image_of_injective _ (hinj 1 (by norm_num))]; simp
  have h2 : (Fr.image fun i => (Pi.single i (-1) : Fin d → ℤ)).card = Fr.card :=
    Finset.card_image_of_injective _ (hinj (-1) (by norm_num))
  have h3 := Finset.card_union_of_disjoint hdis
  rw [h1, h2] at h3
  refine h3.symm.le.trans (Finset.card_le_card (Finset.union_subset ?_ ?_)) <;>
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    exact single_mem_cone (by simp_all)

theorem step_add_single (x : Fin d → ℤ) {i : Fin d} {a : ℤ} (ha : a = 1 ∨ a = -1) :
    Step x (x + Pi.single i a) := by
  refine ⟨i, ?_, fun j hj => by simp [Pi.single_eq_of_ne hj]⟩
  rcases ha with rfl | rfl <;> simp [sub_eq_add_neg]

theorem up_zero (Fr : Finset (Fin d)) : d + Fr.card ≤ (up Fr 0 {0}).card := by
  refine (card_cone_one Fr).trans (Finset.card_le_card fun x hx => mem_up.2 ⟨hx, 0, by simp, ?_⟩)
  obtain ⟨i, a, h1, _, rfl⟩ := exists_single hx
  simpa using step_add_single (0 : Fin d → ℤ) (i := i) h1

/-- Needed to count common successors in (17). -/
theorem units_cancel {Fr : Finset (Fin d)} {u w v w' : Fin d → ℤ} (hu : u ∈ cone Fr 1)
    (hw : w ∈ cone Fr 1) (hv : v ∈ cone Fr 1) (hw' : w' ∈ cone Fr 1) (h : u + w = v + w')
    (huv : u ≠ v) : w = -u ∨ w' = u := by
  obtain ⟨i, a, ha, _, rfl⟩ := exists_single hu
  obtain ⟨j, b, hb, _, rfl⟩ := exists_single hw
  obtain ⟨k, c, hc, _, rfl⟩ := exists_single hv
  obtain ⟨l, e, he, _, rfl⟩ := exists_single hw'
  have h1 := congrFun h i
  have h2 := congrFun h k
  by_cases hij : j = i
  · subst hij
    by_cases hab : b = -a
    · left; rw [hab, Pi.single_neg]
    · right
      by_cases hl : l = j
      · subst hl
        by_cases hk : k = l
        · subst hk
          simp only [Pi.add_apply, Pi.single_eq_same] at h1
          have : e = a := by omega
          rw [this]
        · simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hk)] at h1
          omega
      · by_cases hk : k = j
        · subst hk
          simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hl)] at h1
          omega
        · simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hl),
            Pi.single_eq_of_ne (Ne.symm hk)] at h1
          omega
  · by_cases hk : k = i
    · subst hk
      simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hij)] at h1
      by_cases hl : l = k
      · subst hl
        simp only [Pi.single_eq_same] at h1
        omega
      · rw [Pi.single_eq_of_ne (Ne.symm hl)] at h1
        exact absurd (by rw [show a = c by omega]) huv
    · right
      by_cases hl : l = i
      · subst hl
        simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hij),
          Pi.single_eq_of_ne (Ne.symm hk)] at h1
        rw [show e = a by omega]
      · simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hij),
          Pi.single_eq_of_ne (Ne.symm hk), Pi.single_eq_of_ne (Ne.symm hl)] at h1
        omega

theorem add_mem_up {Fr : Finset (Fin d)} {A : Finset (Fin d → ℤ)} {u w : Fin d → ℤ}
    (huA : u ∈ A) (hu : u ∈ cone Fr 1) (hw : w ∈ cone Fr 1) (h : w ≠ -u) :
    u + w ∈ up Fr 1 A := by
  obtain ⟨j, b, hb, _, rfl⟩ := exists_single hw
  refine mem_up.2 ⟨mem_cone.2 ⟨fun i hi => ?_, ?_⟩, u, huA, step_add_single u hb⟩
  · exact add_nonneg ((mem_cone.1 hu).1 i hi) ((mem_cone.1 hw).1 i hi)
  · obtain ⟨i, a, ha, _, rfl⟩ := exists_single hu
    by_cases hij : j = i
    · subst hij
      have hab : b ≠ -a := fun h' => h (by rw [h', Pi.single_neg])
      rw [Finset.sum_eq_single j]
      · simp only [Pi.add_apply, Pi.single_eq_same]; omega
      · intro l _ hl; simp [Pi.single_eq_of_ne hl]
      · simp
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hij, Finset.mem_univ j⟩),
        Finset.sum_eq_zero]
      · simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij,
          Pi.single_eq_of_ne (Ne.symm hij)]
        omega
      · intro l hl
        simp only [Finset.mem_erase] at hl
        simp [Pi.single_eq_of_ne hl.1, Pi.single_eq_of_ne hl.2.1]

/-- The estimate (17). -/
theorem up_first_layer {Fr : Finset (Fin d)} {A : Finset (Fin d → ℤ)} (hA : A ⊆ cone Fr 1)
    (h : 2 ≤ A.card) : 2 * (d + Fr.card) + A.card ≤ (up Fr 1 A).card + 5 := by
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.1 (show 1 < A.card by omega)
  have hu1 := hA hu
  have hv1 := hA hv
  set T1 := ((cone Fr 1).erase (-u)).image fun w => u + w with hT1
  set T2 := (((cone Fr 1).erase (-v)).erase u).image fun w => v + w with hT2
  set T3 := ((A.erase u).erase v).image fun w => w + w with hT3
  have c0 := card_cone_one Fr
  have c1 : (cone Fr 1).card ≤ T1.card + 1 := by
    rw [hT1, Finset.card_image_of_injective _ (add_right_injective u)]
    have := Finset.pred_card_le_card_erase (s := cone Fr 1) (a := -u)
    omega
  have c2 : (cone Fr 1).card ≤ T2.card + 2 := by
    rw [hT2, Finset.card_image_of_injective _ (add_right_injective v)]
    have := Finset.pred_card_le_card_erase (s := cone Fr 1) (a := -v)
    have := Finset.pred_card_le_card_erase (s := (cone Fr 1).erase (-v)) (a := u)
    omega
  have c3 : A.card ≤ T3.card + 2 := by
    rw [hT3, Finset.card_image_of_injective _ (fun x y hxy => ?_)]
    · have := Finset.pred_card_le_card_erase (s := A) (a := u)
      have := Finset.pred_card_le_card_erase (s := A.erase u) (a := v)
      omega
    · funext i
      have := congrFun hxy i
      simp only [Pi.add_apply] at this
      omega
  have hself : ∀ z ∈ cone Fr 1, z ≠ -z := by
    intro z hz h
    obtain ⟨i, a, ha, _, rfl⟩ := exists_single hz
    have := congrFun h i
    simp only [Pi.neg_apply, Pi.single_eq_same] at this
    omega
  have d12 : Disjoint T1 T2 := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨w', hw', hww⟩ := Finset.mem_image.1 hz'
    simp only [Finset.mem_erase] at hw hw'
    rcases units_cancel hu1 hw.2 hv1 hw'.2.2 hww.symm huv with h | h
    · exact hw.1 h
    · exact hw'.1 h
  have d3 : Disjoint (T1 ∪ T2) T3 := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz'
    simp only [Finset.mem_erase] at hx
    have hx1 := hA hx.2.2
    rcases Finset.mem_union.1 hz with h | h
    · obtain ⟨w, hw, hwx⟩ := Finset.mem_image.1 h
      rcases units_cancel hx1 hx1 hu1 (Finset.mem_erase.1 hw).2 hwx.symm hx.2.1 with h | h
      · exact hself x hx1 h
      · rw [h] at hwx; exact hx.2.1 (add_right_cancel hwx).symm
    · obtain ⟨w, hw, hwx⟩ := Finset.mem_image.1 h
      simp only [Finset.mem_erase] at hw
      rcases units_cancel hx1 hx1 hv1 hw.2.2 hwx.symm hx.1 with h | h
      · exact hself x hx1 h
      · rw [h] at hwx; exact hx.1 (add_right_cancel hwx).symm
  have hsub : (T1 ∪ T2) ∪ T3 ⊆ up Fr 1 A := by
    refine Finset.union_subset (Finset.union_subset ?_ ?_) ?_ <;> intro z hz <;>
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hz <;> simp only [Finset.mem_erase] at hw
    · exact add_mem_up hu hu1 hw.2 hw.1
    · exact add_mem_up hv hv1 hw.2.2 hw.2.1
    · exact add_mem_up hw.2.2 (hA hw.2.2) (hA hw.2.2) (hself w (hA hw.2.2))
  have := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint d3, Finset.card_union_of_disjoint d12] at this
  omega

end SharpClassificationSavingProfilesUnrestricted
