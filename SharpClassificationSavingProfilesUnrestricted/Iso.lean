/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpClassificationSavingProfilesUnrestricted.Counts
public import SharpClassificationSavingProfilesUnrestricted.Iso2D

/-!
# The one-sided isoperimetric bound

This module replaces the isoperimetric theorem for products of paths that Section 4 of the written
proof quotes. Coordinate `a` is a ray and every other coordinate `i` is the path `[0, N i)`. A set
is compressed in the planes of coordinates `i` and `a`, for each `i ≠ a`, with the
two-dimensional order `rank2`. Let `d ≥ 2`, and consider the nonempty sets of a given size whose
outer boundary has at most a prescribed size. Among them, a set of least total coordinate sum
contains all points of the region whose coordinate sum is at least `2 (d - 1)` below its largest
one. `one_sided` compares its size and boundary with the corner counts `ray` and `lay`.
`iso_reg` is the form for a subset of a box that misses one of the two faces in coordinate `a`.
-/

@[expose] public section

namespace SharpClassificationSavingProfilesUnrestricted

open Filter Topology MeasureTheory Asymptotics
open scoped Classical ENNReal BoundedContinuousFunction

variable {d : ℕ}

/-- `v` lies in the product where only coordinate `a` is unbounded above. -/
def InRay (N : Fin d → ℕ) (a : Fin d) (v : Vertex d) : Prop := ∀ i, i ≠ a → v i < N i

/-- The vertex `p` with coordinates `i` and `a` replaced by `x` and `y`. -/
def plug (i a : Fin d) (p : Vertex d) (x y : ℕ) : Vertex d :=
  Function.update (Function.update p i x) a y

section plug
variable {i a : Fin d}

theorem plug_a (p : Vertex d) (x y : ℕ) : plug i a p x y a = y := by simp [plug]

theorem plug_i (h : i ≠ a) (p : Vertex d) (x y : ℕ) : plug i a p x y i = x := by simp [plug, h]

theorem plug_ne {j : Fin d} (hi : j ≠ i) (ha : j ≠ a) (p : Vertex d) (x y : ℕ) :
    plug i a p x y j = p j := by simp [plug, hi, ha]

theorem plug_eq_iff (h : i ≠ a) {p v : Vertex d} {x y : ℕ} :
    plug i a p x y = v ↔ x = v i ∧ y = v a ∧ ∀ j, j ≠ i → j ≠ a → p j = v j := by
  constructor
  · rintro rfl
    exact ⟨(plug_i h _ _ _).symm, (plug_a _ _ _).symm, fun j hi ha => (plug_ne hi ha _ _ _).symm⟩
  · rintro ⟨h1, h2, h3⟩
    funext j
    by_cases ha : j = a
    · rw [ha, plug_a, h2]
    · by_cases hi : j = i
      · rw [hi, plug_i h, h1]
      · rw [plug_ne hi ha, h3 j hi ha]

theorem plug_zero_eq_iff (h : i ≠ a) {u v : Vertex d} :
    plug i a u 0 0 = plug i a v 0 0 ↔ ∀ j, j ≠ i → j ≠ a → u j = v j := by
  rw [plug_eq_iff h, plug_i h, plug_a]
  refine ⟨fun H j hi ha => (H.2.2 j hi ha).trans (plug_ne hi ha _ _ _),
    fun H => ⟨rfl, rfl, fun j hi ha => (H j hi ha).trans (plug_ne hi ha _ _ _).symm⟩⟩

theorem sum_plug (h : i ≠ a) (v : Vertex d) :
    ∑ j, v j = ∑ j, plug i a v 0 0 j + (v i + v a) := by
  have hai : a ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨h.symm, Finset.mem_univ a⟩
  rw [← Finset.add_sum_erase _ v (Finset.mem_univ i), ← Finset.add_sum_erase _ v hai,
    ← Finset.add_sum_erase _ (plug i a v 0 0) (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (plug i a v 0 0) hai, plug_i h, plug_a]
  have : ∑ j ∈ (Finset.univ.erase i).erase a, plug i a v 0 0 j
      = ∑ j ∈ (Finset.univ.erase i).erase a, v j :=
    Finset.sum_congr rfl fun j hj => by
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
      exact plug_ne hj.2 hj.1 _ _ _
  omega

end plug

/-! ### Compression in one plane -/

/-- The number of points of `X` in the plane through `v` in the directions `i` and `a`. -/
noncomputable def planeCard (i a : Fin d) (X : Finset (Vertex d)) (v : Vertex d) : ℕ :=
  (X.filter fun u => plug i a u 0 0 = plug i a v 0 0).card

/-- The compression of `X` in the planes of directions `i` and `a`: in every such plane the points
of `X` are replaced by the same number of points that come first in the order `rank2`. -/
noncomputable def squash (N : Fin d → ℕ) (i a : Fin d) (X : Finset (Vertex d)) :
    Finset (Vertex d) :=
  (X ×ˢ Finset.range (X.card * N i) ×ˢ Finset.range (X.card * N i + X.card)).image
    (fun t => plug i a t.1 t.2.1 t.2.2) |>.filter fun v =>
      v i < N i ∧ rank2 (N i) (v i) (v a) < planeCard i a X v

section squash
variable {N : Fin d → ℕ} {i a : Fin d} {X : Finset (Vertex d)}

theorem mem_squash (h : i ≠ a) {v : Vertex d} : v ∈ squash N i a X ↔
    v i < N i ∧ rank2 (N i) (v i) (v a) < planeCard i a X v := by
  unfold squash
  rw [Finset.mem_filter]
  refine ⟨fun H => H.2, fun H => ⟨?_, H⟩⟩
  have hpos : 0 < planeCard i a X v := (Nat.zero_le _).trans_lt H.2
  obtain ⟨u, hu⟩ := Finset.card_pos.1 hpos
  rw [Finset.mem_filter] at hu
  have hle : planeCard i a X v ≤ X.card := Finset.card_le_card (Finset.filter_subset _ _)
  have h1 := rank2_bounds (y := v a) H.1
  have h2 := le_tri (l := N i) (by omega) (v i + v a)
  have h3 : 1 ≤ X.card := by omega
  have h4 : N i ≤ X.card * N i := Nat.le_mul_of_pos_left _ h3
  refine Finset.mem_image.2 ⟨(u, v i, v a), ?_, ?_⟩
  · simp only [Finset.mem_product, Finset.mem_range]
    exact ⟨hu.1, by omega, by omega⟩
  · exact (plug_eq_iff h).2 ⟨rfl, rfl, (plug_zero_eq_iff h).1 hu.2⟩

theorem planeCard_congr {u v : Vertex d} (h : plug i a u 0 0 = plug i a v 0 0) :
    planeCard i a X u = planeCard i a X v := by unfold planeCard; rw [h]

/-- Needed to compare a set with its compression. -/
theorem planeCard_squash (h : i ≠ a) (hN : 0 < N i) (v : Vertex d) :
    planeCard i a (squash N i a X) v = planeCard i a X v := by
  conv_rhs => rw [← Finset.card_range (planeCard i a X v)]
  refine Finset.card_nbij (fun u => rank2 (N i) (u i) (u a)) ?_ ?_ ?_
  · intro u hu
    rw [Finset.mem_coe, Finset.mem_filter, mem_squash h] at hu
    rw [Finset.mem_coe, Finset.mem_range, ← planeCard_congr hu.2]
    exact hu.1.2
  · intro u hu w hw huw
    rw [Finset.mem_coe, Finset.mem_filter, mem_squash h] at hu hw
    obtain ⟨h1, h2⟩ := rank2_inj hu.1.1 hw.1.1 huw
    have h3 := (plug_zero_eq_iff h).1 (hu.2.trans hw.2.symm)
    funext j
    by_cases hi : j = i
    · rw [hi, h1]
    · by_cases ha : j = a
      · rw [ha, h2]
      · exact h3 j hi ha
  · intro k hk
    rw [Finset.mem_coe, Finset.mem_range] at hk
    obtain ⟨x, y, hx, hxy⟩ := rank2_surj hN k
    have hp : plug i a (plug i a v x y) 0 0 = plug i a v 0 0 :=
      (plug_zero_eq_iff h).2 fun j hi ha => plug_ne hi ha _ _ _
    refine ⟨plug i a v x y, ?_, ?_⟩
    · rw [Finset.mem_coe, Finset.mem_filter, mem_squash h, planeCard_congr hp, plug_i h, plug_a,
        hxy]
      exact ⟨⟨hx, hk⟩, hp⟩
    · simp only [plug_i h, plug_a, hxy]

theorem maps_squash (h : i ≠ a) {v : Vertex d} (hv : v ∈ squash N i a X) :
    plug i a v 0 0 ∈ X.image fun u => plug i a u 0 0 := by
  have h1 := (mem_squash h).1 hv
  obtain ⟨u, hu⟩ := Finset.card_pos.1 ((Nat.zero_le _).trans_lt h1.2)
  rw [Finset.mem_filter] at hu
  exact Finset.mem_image.2 ⟨u, hu.1, hu.2⟩

theorem card_squash (h : i ≠ a) (hN : 0 < N i) : (squash N i a X).card = X.card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun u => plug i a u 0 0)
      (t := X.image fun u => plug i a u 0 0) fun v hv => maps_squash h hv,
    Finset.card_eq_sum_card_fiberwise (s := X) (f := fun u => plug i a u 0 0)
      (t := X.image fun u => plug i a u 0 0) fun v hv => Finset.mem_image_of_mem _ hv]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 hp
  exact planeCard_squash h hN u

theorem squash_inRay (h : i ≠ a) (hX : ∀ v ∈ X, InRay N a v) :
    ∀ v ∈ squash N i a X, InRay N a v := by
  intro v hv j hj
  have h1 := (mem_squash h).1 hv
  by_cases hi : j = i
  · rw [hi]; exact h1.1
  · obtain ⟨u, hu⟩ := Finset.card_pos.1 ((Nat.zero_le _).trans_lt h1.2)
    rw [Finset.mem_filter] at hu
    rw [← (plug_zero_eq_iff h).1 hu.2 j hi hj]
    exact hX u hu.1 j hj

theorem planeCard_mono {T : Finset (Vertex d)} (hXT : X ⊆ T) (v : Vertex d) :
    planeCard i a X v ≤ planeCard i a T v :=
  Finset.card_le_card (Finset.filter_subset_filter _ hXT)

/-- Needed so that a compression does not enlarge the boundary. -/
theorem squash_neighbour (h : i ≠ a) {T : Finset (Vertex d)} (hX : ∀ v ∈ X, InRay N a v)
    (hXT : X ⊆ T) (hT : ∀ v ∈ X, ∀ w, Adj v w → InRay N a w → w ∈ T) :
    squash N i a X ⊆ squash N i a T ∧
    ∀ v ∈ squash N i a X, ∀ w, Adj v w → InRay N a w → w ∈ squash N i a T := by
  refine ⟨fun v hv => ?_, fun v hv w hvw hw => ?_⟩
  · rw [mem_squash h] at hv ⊢
    exact ⟨hv.1, hv.2.trans_le (planeCard_mono hXT v)⟩
  rw [mem_squash h] at hv ⊢
  refine ⟨hw i h, ?_⟩
  obtain ⟨j, hj, hjo⟩ := hvw
  by_cases hij : j = i ∨ j = a
  · -- a step inside the plane
    have hp : plug i a v 0 0 = plug i a w 0 0 := (plug_zero_eq_iff h).2 fun j' h1 h2 =>
      hjo j' (by rintro rfl; rcases hij with h' | h' <;> contradiction)
    rw [planeCard_congr hp] at hv
    have hinj : ∀ Z : Finset (Vertex d), Set.InjOn (fun u : Vertex d => (u i, u a))
        ((Z.filter fun u => plug i a u 0 0 = plug i a w 0 0 : Finset (Vertex d)) :
          Set (Vertex d)) := by
      intro Z u hu u' hu' huu
      rw [Finset.mem_coe, Finset.mem_filter] at hu hu'
      have h3 := (plug_zero_eq_iff h).1 (hu.2.trans hu'.2.symm)
      have h4 := Prod.mk.inj huu
      funext j'
      by_cases h1 : j' = i
      · rw [h1, h4.1]
      · by_cases h2 : j' = a
        · rw [h2, h4.2]
        · exact h3 j' h1 h2
    set A := (X.filter fun u => plug i a u 0 0 = plug i a w 0 0).image fun u => (u i, u a) with hA
    set B := (T.filter fun u => plug i a u 0 0 = plug i a w 0 0).image fun u => (u i, u a) with hB
    have hAc : A.card = planeCard i a X w := Finset.card_image_of_injOn (hinj X)
    have hBc : B.card = planeCard i a T w := Finset.card_image_of_injOn (hinj T)
    rw [← hBc]
    rw [← hAc] at hv
    refine rank2_neighbour_lt (S := A) (T := B) (p := (v i, v a)) (q := (w i, w a)) ?_
      (Finset.image_subset_image (Finset.filter_subset_filter _ hXT)) ?_ hv.1 (hw i h) ?_ hv.2
    · intro p hp
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hp
      exact hX u (Finset.mem_filter.1 hu).1 i h
    · intro p hp q hq hpq
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hp
      rw [Finset.mem_filter] at hu
      refine Finset.mem_image.2 ⟨plug i a u q.1 q.2, ?_, by rw [plug_i h, plug_a]⟩
      rw [Finset.mem_filter]
      refine ⟨hT u hu.1 _ ?_ ?_, ?_⟩
      · rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · refine ⟨a, by rw [plug_a]; exact h2, fun j' hj' => ?_⟩
          by_cases h5 : j' = i
          · rw [h5, plug_i h]; exact h1
          · rw [plug_ne h5 hj']
        · refine ⟨i, by rw [plug_i h]; exact h2, fun j' hj' => ?_⟩
          by_cases h5 : j' = a
          · rw [h5, plug_a]; exact h1
          · rw [plug_ne hj' h5]
      · intro j' hj'
        by_cases h5 : j' = i
        · rw [h5, plug_i h]; exact hq
        · rw [plug_ne h5 hj']; exact hX u hu.1 j' hj'
      · rw [← hu.2]
        exact (plug_zero_eq_iff h).2 fun j' h1 h2 => plug_ne h1 h2 _ _ _
    · rcases hij with rfl | rfl
      · exact Or.inr ⟨hjo a h.symm, hj⟩
      · exact Or.inl ⟨hjo i h, hj⟩
  · -- a step to a parallel plane
    push Not at hij
    rw [← hjo i hij.1.symm, ← hjo a hij.2.symm]
    refine hv.2.trans_le ?_
    refine Finset.card_le_card_of_injOn (fun u => Function.update u j (w j)) ?_ ?_
    · intro u hu
      rw [Finset.mem_coe, Finset.mem_filter] at hu ⊢
      have h3 := (plug_zero_eq_iff h).1 hu.2
      refine ⟨hT u hu.1 _ ⟨j, ?_, fun j' hj' => by simp [hj']⟩ ?_, ?_⟩
      · beta_reduce
        rw [Function.update_self, h3 j hij.1 hij.2]; exact hj
      · intro j' hj'
        beta_reduce
        by_cases h5 : j' = j
        · rw [h5, Function.update_self]; exact hw j hij.2
        · rw [Function.update_of_ne h5]; exact hX u hu.1 j' hj'
      · refine (plug_zero_eq_iff h).2 fun j' h1 h2 => ?_
        beta_reduce
        by_cases h5 : j' = j
        · rw [h5, Function.update_self]
        · rw [Function.update_of_ne h5, h3 j' h1 h2, hjo j' h5]
    · intro u hu u' hu' huu
      rw [Finset.mem_coe, Finset.mem_filter] at hu hu'
      have h3 := (plug_zero_eq_iff h).1 (hu.2.trans hu'.2.symm)
      funext j'
      by_cases h5 : j' = j
      · rw [h5]; exact h3 j hij.1 hij.2
      · have := congrFun huu j'
        simpa [h5] using this

end squash

/-! ### The sum of coordinates decreases -/

/-- Needed to see that a compression lowers the total coordinate sum. -/
theorem sum_exchange {β : Type} {S T : Finset β} (r s : β → ℕ) (hc : T.card = S.card)
    (hT : ∀ v ∈ T, ∀ u ∈ S, u ∉ T → r v < r u)
    (hs : ∀ v ∈ T, ∀ u ∈ S, r v < r u → s v ≤ s u) :
    ∑ v ∈ T, s v ≤ ∑ v ∈ S, s v ∧
    ∀ p q, p ∉ S → q ∈ S → s p < s q → (p ∈ T ∨ ∀ v ∈ T, s v ≤ s p) →
      ∑ v ∈ T, s v < ∑ v ∈ S, s v := by
  have h1 : ∑ v ∈ T, s v = ∑ v ∈ T \ S, s v + ∑ v ∈ S ∩ T, s v := by
    rw [Finset.inter_comm, add_comm, Finset.sum_inter_add_sum_sdiff]
  have h2 : ∑ v ∈ S, s v = ∑ v ∈ S \ T, s v + ∑ v ∈ S ∩ T, s v := by
    rw [add_comm, Finset.sum_inter_add_sum_sdiff]
  have hcard : (T \ S).card = (S \ T).card := by
    have h3 := Finset.card_sdiff_add_card_inter T S
    have h4 := Finset.card_sdiff_add_card_inter S T
    rw [Finset.inter_comm] at h4
    omega
  set θ := (T \ S).sup s with hθ
  have hle : ∀ v ∈ T \ S, s v ≤ θ := fun v hv => Finset.le_sup hv
  have hge : ∀ u ∈ S \ T, θ ≤ s u := fun u hu => Finset.sup_le fun v hv => by
    rw [Finset.mem_sdiff] at hu hv
    exact hs v hv.1 u hu.1 (hT v hv.1 u hu.1 hu.2)
  have hup : ∑ v ∈ T \ S, s v ≤ (T \ S).card • θ := Finset.sum_le_card_nsmul _ _ _ hle
  have hlo : (S \ T).card • θ ≤ ∑ v ∈ S \ T, s v := Finset.card_nsmul_le_sum _ _ _ hge
  rw [hcard] at hup
  refine ⟨by omega, fun p q hp hq hpq hpT => ?_⟩
  -- a strict inequality on one of the two sides
  have hstrict : (∃ v ∈ T \ S, s v < θ) ∨ ∃ u ∈ S \ T, θ < s u := by
    by_cases hpT' : p ∈ T
    · have hpm : p ∈ T \ S := Finset.mem_sdiff.2 ⟨hpT', hp⟩
      rcases lt_or_eq_of_le (hle p hpm) with h | h
      · exact Or.inl ⟨p, hpm, h⟩
      · right
        by_cases hqT : q ∈ T
        · obtain ⟨u, hu⟩ := Finset.card_pos.1 (hcard ▸ Finset.card_pos.2 ⟨p, hpm⟩)
          have hu' := Finset.mem_sdiff.1 hu
          have := hs q hqT u hu'.1 (hT q hqT u hu'.1 hu'.2)
          exact ⟨u, hu, by omega⟩
        · exact ⟨q, Finset.mem_sdiff.2 ⟨hq, hqT⟩, by omega⟩
    · have hall := hpT.resolve_left hpT'
      have hqT : q ∉ T := fun h => by have := hall q h; omega
      have : θ ≤ s p := Finset.sup_le fun v hv => hall v (Finset.mem_sdiff.1 hv).1
      exact Or.inr ⟨q, Finset.mem_sdiff.2 ⟨hq, hqT⟩, by omega⟩
  rcases hstrict with ⟨v, hv, h⟩ | ⟨u, hu, h⟩
  · have : ∑ v ∈ T \ S, s v < ∑ _v ∈ T \ S, θ := Finset.sum_lt_sum hle ⟨v, hv, h⟩
    rw [Finset.sum_const, hcard] at this
    omega
  · have : ∑ _u ∈ S \ T, θ < ∑ u ∈ S \ T, s u := Finset.sum_lt_sum hge ⟨u, hu, h⟩
    rw [Finset.sum_const] at this
    omega

/-- The total coordinate sum of a set, which a minimal set makes as small as possible. -/
def total (X : Finset (Vertex d)) : ℕ := ∑ v ∈ X, ∑ j, v j

theorem total_squash_lt {N : Fin d → ℕ} {i a : Fin d} {X : Finset (Vertex d)} (h : i ≠ a)
    (hX : ∀ v ∈ X, InRay N a v) {p q : Vertex d} (hp : p ∉ X) (hpi : p i < N i) (hq : q ∈ X)
    (hpq : ∀ j, j ≠ i → j ≠ a → p j = q j) (hs : ∑ j, p j < ∑ j, q j) :
    total (squash N i a X) < total X := by
  have hN : 0 < N i := by omega
  unfold total
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun u => plug i a u 0 0)
      (t := X.image fun u => plug i a u 0 0) fun v hv => maps_squash h hv,
    ← Finset.sum_fiberwise_of_maps_to (s := X) (g := fun u => plug i a u 0 0)
      (t := X.image fun u => plug i a u 0 0) fun v hv => Finset.mem_image_of_mem _ hv]
  have key : ∀ w : Vertex d, _ := fun w =>
    sum_exchange (S := X.filter fun u => plug i a u 0 0 = plug i a w 0 0)
      (T := (squash N i a X).filter fun u => plug i a u 0 0 = plug i a w 0 0)
      (fun u => rank2 (N i) (u i) (u a)) (fun u => ∑ j, u j) (planeCard_squash h hN w)
      (by
        intro v hv u hu huT
        rw [Finset.mem_filter] at hv hu
        have h1 := ((mem_squash h).1 hv.1).2
        rw [Finset.mem_filter, mem_squash h] at huT
        have h2 : ¬ rank2 (N i) (u i) (u a) < planeCard i a X u := fun hlt =>
          huT ⟨⟨hX u hu.1 i h, hlt⟩, hu.2⟩
        rw [planeCard_congr hv.2] at h1
        rw [planeCard_congr hu.2] at h2
        omega)
      (by
        intro v hv u hu hr
        rw [Finset.mem_filter] at hv hu
        have h1 := rank2_sum_le ((mem_squash h).1 hv.1).1 (hX u hu.1 i h) hr.le
        rw [sum_plug h v, sum_plug h u, hv.2, hu.2]
        omega)
  refine Finset.sum_lt_sum (fun w hw => ?_) ⟨plug i a q 0 0, Finset.mem_image_of_mem _ hq, ?_⟩
  · obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 hw
    exact (key u).1
  · have hpq' : plug i a p 0 0 = plug i a q 0 0 := (plug_zero_eq_iff h).2 hpq
    refine (key q).2 p q (fun hmem => hp (Finset.mem_filter.1 hmem).1)
      (Finset.mem_filter.2 ⟨hq, rfl⟩) hs ?_
    by_cases hpT : rank2 (N i) (p i) (p a) < planeCard i a X p
    · exact Or.inl (Finset.mem_filter.2 ⟨(mem_squash h).2 ⟨hpi, hpT⟩, hpq'⟩)
    · right
      intro v hv
      rw [Finset.mem_filter] at hv
      have h1 := (mem_squash h).1 hv.1
      rw [planeCard_congr hv.2] at h1
      rw [planeCard_congr hpq'] at hpT
      have h2 := rank2_sum_le h1.1 hpi 
        (by omega : rank2 (N i) (v i) (v a) ≤ rank2 (N i) (p i) (p a))
      rw [sum_plug h v, sum_plug h p, hv.2, hpq']
      omega

/-! ### A minimal set contains a large corner ball -/

/-- Shows that a set of least total contains almost a whole corner ball. -/
theorem reach (hd : 2 ≤ d) {N : Fin d → ℕ} {a : Fin d} {X : Finset (Vertex d)}
    (hX : ∀ v ∈ X, InRay N a v)
    (hD : ∀ i, i ≠ a → ∀ q ∈ X, ∀ p, p i < N i → (∀ j, j ≠ i → j ≠ a → p j = q j) →
      ∑ j, p j < ∑ j, q j → p ∈ X)
    {x y : Vertex d} (hx : InRay N a x) (hy : y ∈ X)
    (hxy : ∑ j, x j + 2 * (d - 1) ≤ ∑ j, y j) : x ∈ X := by
  have hsplit : ∀ u : Vertex d, ∑ j, u j = u a + ∑ j ∈ Finset.univ.erase a, u j := fun u =>
    (Finset.add_sum_erase _ u (Finset.mem_univ a)).symm
  have hcard : (Finset.univ.erase a).card = d - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ a)]; simp
  have ph1 : ∀ s : Finset (Fin d), s ⊆ Finset.univ.erase a →
      ∃ z ∈ X, (∀ j ∈ s, z j = 0) ∧ ∑ j, y j ≤ ∑ j, z j + s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun _ => ⟨y, hy, by simp, by simp⟩
    | insert i s his ih =>
      intro hs
      obtain ⟨z, hz, hz0, hzs⟩ := ih ((Finset.subset_insert _ _).trans hs)
      have hia : i ≠ a := Finset.ne_of_mem_erase (hs (Finset.mem_insert_self i s))
      rw [Finset.card_insert_of_notMem his]
      by_cases hzi : z i = 0
      · refine ⟨z, hz, fun j hj => ?_, by omega⟩
        rcases Finset.mem_insert.1 hj with rfl | hj
        · exact hzi
        · exact hz0 j hj
      · set z' := plug i a z 0 (z a + z i - 1) with hz'
        have h1 := sum_plug hia z
        have h2 := sum_plug hia z'
        have h3 : plug i a z' 0 0 = plug i a z 0 0 :=
          (plug_zero_eq_iff hia).2 fun j hi ha => plug_ne hi ha _ _ _
        have h4 : z' i = 0 := plug_i hia _ _ _
        have h5 : z' a = z a + z i - 1 := plug_a _ _ _
        rw [h3, h4, h5] at h2
        refine ⟨z', hD i hia z hz z' ?_ (fun j hi ha => plug_ne hi ha _ _ _) (by omega), ?_,
          by omega⟩
        · rw [h4]; exact (Nat.zero_le _).trans_lt (hX z hz i hia)
        · intro j hj
          rcases Finset.mem_insert.1 hj with rfl | hj
          · exact h4
          · have hji : j ≠ i := fun h => his (h ▸ hj)
            have hja : j ≠ a := Finset.ne_of_mem_erase (hs (Finset.mem_insert_of_mem hj))
            rw [hz', plug_ne hji hja]
            exact hz0 j hj
  obtain ⟨z, hz, hz0, hzs⟩ := ph1 _ (Finset.Subset.refl _)
  rw [hcard] at hzs
  have ph2 : ∀ s : Finset (Fin d), s ⊆ Finset.univ.erase a →
      ∃ w ∈ X, (∀ j ∈ s, w j = x j) ∧ (∀ j ∈ Finset.univ.erase a, j ∉ s → w j = 0) ∧
        ∑ j, z j ≤ ∑ j, w j + s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun _ => ⟨z, hz, by simp, fun j hj _ => hz0 j hj, by simp⟩
    | insert i s his ih =>
      intro hs
      obtain ⟨w, hw, hw1, hw2, hws⟩ := ih ((Finset.subset_insert _ _).trans hs)
      have hie := hs (Finset.mem_insert_self i s)
      have hia : i ≠ a := Finset.ne_of_mem_erase hie
      have hsc := Finset.card_le_card hs
      rw [Finset.card_insert_of_notMem his] at hsc ⊢
      have hwi : w i = 0 := hw2 i hie his
      by_cases hxi : x i = 0
      · refine ⟨w, hw, fun j hj => ?_, fun j hj hjs => hw2 j hj fun h =>
          hjs (Finset.mem_insert_of_mem h), by omega⟩
        rcases Finset.mem_insert.1 hj with rfl | hj
        · rw [hwi, hxi]
        · exact hw1 j hj
      · -- enough remains in coordinate `a`
        have hwa : ∑ j ∈ Finset.univ.erase a, w j = ∑ j ∈ s, x j := by
          rw [← Finset.sum_subset ((Finset.subset_insert _ _).trans hs)
            fun j hj hjs => hw2 j hj hjs]
          exact Finset.sum_congr rfl hw1
        have hxs : x i + ∑ j ∈ s, x j ≤ ∑ j, x j := by
          rw [← Finset.sum_insert his]
          exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        have hwt := hsplit w
        rw [hwa] at hwt
        rw [hcard] at hsc
        set w' := plug i a w (x i) (w a - x i - 1) with hw'
        have h1 := sum_plug hia w
        have h2 := sum_plug hia w'
        have h3 : plug i a w' 0 0 = plug i a w 0 0 :=
          (plug_zero_eq_iff hia).2 fun j hi ha => plug_ne hi ha _ _ _
        have h4 : w' i = x i := plug_i hia _ _ _
        have h5 : w' a = w a - x i - 1 := plug_a _ _ _
        rw [h3, h4, h5] at h2
        refine ⟨w', hD i hia w hw w' ?_ (fun j hi ha => plug_ne hi ha _ _ _) (by omega), ?_, ?_,
          by omega⟩
        · rw [h4]; exact hx i hia
        · intro j hj
          rcases Finset.mem_insert.1 hj with rfl | hj
          · exact h4
          · have hji : j ≠ i := fun h => his (h ▸ hj)
            have hja : j ≠ a := Finset.ne_of_mem_erase (hs (Finset.mem_insert_of_mem hj))
            rw [hw', plug_ne hji hja]
            exact hw1 j hj
        · intro j hj hjs
          rw [Finset.mem_insert, not_or] at hjs
          rw [hw', plug_ne hjs.1 (Finset.ne_of_mem_erase hj)]
          exact hw2 j hj hjs.2
  obtain ⟨w, hw, hw1, _, hws⟩ := ph2 _ (Finset.Subset.refl _)
  rw [hcard] at hws
  have hwa := hsplit w
  have hxa := hsplit x
  have hwx : ∑ j ∈ Finset.univ.erase a, w j = ∑ j ∈ Finset.univ.erase a, x j :=
    Finset.sum_congr rfl hw1
  rw [hwx] at hwa
  have hne : ∀ j, j ≠ a → w j = x j := fun j hj =>
    hw1 j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)
  by_cases heq : w a = x a
  · have : x = w := by
      funext j
      by_cases hj : j = a
      · rw [hj, heq]
      · exact (hne j hj).symm
    rwa [this]
  · obtain ⟨i, hi⟩ : ∃ i : Fin d, i ≠ a := by
      have : 0 < (Finset.univ.erase a).card := by omega
      obtain ⟨i, hi⟩ := Finset.card_pos.1 this
      exact ⟨i, Finset.ne_of_mem_erase hi⟩
    exact hD i hi w hw x (hx i hi) (fun j _ ha => (hne j ha).symm) (by omega)

/-- Compares the size of a compressed set with a corner ball, by slicing in coordinate `a`. -/
theorem card_le_ray {N : Fin d → ℕ} {a : Fin d} {X : Finset (Vertex d)} {g : ℕ}
    (hX : ∀ v ∈ X, InRay N a v) (hg : ∀ v ∈ X, ∑ j, v j ≤ g) : X.card ≤ ray N a g := by
  have hsplit : ∀ u : Vertex d, ∑ j, u j = u a + ∑ j ∈ Finset.univ.erase a, u j := fun u =>
    (Finset.add_sum_erase _ u (Finset.mem_univ a)).symm
  have hva : ∀ v ∈ X, v a ≤ g := fun v hv => by
    have h1 := hg v hv
    have h2 := hsplit v
    omega
  rw [Finset.card_eq_sum_card_fiberwise (f := fun v => g - v a) (t := Finset.range (g + 1))
    fun v _ => Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.sub_le g (v a))))]
  refine Finset.sum_le_sum fun u _ => ?_
  refine Finset.card_le_card_of_injOn (fun v => Function.update v a 0) ?_ ?_
  · intro v hv
    rw [Finset.mem_coe, Finset.mem_filter] at hv ⊢
    have h1 := hg v hv.1
    have h2 := hva v hv.1
    have h3 := hsplit v
    have h4 := hsplit (Function.update v a 0)
    have h5 : ∑ j ∈ Finset.univ.erase a, Function.update v a 0 j
        = ∑ j ∈ Finset.univ.erase a, v j :=
      Finset.sum_congr rfl fun j hj => Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
    rw [h5, Function.update_self] at h4
    refine ⟨mem_box.2 fun j => ?_, ?_⟩
    swap
    · beta_reduce
      omega
    by_cases hj : j = a
    · rw [hj]; simp
    · beta_reduce
      rw [Function.update_of_ne hj, Function.update_of_ne hj]; exact hX v hv.1 j hj
  · intro v hv v' hv' hvv
    rw [Finset.mem_coe, Finset.mem_filter] at hv hv'
    have h1 := hva v hv.1
    have h2 := hva v' hv'.1
    funext j
    by_cases hj : j = a
    · rw [hj]; omega
    · have := congrFun hvv j
      simpa [hj] using this

/-- **The one-sided bound.** Used in place of (6) of the written proof. The radius loses `2 (d -
1)`, which does not matter in the limit. -/
theorem one_sided (hd : 2 ≤ d) (N : Fin d → ℕ) (hN : ∀ i, 0 < N i) (a : Fin d)
    (X : Finset (Vertex d)) (hX : X.Nonempty) (hXN : ∀ v ∈ X, ∀ i, i ≠ a → v i < N i)
    (Y : Finset (Vertex d))
    (hY : ∀ v ∈ X, ∀ w, Adj v w → (∀ i, i ≠ a → w i < N i) → w ∉ X → w ∈ Y) :
    ∃ h, X.card ≤ ray N a (h + 2 * (d - 1)) ∧ lay N a h ≤ Y.card := by
  -- the competitors, and one of least total
  let Good : Finset (Vertex d) → Prop := fun Z => (∀ v ∈ Z, InRay N a v) ∧ Z.card = X.card ∧
    ∃ T, Z ⊆ T ∧ (∀ v ∈ Z, ∀ w, Adj v w → InRay N a w → w ∈ T) ∧ T.card ≤ X.card + Y.card
  have hex : ∃ m Z, Good Z ∧ total Z = m := by
    refine ⟨_, X, ⟨hXN, rfl, X ∪ Y, Finset.subset_union_left, ?_, Finset.card_union_le _ _⟩, rfl⟩
    intro v hv w hvw hw
    by_cases hwX : w ∈ X
    · exact Finset.mem_union_left _ hwX
    · exact Finset.mem_union_right _ (hY v hv w hvw hw hwX)
  obtain ⟨Z, ⟨hZ, hZc, T, hZT, hT, hTc⟩, hZm⟩ := Nat.find_spec hex
  have hD : ∀ i, i ≠ a → ∀ q ∈ Z, ∀ p, p i < N i → (∀ j, j ≠ i → j ≠ a → p j = q j) →
      ∑ j, p j < ∑ j, q j → p ∈ Z := by
    intro i hi q hq p hpi hpq hs
    by_contra hp
    have hlt := total_squash_lt hi hZ hp hpi hq hpq hs
    rw [hZm] at hlt
    have hnb := squash_neighbour hi hZ hZT hT
    exact Nat.find_min hex hlt ⟨squash N i a Z, ⟨squash_inRay hi hZ,
      (card_squash hi (hN i)).trans hZc, squash N i a T, hnb.1, hnb.2,
      (card_squash hi (hN i)).trans_le hTc⟩, rfl⟩
  have hZne : Z.Nonempty := Finset.card_pos.1 (hZc ▸ Finset.card_pos.2 hX)
  have hbd : (T \ Z).card ≤ Y.card := by
    have := Finset.card_sdiff_add_card_eq_card hZT
    omega
  -- the first point above the top of an occupied line
  have htop : ∀ v ∈ Z, ∃ w ∈ T \ Z, Function.update w a 0 = Function.update v a 0 := by
    intro v hv
    obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image
      (Z.filter fun u => Function.update u a 0 = Function.update v a 0) (fun u => u a)
      ⟨v, Finset.mem_filter.2 ⟨hv, rfl⟩⟩
    rw [Finset.mem_filter] at hu
    have hup : Function.update (Function.update u a (u a + 1)) a 0 = Function.update v a 0 := by
      rw [Function.update_idem]; exact hu.2
    refine ⟨Function.update u a (u a + 1), Finset.mem_sdiff.2 ⟨?_, fun hmem => ?_⟩, hup⟩
    · refine hT u hu.1 _ ⟨a, by simp, fun j hj => by simp [hj]⟩ fun j hj => ?_
      rw [Function.update_of_ne hj]
      exact hZ u hu.1 j hj
    · have := hmax _ (Finset.mem_filter.2 ⟨hmem, hup⟩)
      simp at this
  obtain ⟨y, hy, hmax⟩ := Finset.exists_max_image Z (fun v => ∑ j, v j) hZne
  have hray := card_le_ray hZ hmax
  rw [hZc] at hray
  by_cases hg : 2 * (d - 1) ≤ ∑ j, y j
  · refine ⟨∑ j, y j - 2 * (d - 1), by rwa [Nat.sub_add_cancel hg], le_trans ?_ hbd⟩
    refine Finset.card_le_card_of_surjOn (fun w => Function.update w a 0) ?_
    intro v hv
    rw [Finset.mem_coe, Finset.mem_filter, mem_box] at hv
    have hva : v a = 0 := by simpa using hv.1 a
    have hvZ : v ∈ Z := by
      refine reach hd hZ hD (fun j hj => ?_) hy (by omega)
      simpa [hj] using hv.1 j
    obtain ⟨w, hw, hwv⟩ := htop v hvZ
    refine ⟨w, Finset.mem_coe.2 hw, ?_⟩
    simp only [hwv]
    rw [← hva, Function.update_eq_self]
  · refine ⟨0, hray.trans (ray_mono N a (by omega)), le_trans ?_ hbd⟩
    have h1 : lay N a 0 ≤ 1 := by
      refine Finset.card_le_one.2 fun v hv w hw => ?_
      rw [Finset.mem_filter] at hv hw
      have h2 := Finset.sum_eq_zero_iff.1 (Nat.le_zero.1 hv.2)
      have h3 := Finset.sum_eq_zero_iff.1 (Nat.le_zero.1 hw.2)
      funext j
      rw [h2 j (Finset.mem_univ j), h3 j (Finset.mem_univ j)]
    obtain ⟨w, hw, _⟩ := htop y hy
    exact h1.trans (Finset.card_pos.2 ⟨w, hw⟩)

/-- **The one-sided bound in a box.** The form of `one_sided` that `IsoLimit` uses. -/
theorem iso_reg (hd : 2 ≤ d) (lo hi : Fin d → ℕ) (hlo : ∀ i, lo i < hi i) (a : Fin d)
    (X : Finset (Vertex d)) (hX : X.Nonempty) (hXr : X ⊆ reg lo hi)
    (hface : (∀ v ∈ X, v a + 1 < hi a) ∨ (∀ v ∈ X, lo a < v a)) :
    ∃ h, X.card ≤ ray (fun i => hi i - lo i) a (h + 2 * (d - 1)) ∧
      lay (fun i => hi i - lo i) a h ≤ (outer (reg lo hi) X).card := by
  -- it suffices to have a suitable change of coordinates `f` with inverse `e`
  have main : ∀ f e : Vertex d → Vertex d, (∀ v ∈ reg lo hi, e (f v) = v) →
      (∀ v ∈ reg lo hi, ∀ i, f v i < hi i - lo i) →
      (∀ v ∈ X, ∀ w, Adj (f v) w → (∀ i, i ≠ a → w i < hi i - lo i) →
        ∃ w' ∈ reg lo hi, f w' = w ∧ Adj v w') →
      ∃ h, X.card ≤ ray (fun i => hi i - lo i) a (h + 2 * (d - 1)) ∧
        lay (fun i => hi i - lo i) a h ≤ (outer (reg lo hi) X).card := by
    intro f e hfe hf hadj
    have hinj : Set.InjOn f (X : Set (Vertex d)) := fun u hu v hv huv => by
      rw [← hfe u (hXr hu), ← hfe v (hXr hv), huv]
    obtain ⟨h, h1, h2⟩ := one_sided hd (fun i => hi i - lo i)
      (fun i => Nat.sub_pos_of_lt (hlo i)) a (X.image f) (hX.image f)
      (by
        intro v hv i _
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
        exact hf u (hXr hu) i)
      ((outer (reg lo hi) X).image f)
      (by
        intro v hv w hvw hw hwX
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
        obtain ⟨w', hw', rfl, huw⟩ := hadj u hu w hvw hw
        exact Finset.mem_image_of_mem f (mem_outer.2
          ⟨hw', fun h => hwX (Finset.mem_image_of_mem f h), u, hu, huw⟩))
    rw [Finset.card_image_of_injOn hinj] at h1
    exact ⟨h, h1, h2.trans Finset.card_image_le⟩
  rcases hface with hface | hface
  · refine main (fun v i => v i - lo i) (fun v i => v i + lo i) ?_ ?_ ?_
    · intro v hv
      funext i
      have := mem_reg.1 hv i
      show v i - lo i + lo i = v i
      omega
    · intro v hv i
      have := mem_reg.1 hv i
      show v i - lo i < hi i - lo i
      omega
    · rintro v hv w ⟨j, hj, hjo⟩ hw
      have hvr := mem_reg.1 (hXr hv)
      have hva := hface v hv
      simp only at hj hjo
      refine ⟨fun i => w i + lo i, mem_reg.2 fun i => ?_, ?_, j, ?_, fun i hi' => ?_⟩
      · refine ⟨Nat.le_add_left _ _, ?_⟩
        show w i + lo i < hi i
        have h1 := hvr i
        by_cases hia : i = a
        · subst hia
          by_cases hij : i = j
          · subst hij; omega
          · have := hjo i hij; omega
        · have := hw i hia; omega
      · funext i
        show w i + lo i - lo i = w i
        omega
      · show v j + 1 = w j + lo j ∨ w j + lo j + 1 = v j
        have := hvr j
        omega
      · show v i = w i + lo i
        have h1 := hvr i
        have h2 := hjo i hi'
        omega
  · -- reflect coordinate `a`
    refine main (fun v i => if i = a then hi i - 1 - v i else v i - lo i)
      (fun v i => if i = a then hi i - 1 - v i else v i + lo i) ?_ ?_ ?_
    · intro v hv
      funext i
      have := mem_reg.1 hv i
      by_cases hia : i = a
      · simp only [hia, ite_true]
        subst hia
        omega
      · simp only [hia, ite_false]
        omega
    · intro v hv i
      have := mem_reg.1 hv i
      by_cases hia : i = a
      · simp only [hia, ite_true]
        subst hia
        omega
      · simp only [hia, ite_false]
        omega
    · rintro v hv w ⟨j, hj, hjo⟩ hw
      have hvr := mem_reg.1 (hXr hv)
      have hva := hface v hv
      have hwa : w a < hi a - lo a := by
        have h1 := hvr a
        by_cases haj : a = j
        · subst haj
          simp only [ite_true] at hj
          omega
        · have := hjo a haj
          simp only [ite_true] at this
          omega
      have hwr : ∀ i, w i < hi i - lo i := fun i => by
        by_cases hia : i = a
        · rw [hia]; exact hwa
        · exact hw i hia
      refine ⟨fun i => if i = a then hi i - 1 - w i else w i + lo i, mem_reg.2 fun i => ?_, ?_,
        j, ?_, fun i hi' => ?_⟩
      · have h1 := hwr i
        by_cases hia : i = a
        · simp only [hia, ite_true]
          subst hia
          omega
        · simp only [hia, ite_false]
          omega
      · funext i
        have h1 := hwr i
        by_cases hia : i = a
        · simp only [hia, ite_true]
          subst hia
          omega
        · simp only [hia, ite_false]
          omega
      · have h1 := hwr j
        have h2 := hvr j
        by_cases hja : j = a
        · simp only [hja, ite_true] at hj ⊢
          subst hja
          omega
        · simp only [hja, ite_false] at hj ⊢
          omega
      · have h1 := hwr i
        have h2 := hvr i
        have h3 := hjo i hi'
        by_cases hia : i = a
        · simp only [hia, ite_true] at h3 ⊢
          subst hia
          omega
        · simp only [hia, ite_false] at h3 ⊢
          omega

end SharpClassificationSavingProfilesUnrestricted
