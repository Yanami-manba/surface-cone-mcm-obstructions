/-
Copyright (c) 2026 Yanami-manba. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import Statement

/-!
# Divisor-Lattice Fractional-Part Bound, `P^2` Euler Minimum, and Rigidity (Paper, §4)

Proves `LayerPackingIdentityProp`, `FractionalPartLatticeBoundProp`, `PlaneEulerMinProp`,
`LayerAndSmithRigidityProp`, and `Remark42CounterexamplesProp` unconditionally from `Mathlib`.
-/

namespace SurfaceConeMCM

open Statement

private lemma two_mul_sum_sub (k : ℕ) :
    2 * ∑ j ∈ Finset.range k, ((k : ℤ) - (j : ℤ)) = (k : ℤ) * ((k : ℤ) + 1) := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hsplit :
        ∑ j ∈ Finset.range (m + 1), (((m + 1 : ℕ) : ℤ) - (j : ℤ)) =
          (∑ j ∈ Finset.range m, ((m : ℤ) - (j : ℤ) + 1)) + 1 := by
      rw [Finset.sum_range_succ]
      have hcongr :
          ∑ j ∈ Finset.range m, (((m + 1 : ℕ) : ℤ) - (j : ℤ)) =
            ∑ j ∈ Finset.range m, ((m : ℤ) - (j : ℤ) + 1) := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        push_cast
        ring
      rw [hcongr]
      push_cast
      ring
    have hadd :
        ∑ j ∈ Finset.range m, ((m : ℤ) - (j : ℤ) + 1) =
          (∑ j ∈ Finset.range m, ((m : ℤ) - (j : ℤ))) + (m : ℤ) := by
      rw [Finset.sum_add_distrib]
      simp
    have hcast : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := Nat.cast_add_one m
    calc
      2 * ∑ j ∈ Finset.range (m + 1), (((m + 1 : ℕ) : ℤ) - (j : ℤ))
          = 2 * ((∑ j ∈ Finset.range m, ((m : ℤ) - (j : ℤ))) + (m : ℤ) + 1) := by
            rw [hsplit, hadd]
      _ = 2 * ∑ j ∈ Finset.range m, ((m : ℤ) - (j : ℤ)) + 2 * (m : ℤ) + 2 := by ring
      _ = (m : ℤ) * ((m : ℤ) + 1) + 2 * (m : ℤ) + 2 := by rw [ih]
      _ = (((m + 1 : ℕ) : ℤ)) * ((((m + 1 : ℕ) : ℤ)) + 1) := by rw [hcast]; ring

lemma degF_nonneg (P : LayerProfile) : 0 ≤ P.degF :=
  Finset.sum_nonneg (fun j hj => P.hn_nonneg j (Finset.mem_range.mp hj))

lemma degF_le_L_mul_N (P : LayerProfile) : P.degF ≤ (P.L : ℤ) * P.N := by
  calc
    P.degF = ∑ j ∈ Finset.range P.L, P.n j := rfl
    _ ≤ ∑ _j ∈ Finset.range P.L, P.N :=
      Finset.sum_le_sum (fun j hj => P.hn_le j (Finset.mem_range.mp hj))
    _ = (P.L : ℤ) * P.N := by simp

lemma qFloor_bounds (P : LayerProfile) :
    0 ≤ P.qFloor ∧ P.qFloor ≤ (P.L : ℤ) ∧ 0 ≤ P.sRem ∧ P.sRem < P.N := by
  have hN_q : (0 : ℚ) < (P.N : ℚ) := by exact_mod_cast P.hN
  have hdeg_nonneg : (0 : ℚ) ≤ P.mF := by
    unfold LayerProfile.mF
    exact div_nonneg (by exact_mod_cast degF_nonneg P) (le_of_lt hN_q)
  have hq_nonneg : 0 ≤ P.qFloor := Int.floor_nonneg.mpr hdeg_nonneg
  have hfloor_le : (P.qFloor : ℚ) ≤ P.mF := Int.floor_le P.mF
  have hlt_floor : P.mF < (P.qFloor : ℚ) + 1 := Int.lt_floor_add_one P.mF
  have hmul_le : (P.qFloor : ℚ) * (P.N : ℚ) ≤ (P.degF : ℚ) :=
    (le_div_iff₀ hN_q).mp hfloor_le
  have hlt_mul : (P.degF : ℚ) < ((P.qFloor : ℚ) + 1) * (P.N : ℚ) :=
    (div_lt_iff₀ hN_q).mp hlt_floor
  have hmul_le_z : P.N * P.qFloor ≤ P.degF := by
    have : P.qFloor * P.N ≤ P.degF := by exact_mod_cast hmul_le
    linarith
  have hlt_mul_z : P.degF < P.N * P.qFloor + P.N := by
    have : P.degF < (P.qFloor + 1) * P.N := by exact_mod_cast hlt_mul
    linarith
  have hs_nonneg : 0 ≤ P.sRem := by
    unfold LayerProfile.sRem
    linarith
  have hs_lt : P.sRem < P.N := by
    unfold LayerProfile.sRem
    linarith
  have hq_le_L : P.qFloor ≤ (P.L : ℤ) := by
    have h1 : P.N * P.qFloor ≤ P.N * (P.L : ℤ) := by
      linarith [degF_le_L_mul_N P]
    exact le_of_mul_le_mul_left h1 P.hN
  exact ⟨hq_nonneg, hq_le_L, hs_nonneg, hs_lt⟩

lemma fract_mF_eq (P : LayerProfile) :
    Int.fract P.mF = (P.sRem : ℚ) / (P.N : ℚ) := by
  have hN_ne : (P.N : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt P.hN)
  have hfract : Int.fract P.mF = P.mF - (P.qFloor : ℚ) := rfl
  rw [hfract]
  unfold LayerProfile.sRem LayerProfile.mF
  field_simp
  push_cast
  ring

lemma N_mul_epsLat_int_expr (P : LayerProfile) :
    (P.N : ℚ) * P.epsLat =
      ((P.twoCh2 - P.N * P.qFloor ^ 2 - (2 * P.qFloor + 1) * P.sRem : ℤ) : ℚ) := by
  have hN_ne : (P.N : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt P.hN)
  have hdeg : (P.degF : ℚ) = (P.N : ℚ) * (P.qFloor : ℚ) + (P.sRem : ℚ) := by
    unfold LayerProfile.sRem
    push_cast
    ring
  unfold LayerProfile.epsLat LayerProfile.vF
  rw [fract_mF_eq]
  unfold LayerProfile.mF
  rw [hdeg]
  field_simp
  push_cast
  ring

/-- Paper, Lemma 4.1(1), eq. (4.6): exact integer divisor-lattice packing identity. -/
theorem prove_layer_packing_identity : LayerPackingIdentityProp := by
  intro P
  rw [N_mul_epsLat_int_expr]
  norm_cast
  obtain ⟨hq_nonneg, hq_le_L, _, _⟩ := qFloor_bounds P
  set q : ℕ := P.qFloor.toNat
  have hq_cast : (q : ℤ) = P.qFloor := Int.toNat_of_nonneg hq_nonneg
  have hq_le_nat : q ≤ P.L := by omega

  have hfilt_lt :
      (Finset.range P.L).filter (fun j : ℕ => (j : ℤ) < P.qFloor) = Finset.range q := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, ← hq_cast, Nat.cast_lt]
    omega

  have hsum_split :
      ∑ j ∈ Finset.range P.L, 2 * ((j : ℤ) - P.qFloor) * P.n j =
        ∑ j ∈ (Finset.range P.L).filter (fun j : ℕ => (j : ℤ) < P.qFloor),
          2 * ((j : ℤ) - P.qFloor) * P.n j +
        ∑ j ∈ (Finset.range P.L).filter (fun j : ℕ => ¬ ((j : ℤ) < P.qFloor)),
          2 * ((j : ℤ) - P.qFloor) * P.n j := by
    exact (Finset.sum_filter_add_sum_filter_not (Finset.range P.L)
      (fun j : ℕ => (j : ℤ) < P.qFloor) (fun j : ℕ => 2 * ((j : ℤ) - P.qFloor) * P.n j)).symm

  have hgt_eq :
      ∑ j ∈ (Finset.range P.L).filter (fun j : ℕ => ¬ ((j : ℤ) < P.qFloor)),
          2 * ((j : ℤ) - P.qFloor) * P.n j =
        2 * ∑ j ∈ (Finset.range P.L).filter (fun j : ℕ => P.qFloor < (j : ℤ)),
          ((j : ℤ) - P.qFloor) * P.n j := by
    have hpull :
        ∑ j ∈ (Finset.range P.L).filter (fun j : ℕ => ¬ ((j : ℤ) < P.qFloor)),
            2 * ((j : ℤ) - P.qFloor) * P.n j =
          2 * ∑ j ∈ (Finset.range P.L).filter (fun j : ℕ => ¬ ((j : ℤ) < P.qFloor)),
            ((j : ℤ) - P.qFloor) * P.n j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      ring
    rw [hpull]
    congr 1
    symm
    apply Finset.sum_subset
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
      exact ⟨hj.1, not_lt.mpr (le_of_lt hj.2)⟩
    · intro j hj hnot
      simp only [Finset.mem_filter, Finset.mem_range] at hj hnot
      have hj_eq : (j : ℤ) = P.qFloor := by
        by_contra hne
        exact hnot ⟨hj.1, lt_of_le_of_ne (not_lt.mp hj.2) (Ne.symm hne)⟩
      rw [hj_eq]
      ring

  have hlt_eq :
      ∑ j ∈ (Finset.range P.L).filter (fun j : ℕ => (j : ℤ) < P.qFloor),
          2 * ((j : ℤ) - P.qFloor) * P.n j =
        2 * ∑ j ∈ (Finset.range P.L).filter (fun j : ℕ => (j : ℤ) < P.qFloor),
          (P.qFloor - (j : ℤ)) * (P.N - P.n j) -
        P.N * P.qFloor * (P.qFloor + 1) := by
    rw [hfilt_lt]
    have h1 :
        ∑ j ∈ Finset.range q, 2 * ((j : ℤ) - P.qFloor) * P.n j =
          (2 * ∑ j ∈ Finset.range q, (P.qFloor - (j : ℤ)) * (P.N - P.n j)) -
          P.N * (2 * ∑ j ∈ Finset.range q, ((q : ℤ) - (j : ℤ))) := by
      simp only [hq_cast, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      ring
    rw [h1, two_mul_sum_sub q, hq_cast]
    ring

  have htwoCh2 :
      P.twoCh2 =
        2 * ∑ j ∈ Finset.range P.L, (P.c j - (j : ℤ) * P.n j) +
        ∑ j ∈ Finset.range P.L, (2 * (j : ℤ) + 1) * P.n j := by
    unfold LayerProfile.twoCh2
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring

  have hlin :
      ∑ j ∈ Finset.range P.L, (2 * (j : ℤ) + 1) * P.n j -
          (2 * P.qFloor + 1) * P.degF =
        ∑ j ∈ Finset.range P.L, 2 * ((j : ℤ) - P.qFloor) * P.n j := by
    unfold LayerProfile.degF
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring

  have hs_def : P.sRem = P.degF - P.N * P.qFloor := rfl
  calc
    P.twoCh2 - P.N * P.qFloor ^ 2 - (2 * P.qFloor + 1) * P.sRem
        = 2 * ∑ j ∈ Finset.range P.L, (P.c j - (j : ℤ) * P.n j) +
            (∑ j ∈ Finset.range P.L, (2 * (j : ℤ) + 1) * P.n j -
              (2 * P.qFloor + 1) * P.degF) +
            P.N * P.qFloor * (P.qFloor + 1) := by
          rw [htwoCh2, hs_def]; ring
    _ = 2 * ∑ j ∈ Finset.range P.L, (P.c j - (j : ℤ) * P.n j) +
          (∑ j ∈ (Finset.range P.L).filter (fun j : ℕ => (j : ℤ) < P.qFloor),
              2 * ((j : ℤ) - P.qFloor) * P.n j +
            ∑ j ∈ (Finset.range P.L).filter (fun j : ℕ => ¬ ((j : ℤ) < P.qFloor)),
              2 * ((j : ℤ) - P.qFloor) * P.n j) +
          P.N * P.qFloor * (P.qFloor + 1) := by
          rw [hlin, hsum_split]
    _ = P.packingRHS := by
          rw [hlt_eq, hgt_eq]
          unfold LayerProfile.packingRHS
          ring

lemma packing_terms_nonneg (P : LayerProfile) :
    0 ≤ ∑ j ∈ Finset.range P.L, (P.c j - (j : ℤ) * P.n j) ∧
    0 ≤ ∑ j ∈ (Finset.range P.L).filter (fun j : ℕ => (j : ℤ) < P.qFloor),
          (P.qFloor - (j : ℤ)) * (P.N - P.n j) ∧
    0 ≤ ∑ j ∈ (Finset.range P.L).filter (fun j : ℕ => P.qFloor < (j : ℤ)),
          ((j : ℤ) - P.qFloor) * P.n j := by
  refine ⟨?_, ?_, ?_⟩
  · refine Finset.sum_nonneg (fun j hj => ?_)
    linarith [P.hc_ge j (Finset.mem_range.mp hj)]
  · refine Finset.sum_nonneg (fun j hj => ?_)
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    exact mul_nonneg (by linarith) (by linarith [P.hn_le j hj.1])
  · refine Finset.sum_nonneg (fun j hj => ?_)
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    exact mul_nonneg (by linarith) (P.hn_nonneg j hj.1)

/-- Paper, Lemma 4.1(1): fractional-part variance lower bound and evenness of `N ε_lat(F)`. -/
theorem prove_fractional_part_lattice_bound : FractionalPartLatticeBoundProp := by
  intro P
  have hid := prove_layer_packing_identity P
  obtain ⟨h1, h2, h3⟩ := packing_terms_nonneg P
  set k_int : ℤ :=
    ∑ j ∈ Finset.range P.L, (P.c j - (j : ℤ) * P.n j) +
    ∑ j ∈ (Finset.range P.L).filter (fun j : ℕ => (j : ℤ) < P.qFloor),
      (P.qFloor - (j : ℤ)) * (P.N - P.n j) +
    ∑ j ∈ (Finset.range P.L).filter (fun j : ℕ => P.qFloor < (j : ℤ)),
      ((j : ℤ) - P.qFloor) * P.n j
  have hk_nonneg : 0 ≤ k_int := by linarith
  have hpack_eq : P.packingRHS = 2 * k_int := by
    unfold LayerProfile.packingRHS
    ring
  have hNeps_nonneg : (0 : ℚ) ≤ (P.N : ℚ) * P.epsLat := by
    rw [hid, hpack_eq]
    exact_mod_cast (by linarith : (0 : ℤ) ≤ 2 * k_int)
  have hN_pos : (0 : ℚ) < (P.N : ℚ) := by exact_mod_cast P.hN
  have heps_nonneg : 0 ≤ P.epsLat := nonneg_of_mul_nonneg_right hNeps_nonneg hN_pos
  have hv_bound : Int.fract P.mF * (1 - Int.fract P.mF) ≤ P.vF := by
    unfold LayerProfile.epsLat at heps_nonneg
    linarith
  refine ⟨heps_nonneg, hv_bound, k_int.toNat, ?_⟩
  rw [hid, hpack_eq]
  have hk_cast : (k_int.toNat : ℤ) = k_int := Int.toNat_of_nonneg hk_nonneg
  exact_mod_cast congrArg (2 * ·) hk_cast.symm

/-- Paper, Lemma 4.1(2): twisted Euler characteristic nonnegativity and exact minimum on `P^2`. -/
theorem prove_plane_euler_minimum : PlaneEulerMinProp := by
  intro P
  obtain ⟨heps_nonneg, _, _⟩ := prove_fractional_part_lattice_bound P
  have hN_pos : (0 : ℚ) ≤ (P.N : ℚ) := by exact_mod_cast le_of_lt P.hN
  set p : ℚ := Int.fract P.mF
  have heps_def : P.epsLat = P.vF - p * (1 - p) := rfl
  have hp_def : P.mF = (P.qFloor : ℚ) + p := by
    dsimp [p]
    rw [Int.fract]
    unfold LayerProfile.qFloor
    ring
  have hp0 : 0 ≤ p := Int.fract_nonneg P.mF
  have hp1 : p < 1 := Int.fract_lt_one P.mF
  refine ⟨fun t => ?_, ?_⟩
  · set u : ℤ := P.qFloor + t + 1
    have hdiff :
        planeEuler P.N P.mF P.vF t - (P.N : ℚ) * P.epsLat / 2 =
          ((P.N : ℚ) / 2) * (((p + (u : ℚ) + 1 / 2) ^ 2) - (p - 1 / 2) ^ 2) := by
      unfold planeEuler
      rw [heps_def]
      have hu : (t : ℚ) = (u : ℚ) - (P.qFloor : ℚ) - 1 := by
        dsimp [u]
        push_cast
        ring
      rw [hp_def, hu]
      ring
    have hsq_ge : (p - 1 / 2) ^ 2 ≤ (p + (u : ℚ) + 1 / 2) ^ 2 := by
      by_cases hu0 : 0 ≤ u
      · have hu_q : (0 : ℚ) ≤ (u : ℚ) := by exact_mod_cast hu0
        nlinarith
      · by_cases hu_eq : u = -1
        · have hu_q : (u : ℚ) = -1 := by exact_mod_cast hu_eq
          rw [hu_q]
          exact le_of_eq (by ring)
        · have hu_le2 : u ≤ -2 := by omega
          have hu_q : (u : ℚ) ≤ -2 := by exact_mod_cast hu_le2
          nlinarith
    have hge : (P.N : ℚ) * P.epsLat / 2 ≤ planeEuler P.N P.mF P.vF t := by
      have hnonneg : (0 : ℚ) ≤ ((P.N : ℚ) / 2) * (((p + (u : ℚ) + 1 / 2) ^ 2) - (p - 1 / 2) ^ 2) :=
        mul_nonneg (div_nonneg hN_pos (by norm_num)) (sub_nonneg.mpr hsq_ge)
      linarith
    exact ⟨hge, le_trans (div_nonneg (mul_nonneg hN_pos heps_nonneg) (by norm_num)) hge⟩
  · unfold planeEuler
    rw [heps_def, hp_def]
    push_cast
    ring

/-- Paper, Lemma 4.1(3): layer vanishing and DVR Smith-exponent adjacent-splitting rigidity. -/
theorem prove_layer_and_smith_rigidity : LayerAndSmithRigidityProp := by
  refine ⟨?_, ?_⟩
  · intro P heps0
    have hid := prove_layer_packing_identity P
    rw [heps0, mul_zero] at hid
    have hrhs0 : P.packingRHS = 0 := by exact_mod_cast hid.symm
    obtain ⟨h1, h2, h3⟩ := packing_terms_nonneg P
    unfold LayerProfile.packingRHS at hrhs0
    have hs1 : ∑ j ∈ Finset.range P.L, (P.c j - (j : ℤ) * P.n j) = 0 := by linarith
    have hs2 :
        ∑ j ∈ (Finset.range P.L).filter (fun j : ℕ => (j : ℤ) < P.qFloor),
          (P.qFloor - (j : ℤ)) * (P.N - P.n j) = 0 := by linarith
    have hs3 :
        ∑ j ∈ (Finset.range P.L).filter (fun j : ℕ => P.qFloor < (j : ℤ)),
          ((j : ℤ) - P.qFloor) * P.n j = 0 := by linarith

    have hc_eq : ∀ j < P.L, P.c j = (j : ℤ) * P.n j := by
      intro j hj
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i hi => by linarith [P.hc_ge i (Finset.mem_range.mp hi)])).mp hs1
        j (Finset.mem_range.mpr hj)
      linarith

    have hn_lt : ∀ j < P.L, (j : ℤ) < P.qFloor → P.n j = P.N := by
      intro j hj hjq
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i hi => by
          simp only [Finset.mem_filter, Finset.mem_range] at hi
          exact mul_nonneg (by linarith) (by linarith [P.hn_le i hi.1]))).mp hs2
        j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hjq⟩)
      rcases mul_eq_zero.mp hzero with hq1 | hq2
      · omega
      · omega

    have hn_gt : ∀ j < P.L, P.qFloor < (j : ℤ) → P.n j = 0 := by
      intro j hj hjq
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i hi => by
          simp only [Finset.mem_filter, Finset.mem_range] at hi
          exact mul_nonneg (by linarith) (P.hn_nonneg i hi.1))).mp hs3
        j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hjq⟩)
      rcases mul_eq_zero.mp hzero with hq1 | hq2
      · omega
      · exact hq2

    refine ⟨hc_eq, hn_lt, hn_gt, ?_⟩
    intro hq_lt_L
    obtain ⟨hq_nonneg, _, _, _⟩ := qFloor_bounds P
    set q : ℕ := P.qFloor.toNat
    have hq_cast : (q : ℤ) = P.qFloor := Int.toNat_of_nonneg hq_nonneg
    have hq_nat_lt : q < P.L := by omega
    -- Split `Finset.range P.L` into `j < q`, `j = q`, and `j > q`:
    have hsplit1 :
        P.degF = ∑ j ∈ Finset.range (q + 1), P.n j +
          ∑ j ∈ (Finset.range P.L).filter (fun j => q < j), P.n j := by
      unfold LayerProfile.degF
      have hsub :
          (Finset.range P.L).filter (fun j => ¬ (q < j)) = Finset.range (q + 1) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      have := (Finset.sum_filter_add_sum_filter_not (Finset.range P.L) (fun j => q < j) P.n).symm
      rw [hsub] at this
      linarith
    have htail0 : ∑ j ∈ (Finset.range P.L).filter (fun j => q < j), P.n j = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      exact hn_gt j hj.1 (by omega)
    have hhead :
        ∑ j ∈ Finset.range (q + 1), P.n j = (q : ℤ) * P.N + P.n q := by
      rw [Finset.sum_range_succ]
      have : ∑ j ∈ Finset.range q, P.n j = ∑ _j ∈ Finset.range q, P.N := by
        refine Finset.sum_congr rfl (fun j hj => ?_)
        have hj_lt : j < q := Finset.mem_range.mp hj
        exact hn_lt j (by omega) (by omega)
      rw [this]
      simp
    unfold LayerProfile.sRem
    rw [hq_cast] at hhead
    linarith

  · intro N_nat hN L a ha_lt heps0
    set P := smithLayerProfile N_nat hN L a
    -- Obtain the four layer rigidity properties from part (1):
    have hid := prove_layer_packing_identity P
    rw [heps0, mul_zero] at hid
    have hrhs0 : P.packingRHS = 0 := by exact_mod_cast hid.symm
    obtain ⟨h1, h2, h3⟩ := packing_terms_nonneg P
    unfold LayerProfile.packingRHS at hrhs0
    have hs2 :
        ∑ j ∈ (Finset.range P.L).filter (fun j : ℕ => (j : ℤ) < P.qFloor),
          (P.qFloor - (j : ℤ)) * (P.N - P.n j) = 0 := by linarith
    have hs3 :
        ∑ j ∈ (Finset.range P.L).filter (fun j : ℕ => P.qFloor < (j : ℤ)),
          ((j : ℤ) - P.qFloor) * P.n j = 0 := by linarith
    have hn_lt : ∀ j < L, (j : ℤ) < P.qFloor → P.n j = (N_nat : ℤ) := by
      intro j hj hjq
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i hi => by
          simp only [Finset.mem_filter, Finset.mem_range] at hi
          exact mul_nonneg (by linarith) (by linarith [P.hn_le i hi.1]))).mp hs2
        j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hjq⟩)
      have hPN : P.N = (N_nat : ℤ) := rfl
      rcases mul_eq_zero.mp hzero with hq1 | hq2
      · omega
      · omega
    have hn_gt : ∀ j < L, P.qFloor < (j : ℤ) → P.n j = 0 := by
      intro j hj hjq
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i hi => by
          simp only [Finset.mem_filter, Finset.mem_range] at hi
          exact mul_nonneg (by linarith) (P.hn_nonneg i hi.1))).mp hs3
        j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hjq⟩)
      rcases mul_eq_zero.mp hzero with hq1 | hq2
      · omega
      · exact hq2

    obtain ⟨hq_nonneg, hq_le_L, _, _⟩ := qFloor_bounds P
    set q : ℕ := P.qFloor.toNat
    have hq_cast : (q : ℤ) = P.qFloor := Int.toNat_of_nonneg hq_nonneg
    have hq_le_nat : q ≤ L := by
      have : P.L = L := rfl
      omega

    -- Every Smith exponent `a ν` satisfies `q ≤ a ν`:
    have ha_ge : ∀ ν : Fin N_nat, q ≤ a ν := by
      intro ν
      by_cases hq0 : q = 0
      · omega
      · have hjm1_lt_q : ((q - 1 : ℕ) : ℤ) < P.qFloor := by omega
        have hjm1_lt_L : q - 1 < L := by omega
        have hcard_z := hn_lt (q - 1) hjm1_lt_L hjm1_lt_q
        have hcard :
            (Finset.univ.filter (fun μ : Fin N_nat => q - 1 < a μ)).card =
              (Finset.univ : Finset (Fin N_nat)).card := by
          have : ((Finset.univ.filter (fun μ : Fin N_nat => q - 1 < a μ)).card : ℤ) = (N_nat : ℤ) := hcard_z
          have hNcard : (Finset.univ : Finset (Fin N_nat)).card = N_nat := by simp
          omega
        have heq_univ :
            Finset.univ.filter (fun μ : Fin N_nat => q - 1 < a μ) = Finset.univ :=
          Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (le_of_eq hcard.symm)
        have hmem : ν ∈ Finset.univ.filter (fun μ : Fin N_nat => q - 1 < a μ) := by
          rw [heq_univ]
          exact Finset.mem_univ ν
        have hlt := (Finset.mem_filter.mp hmem).2
        omega

    -- Since `N_nat > 0`, pick `ν₀ = ⟨0, hN⟩` to deduce `q ≤ a ν₀ < L`:
    have hq_lt_L : q < L := lt_of_le_of_lt (ha_ge ⟨0, hN⟩) (ha_lt ⟨0, hN⟩)

    -- Every Smith exponent `a ν` satisfies `a ν ≤ q + 1`:
    have ha_le : ∀ ν : Fin N_nat, a ν ≤ q + 1 := by
      intro ν
      by_cases hqp1 : q + 1 < L
      · have hcard_z := hn_gt (q + 1) hqp1 (by omega)
        have hcard0 :
            (Finset.univ.filter (fun μ : Fin N_nat => q + 1 < a μ)).card = 0 := by
          have : ((Finset.univ.filter (fun μ : Fin N_nat => q + 1 < a μ)).card : ℤ) = 0 := hcard_z
          omega
        have hemp := Finset.card_eq_zero.mp hcard0
        by_contra hcontra
        have hgt : q + 1 < a ν := by omega
        have hmem : ν ∈ Finset.univ.filter (fun μ : Fin N_nat => q + 1 < a μ) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ ν, hgt⟩
        rw [hemp] at hmem
        exact Finset.notMem_empty ν hmem
      · have := ha_lt ν
        omega

    have ha_two : ∀ ν : Fin N_nat, (a ν : ℤ) = P.qFloor ∨ (a ν : ℤ) = P.qFloor + 1 := by
      intro ν
      have h1 := ha_ge ν
      have h2 := ha_le ν
      omega

    -- Compute `P.n q = P.sRem`:
    have hnq_eq_s : P.n q = P.sRem := by
      have hsplit1 :
          P.degF = ∑ j ∈ Finset.range (q + 1), P.n j +
            ∑ j ∈ (Finset.range L).filter (fun j => q < j), P.n j := by
        change ∑ j ∈ Finset.range L, P.n j = _
        have hsub :
            (Finset.range L).filter (fun j => ¬ (q < j)) = Finset.range (q + 1) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_range]
          omega
        have := (Finset.sum_filter_add_sum_filter_not (Finset.range L) (fun j => q < j) P.n).symm
        rw [hsub] at this
        linarith
      have htail0 : ∑ j ∈ (Finset.range L).filter (fun j => q < j), P.n j = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_range] at hj
        exact hn_gt j hj.1 (by omega)
      have hhead :
          ∑ j ∈ Finset.range (q + 1), P.n j = (q : ℤ) * (N_nat : ℤ) + P.n q := by
        rw [Finset.sum_range_succ]
        have : ∑ j ∈ Finset.range q, P.n j = ∑ _j ∈ Finset.range q, (N_nat : ℤ) := by
          refine Finset.sum_congr rfl (fun j hj => ?_)
          have hj_lt : j < q := Finset.mem_range.mp hj
          exact hn_lt j (by omega) (by omega)
        rw [this]
        simp
      have hs_def : P.sRem = P.degF - (N_nat : ℤ) * P.qFloor := rfl
      rw [hq_cast] at hhead
      linarith

    have hfilt_qp1 :
        Finset.univ.filter (fun ν : Fin N_nat => (a ν : ℤ) = P.qFloor + 1) =
          Finset.univ.filter (fun ν : Fin N_nat => q < a ν) := by
      ext ν
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have := ha_ge ν
      have := ha_le ν
      omega

    have hcard_qp1 :
        ((Finset.univ.filter (fun ν : Fin N_nat => (a ν : ℤ) = P.qFloor + 1)).card : ℤ) =
          P.sRem := by
      rw [hfilt_qp1]
      exact hnq_eq_s

    have hfilt_q :
        Finset.univ.filter (fun ν : Fin N_nat => (a ν : ℤ) = P.qFloor) =
          Finset.univ.filter (fun ν : Fin N_nat => ¬ (q < a ν)) := by
      ext ν
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have := ha_ge ν
      have := ha_le ν
      omega

    have hcard_sum :
        (Finset.univ.filter (fun ν : Fin N_nat => q < a ν)).card +
        (Finset.univ.filter (fun ν : Fin N_nat => ¬ (q < a ν))).card = N_nat := by
      have hones := Finset.sum_filter_add_sum_filter_not
        (Finset.univ : Finset (Fin N_nat)) (fun ν : Fin N_nat => q < a ν) (fun _ => (1 : ℕ))
      simpa using hones

    have hcard_q :
        ((Finset.univ.filter (fun ν : Fin N_nat => (a ν : ℤ) = P.qFloor)).card : ℤ) =
          (N_nat : ℤ) - P.sRem := by
      rw [hfilt_q]
      have h1 : ((Finset.univ.filter (fun ν : Fin N_nat => q < a ν)).card : ℤ) = P.sRem := hnq_eq_s
      omega

    exact ⟨ha_two, hcard_q, hcard_qp1⟩

/-- Paper, Remark 4.2(1)–(2): formal truncated Chern characters of both counterexamples. -/
theorem prove_remark_4_2_counterexamples : Remark42CounterexamplesProp := by
  intro m _
  by_cases hm : m = 2
  · dsimp only []
    rw [if_pos hm, if_pos hm]
    refine ⟨?_, ?_, ?_⟩ <;> norm_num
  · dsimp only []
    rw [if_neg hm, if_neg hm]
    refine ⟨?_, ?_, ?_⟩ <;> norm_num

end SurfaceConeMCM
