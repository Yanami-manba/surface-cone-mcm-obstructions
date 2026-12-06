/-
Copyright (c) 2026 Yanami-manba. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import Statement

/-!
# Segre Products and Complete-Quadrangle Kummer Surfaces (Paper, §6, Corollary 6.1 & Examples 6.2–6.3)

Proves `SegreProductsAndUncoveredConesProp` and `KummerQuadrangleAndSurfaceGapProp`
unconditionally for all dimensions `m ≥ 2`, all Kummer exponents `n ≥ 2`, and all integers `q ≥ 1`.
-/

namespace SurfaceConeMCM

open Statement

private lemma two_mul_choose_two (n : ℕ) :
    2 * (Nat.choose n 2 : ℚ) = (n : ℚ) * ((n : ℚ) - 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hch : Nat.choose (k + 1) 2 = Nat.choose k 1 + Nat.choose k 2 := rfl
    rw [hch, Nat.choose_one_right, Nat.cast_add]
    push_cast
    linarith

private lemma not_prior_ac2611_of_bounds {d σ lam : ℚ}
    (hd : 0 < d) (hσ_lt_4d : σ ≤ 4 * d) (hlam_gt_5 : 5 < lam) :
    ¬ PriorAC2611Applies d σ lam := by
  rintro ⟨q, hq1, hbranch⟩
  by_cases hq_eq1 : q = 1
  · subst hq_eq1
    push_cast at hbranch
    rcases hbranch with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
  · have hq_ge2_nat : 2 ≤ q := by omega
    have hq_ge2 : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq_ge2_nat
    have hq2_ge4 : (4 : ℚ) ≤ (q : ℚ) ^ 2 := by nlinarith
    have hq2d : 4 * d ≤ (q : ℚ) ^ 2 * d := mul_le_mul_of_nonneg_right hq2_ge4 (le_of_lt hd)
    rcases hbranch with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith

/-- Paper, Corollary 6.1 & Example 6.2: Segre product formula `I(Y × P^{m-2}, H) = 3(σ(Y) - (m-1)^2 d_Y)`
for all `m ≥ 2`, plus Hesse `Y_4 × P^1` and quadrangle products `X_n × P^4` (`20 ≤ n ≤ 24`). -/
theorem prove_segre_products_and_uncovered_cones : SegreProductsAndUncoveredConesProp := by
  refine ⟨?_, ?_, ?_⟩
  · intro m hm2 d_Y sig_Y
    have hc1 := two_mul_choose_two m
    have hc2 := two_mul_choose_two (m - 2)
    have hsub : ((m - 2 : ℕ) : ℚ) = (m : ℚ) - 2 := by
      rw [Nat.cast_sub hm2]
      norm_num
    rw [hsub] at hc2
    dsimp only []
    -- Multiply by 2 and simplify via `hc1` and `hc2`:
    have h2 :
        2 * ((3 * sig_Y + ((m : ℚ) - 1) * (Nat.choose (m - 2) 2 : ℚ) * d_Y) -
          ((m : ℚ) + 1) * ((Nat.choose m 2 : ℚ) * d_Y)) =
        2 * (3 * (sig_Y - ((m : ℚ) - 1) ^ 2 * d_Y)) := by
      have hterm1 :
          ((m : ℚ) - 1) * (2 * (Nat.choose (m - 2) 2 : ℚ)) * d_Y =
            ((m : ℚ) - 1) * (((m : ℚ) - 2) * ((m : ℚ) - 3)) * d_Y := by
        rw [hc2]; ring
      have hterm2 :
          ((m : ℚ) + 1) * (2 * (Nat.choose m 2 : ℚ)) * d_Y =
            ((m : ℚ) + 1) * ((m : ℚ) * ((m : ℚ) - 1)) * d_Y := by
        rw [hc1]
      linarith
    linarith
  · -- Hesse threefold `Y_4 × P^1`:
    dsimp only []
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    exact not_prior_ac2611_of_bounds (by norm_num) (by norm_num) (by norm_num)
  · -- Complete-quadrangle products `m = 6`, `20 ≤ n ≤ 24`:
    intro n hn20 hn24
    interval_cases n <;>
    · dsimp only []
      refine ⟨by norm_num, by norm_num, ?_⟩
      exact not_prior_ac2611_of_bounds (by norm_num) (by norm_num) (by norm_num)

private lemma three_dvd_kummer_theta (n : ℤ) : (3 : ℤ) ∣ n ^ 3 * (n ^ 2 - 10) := by
  have hmod0 : 0 ≤ n % 3 := Int.emod_nonneg n (by norm_num)
  have hmod3 : n % 3 < 3 := Int.emod_lt_of_pos n (by norm_num)
  have hdiv : n = 3 * (n / 3) + n % 3 := by omega
  set k : ℤ := n / 3
  set r : ℤ := n % 3
  have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hr_cases with hr0 | hr1 | hr2
  · refine ⟨9 * k ^ 3 * (9 * k ^ 2 - 10), ?_⟩
    rw [hdiv, hr0]; ring
  · refine ⟨(3 * k + 1) ^ 3 * (3 * k ^ 2 + 2 * k - 3), ?_⟩
    rw [hdiv, hr1]; ring
  · refine ⟨(3 * k + 2) ^ 3 * (3 * k ^ 2 + 4 * k - 2), ?_⟩
    rw [hdiv, hr2]; ring

/-- Paper, §6.2 & Example 6.3: intersection-algebraic Hurwitz and branch-stratum Euler formulas for
all `n ≥ 2` and explicit surface cones `(X_10, J_10 + 4 C_10)` and `(X_14, 4 J_14 + C_14)` in
`5 < λ ≤ 6` with `d < σ < 2d`. -/
theorem prove_kummer_quadrangle_surfaces_and_gap_cones : KummerQuadrangleAndSurfaceGapProp := by
  refine ⟨?_, ?_, ?_⟩
  · intro n _
    have hK_pull :
        ∀ i : Fin 5,
          n * (![-3, 1, 1, 1, 1] : Fin 5 → ℤ) i + (n - 1) * (![6, -2, -2, -2, -2] : Fin 5 → ℤ) i =
            (n - 2) * ((![1, 0, 0, 0, 0] : Fin 5 → ℤ) i + (![2, -1, -1, -1, -1] : Fin 5 → ℤ) i) := by
      intro i
      fin_cases i <;> simp <;> ring
    have hdot_ll : bl4Dot ![1, 0, 0, 0, 0] ![1, 0, 0, 0, 0] = 1 := by
      unfold bl4Dot; simp
    have hdot_lC : bl4Dot ![1, 0, 0, 0, 0] ![2, -1, -1, -1, -1] = 2 := by
      unfold bl4Dot; simp
    have hdot_CC : bl4Dot ![2, -1, -1, -1, -1] ![2, -1, -1, -1, -1] = 0 := by
      unfold bl4Dot; simp
    have hdot_KK :
        bl4Dot
          (fun i : Fin 5 => n * (![-3, 1, 1, 1, 1] : Fin 5 → ℤ) i + (n - 1) * (![6, -2, -2, -2, -2] : Fin 5 → ℤ) i)
          (fun i : Fin 5 => n * (![-3, 1, 1, 1, 1] : Fin 5 → ℤ) i + (n - 1) * (![6, -2, -2, -2, -2] : Fin 5 → ℤ) i) =
          5 * (n - 2) ^ 2 := by
      unfold bl4Dot
      simp
      ring
    refine ⟨hK_pull, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hdot_ll]; ring
    · rw [hdot_lC]; ring
    · rw [hdot_CC]; ring
    · rw [hdot_KK]
    · dsimp only []; ring
    · dsimp only []; rw [hdot_KK]; ring
    · dsimp only []
      rw [hdot_KK]
      have htheta :
          5 * (n - 2) ^ 2 * n ^ 3 -
              2 * (n ^ 5 * ((3 + 4) - (10 * (2 - 3) + 15)) + n ^ 4 * (10 * (2 - 3)) + n ^ 3 * 15) =
            n ^ 3 * (n ^ 2 - 10) := by ring
      rw [htheta]
      exact three_dvd_kummer_theta n
    · intro p b
      refine ⟨?_, ?_⟩
      · congr 1; unfold bl4Dot; simp; ring
      · congr 1; unfold bl4Dot; simp; ring
  · refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    exact not_prior_ac2611_of_bounds (by norm_num) (by norm_num) (by norm_num)
  · refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    exact not_prior_ac2611_of_bounds (by norm_num) (by norm_num) (by norm_num)

end SurfaceConeMCM
