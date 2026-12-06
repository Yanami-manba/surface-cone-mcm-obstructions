/-
Copyright (c) 2026 Yanami-manba. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import Statement

/-!
# Pushforward Riemann–Roch and Master Defect Identity (Paper, §5, Lemma 5.1 & eq. (5.5))

Proves `ToddAndPushforwardRRProp` (formal Todd series of `P^m` modulo `h^3` for all `m ∈ ℕ` and
universal algebraic equivalence of the top three HRR coefficients on `X` and `P^m`) and
`MasterDefectIdentityProp` (exact cancellation of the `1/4` variance loss across arbitrary
finite Harder–Narasimhan filtrations in the aligned unit slope window).
-/

namespace SurfaceConeMCM

open Statement

/-- Paper, Lemma 5.1: formal Todd expansion of `P^m` mod `h^3` and pushforward slope/variance formulas. -/
theorem prove_todd_and_pushforward_rr : ToddAndPushforwardRRProp := by
  refine ⟨?_, ?_⟩
  · intro m
    induction m with
    | zero =>
      simp only [truncPow2, truncMul2]
      norm_num
    | succ k ih =>
      change truncMul2 (truncPow2 (1, 1 / 2, 1 / 12) (k + 1)) (1, 1 / 2, 1 / 12) = _
      rw [ih]
      unfold truncMul2
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · ring
      · push_cast; ring
      · push_cast; ring
  · intro m d K_H K2 c2 u c1_H nu_K z_sq delta_G b v hd hu
    intro lam mu_G a_G I_XH D_G nu_sq ch2_over_u hb_eq hv_eq
    have hb_mul : (b + (m + 1) / 2) * d = c1_H / u - K_H / 2 :=
      (eq_div_iff hd).mp hb_eq
    have hb_poly : (2 * b + m + 1) * d * u = 2 * c1_H - K_H * u := by
      have hcu : (c1_H / u) * u = c1_H := div_mul_cancel₀ c1_H hu
      linear_combination 2 * u * hb_mul + 2 * hcu
    have hb : b = mu_G - (lam + m + 1) / 2 := by
      dsimp [mu_G, lam]
      field_simp
      linarith
    refine ⟨hb, ?_⟩
    have ha : b + (m + 1) / 2 = a_G := by
      dsimp [a_G, mu_G, lam]
      linarith [hb]
    rw [ha] at hv_eq
    have hv_mul :
        (v / 2 + a_G ^ 2 / 2 - (m + 1) / 24) * d =
          ch2_over_u - nu_K / 2 + (K2 + c2) / 12 :=
      (eq_div_iff hd).mp hv_eq
    dsimp [ch2_over_u, nu_sq] at hv_mul
    have hu2_ne : u ^ 2 ≠ 0 := pow_ne_zero 2 hu
    have hv_poly :
        (12 * v + 12 * a_G ^ 2 - (m + 1)) * d * u ^ 2 =
          12 * (a_G ^ 2 * d + z_sq + nu_K - K2 / 4) * u ^ 2 - 12 * delta_G -
            12 * nu_K * u ^ 2 + 2 * (K2 + c2) * u ^ 2 := by
      have hdel : (delta_G / (2 * u ^ 2)) * (24 * u ^ 2) = 12 * delta_G := by
        field_simp
        ring
      calc
        (12 * v + 12 * a_G ^ 2 - (m + 1)) * d * u ^ 2
            = ((v / 2 + a_G ^ 2 / 2 - (m + 1) / 24) * d) * (24 * u ^ 2) := by ring
        _ = ((a_G ^ 2 * d + z_sq + nu_K - K2 / 4) / 2 - delta_G / (2 * u ^ 2) -
              nu_K / 2 + (K2 + c2) / 12) * (24 * u ^ 2) := by rw [hv_mul]
        _ = 12 * (a_G ^ 2 * d + z_sq + nu_K - K2 / 4) * u ^ 2 -
              (delta_G / (2 * u ^ 2)) * (24 * u ^ 2) -
              12 * nu_K * u ^ 2 + 2 * (K2 + c2) * u ^ 2 := by ring
        _ = 12 * (a_G ^ 2 * d + z_sq + nu_K - K2 / 4) * u ^ 2 - 12 * delta_G -
              12 * nu_K * u ^ 2 + 2 * (K2 + c2) * u ^ 2 := by rw [hdel]
    dsimp [I_XH, D_G]
    field_simp
    linarith

private lemma list_map_sum_add {α : Type} (l : List α) (f g : α → ℚ) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

private lemma list_map_sum_sub {α : Type} (l : List α) (f g : α → ℚ) :
    (l.map (fun x => f x - g x)).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

private lemma list_map_sum_const_mul {α : Type} (l : List α) (c : ℚ) (f : α → ℚ) :
    (l.map (fun x => c * f x)).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

private lemma list_map_sum_mul_const {α : Type} (l : List α) (f : α → ℚ) (c : ℚ) :
    (l.map (fun x => f x * c)).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

private lemma list_sum_nonneg_of_forall {α : Type} (l : List α) (f : α → ℚ)
    (hf : ∀ x ∈ l, 0 ≤ f x) : 0 ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_nonneg (hf a List.mem_cons_self)
      (ih (fun x hx => hf x (List.mem_cons_of_mem a hx)))

private lemma list_forall_zero_of_sum_eq_zero {α : Type} (l : List α) (f : α → ℚ)
    (hf : ∀ x ∈ l, 0 ≤ f x) (h0 : (l.map f).sum = 0) :
    ∀ x ∈ l, f x = 0 := by
  induction l with
  | nil =>
    intro _ hx
    cases hx
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons] at h0
    have ha0 : 0 ≤ f a := hf a List.mem_cons_self
    have htl0 : 0 ≤ (tl.map f).sum :=
      list_sum_nonneg_of_forall tl f (fun x hx => hf x (List.mem_cons_of_mem a hx))
    have hfa : f a = 0 := by linarith
    have hstl : (tl.map f).sum = 0 := by linarith
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hxtl
    · exact hfa
    · exact ih (fun y hy => hf y (List.mem_cons_of_mem a hy)) hstl x hxtl

/-- Paper, Proof of Theorem 1.1, eqs. (5.4)–(5.5): cancellation of the `1/4` variance loss and
universal master defect identity across aligned HN filtrations. -/
theorem prove_master_defect_identity : MasterDefectIdentityProp := by
  intro r d I_XH v_F factors hr hd hsum_u hf_bounds m_F hv_F eps_lat
  -- First establish `0 < r` from `r = ∑ f.u`, `f.u ≥ 0`, and `r ≠ 0`:
  have hr_nonneg : 0 ≤ r := by
    rw [← hsum_u]
    exact list_sum_nonneg_of_forall factors WeightedFactor.u
      (fun f hf => (hf_bounds f hf).1)
  have hr_pos : 0 < r := lt_of_le_of_ne hr_nonneg (Ne.symm hr)
  -- Weight normalization `∑ (f.u / r) = 1`:
  have hw_one : (factors.map (fun f : WeightedFactor => f.u / r)).sum = 1 := by
    have h1 :
        (factors.map (fun f : WeightedFactor => f.u * r⁻¹)).sum =
          (factors.map WeightedFactor.u).sum * r⁻¹ :=
      list_map_sum_mul_const factors WeightedFactor.u r⁻¹
    simp only [div_eq_mul_inv]
    rw [h1, hsum_u, mul_inv_cancel₀ hr]

  -- Show `0 ≤ m_F` and `m_F < 1`:
  have hmF_nonneg : 0 ≤ m_F := by
    refine list_sum_nonneg_of_forall factors (fun f => (f.u / r) * f.m_i) (fun f hf => ?_)
    obtain ⟨hu0, hm0, _⟩ := hf_bounds f hf
    exact mul_nonneg (div_nonneg hu0 (le_of_lt hr_pos)) hm0

  have hmF_lt_one : m_F < 1 := by
    have hdiff_eq :
        1 - m_F = (factors.map (fun f => (f.u / r) * (1 - f.m_i))).sum := by
      have hsub := list_map_sum_sub factors
        (fun f : WeightedFactor => f.u / r)
        (fun f : WeightedFactor => (f.u / r) * f.m_i)
      have hcongr :
          factors.map (fun f => (f.u / r) * (1 - f.m_i)) =
            factors.map (fun f => f.u / r - (f.u / r) * f.m_i) := by
        refine List.map_congr_left (fun f _ => ?_)
        ring
      rw [hcongr, hsub, hw_one]
    have hnonneg : 0 ≤ (factors.map (fun f => (f.u / r) * (1 - f.m_i))).sum := by
      refine list_sum_nonneg_of_forall factors _ (fun f hf => ?_)
      obtain ⟨hu0, _, hm1⟩ := hf_bounds f hf
      exact mul_nonneg (div_nonneg hu0 (le_of_lt hr_pos)) (by linarith)
    have hne_zero : (factors.map (fun f => (f.u / r) * (1 - f.m_i))).sum ≠ 0 := by
      intro hzero
      have hall := list_forall_zero_of_sum_eq_zero factors
        (fun f => (f.u / r) * (1 - f.m_i))
        (fun f hf => by
          obtain ⟨hu0, _, hm1⟩ := hf_bounds f hf
          exact mul_nonneg (div_nonneg hu0 (le_of_lt hr_pos)) (by linarith))
        hzero
      have hu_zero : ∀ f ∈ factors, f.u = 0 := by
        intro f hf
        have hprod := hall f hf
        obtain ⟨_, _, hm1⟩ := hf_bounds f hf
        have h1m : 1 - f.m_i ≠ 0 := by linarith
        have hur0 : f.u / r = 0 := (mul_eq_zero.mp hprod).resolve_right h1m
        exact (div_eq_zero_iff.mp hur0).resolve_right hr
      have hsum0 : (factors.map WeightedFactor.u).sum = 0 := by
        have hle0 : (factors.map WeightedFactor.u).sum ≤ 0 := by
          have : factors.map WeightedFactor.u = factors.map (fun _ => (0 : ℚ)) :=
            List.map_congr_left (fun f hf => hu_zero f hf)
          rw [this]
          simp
        linarith [hr_nonneg]
      exact hr (hsum_u.symm.trans hsum0)
    have hpos : 0 < 1 - m_F := by
      rw [hdiff_eq]
      exact lt_of_le_of_ne hnonneg (Ne.symm hne_zero)
    linarith

  have hfloor0 : Int.floor m_F = 0 :=
    Int.floor_eq_iff.mpr ⟨by simpa using hmF_nonneg, by simpa using hmF_lt_one⟩
  have hfract : Int.fract m_F = m_F := by
    rw [Int.fract, hfloor0]
    simp

  -- Variance cancellation identity:
  -- `∑ (u/r) (m_i - m_F)^2 = ∑ (u/r) m_i^2 - m_F^2`
  have hvar_expand :
      (factors.map (fun f => (f.u / r) * (f.m_i - m_F) ^ 2)).sum =
        (factors.map (fun f => (f.u / r) * f.m_i ^ 2)).sum - m_F ^ 2 := by
    have hcongr :
        factors.map (fun f => (f.u / r) * (f.m_i - m_F) ^ 2) =
          factors.map (fun f =>
            ((f.u / r) * f.m_i ^ 2 - (2 * m_F) * ((f.u / r) * f.m_i)) +
              m_F ^ 2 * (f.u / r)) := by
      refine List.map_congr_left (fun f _ => ?_)
      ring
    rw [hcongr, list_map_sum_add, list_map_sum_sub,
        list_map_sum_const_mul, list_map_sum_const_mul, hw_one]
    dsimp [m_F]
    ring

  -- Also expand `∑ (u/r) (m_i (1 - m_i) + D_i)`:
  have hrhs_expand :
      (factors.map (fun f => (f.u / r) * (f.m_i * (1 - f.m_i) + f.D_i))).sum =
        m_F - (factors.map (fun f => (f.u / r) * f.m_i ^ 2)).sum +
          (factors.map (fun f => (f.u / r) * f.D_i)).sum := by
    have hcongr :
        factors.map (fun f => (f.u / r) * (f.m_i * (1 - f.m_i) + f.D_i)) =
          factors.map (fun f =>
            ((f.u / r) * f.m_i - (f.u / r) * f.m_i ^ 2) + (f.u / r) * f.D_i) := by
      refine List.map_congr_left (fun f _ => ?_)
      ring
    rw [hcongr, list_map_sum_add, list_map_sum_sub]

  refine ⟨hfract, ?_⟩
  dsimp [eps_lat]
  rw [hfract, hv_F, hvar_expand, hrhs_expand]
  ring

end SurfaceConeMCM
