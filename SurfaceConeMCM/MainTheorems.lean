/-
Copyright (c) 2026 Yanami-manba. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import Statement
import SurfaceConeMCM.LatticePacking
import SurfaceConeMCM.PushforwardRR

/-!
# Main Obstruction, Boundary Ulrich Equivalence, and Replacement Bands (Paper, §1 & §5)

Proves `SharpLocalObstructionProp` (Theorem 1.1(1)), `BoundaryUlrichEquivalenceProp`
(Theorem 1.1(2)), `ACMReplacementBandProp` (Corollary 1.2), and `UlrichReplacementBandProp`
(Corollary 1.3) without custom axioms over `PolarizedConePackage`.
-/

namespace SurfaceConeMCM

open Statement

private lemma nat_list_sum_cast (l : List ℕ) :
    ((l.map (fun x : ℕ => (x : ℚ))).sum) = ((l.sum : ℕ) : ℚ) := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, ih, Nat.cast_add]

private lemma int_list_sum_cast (l : List ℤ) :
    ((l.map (fun x : ℤ => (x : ℚ))).sum) = ((l.sum : ℤ) : ℚ) := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, ih, Int.cast_add]

private lemma list_sum_div_const {α : Type} (l : List α) (f : α → ℚ) (c : ℚ) :
    (l.map (fun x => f x / c)).sum = (l.map f).sum / c := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

private lemma list_sum_nonneg_q {α : Type} (l : List α) (f : α → ℚ)
    (hf : ∀ x ∈ l, 0 ≤ f x) : 0 ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_nonneg (hf a List.mem_cons_self)
      (ih (fun x hx => hf x (List.mem_cons_of_mem a hx)))

private lemma list_forall_zero_q {α : Type} (l : List α) (f : α → ℚ)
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
      list_sum_nonneg_q tl f (fun x hx => hf x (List.mem_cons_of_mem a hx))
    have hfa : f a = 0 := by linarith
    have hstl : (tl.map f).sum = 0 := by linarith
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hxtl
    · exact hfa
    · exact ih (fun y hy => hf y (List.mem_cons_of_mem a hy)) hstl x hxtl

private lemma list_int_sum_eq_zero {α : Type} (l : List α) (f : α → ℤ)
    (hf : ∀ x ∈ l, f x = 0) : (l.map f).sum = 0 := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [hf a List.mem_cons_self, ih (fun x hx => hf x (List.mem_cons_of_mem a hx))]
    simp

private lemma factor_bounds {d : ℕ} (hd : 0 < d) (f : AlignedHNFactor d) :
    0 ≤ f.slope ∧ f.slope < 1 ∧ 0 ≤ f.defect := by
  have hud_pos : (0 : ℚ) < (f.u : ℚ) * (d : ℚ) :=
    mul_pos (by exact_mod_cast f.hu_pos) (by exact_mod_cast hd)
  have hslope0 : 0 ≤ f.slope := by
    unfold AlignedHNFactor.slope
    exact div_nonneg (by exact_mod_cast f.hb_nonneg) (le_of_lt hud_pos)
  have hslope1 : f.slope < 1 := by
    unfold AlignedHNFactor.slope
    rw [div_lt_one hud_pos]
    exact_mod_cast f.hb_lt
  have hd_pos : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
  have hu2d_pos : (0 : ℚ) < (f.u : ℚ) ^ 2 * (d : ℚ) :=
    mul_pos (pow_pos (by exact_mod_cast f.hu_pos) 2) hd_pos
  have hdef0 : 0 ≤ f.defect := by
    unfold AlignedHNFactor.defect
    have h1 : 0 ≤ f.delta_pair / ((f.u : ℚ) ^ 2 * (d : ℚ)) :=
      div_nonneg f.hdelta_nonneg (le_of_lt hu2d_pos)
    have h2 : f.z_sq_pair / (d : ℚ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg f.hz_nonpos (le_of_lt hd_pos)
    linarith
  exact ⟨hslope0, hslope1, hdef0⟩

private lemma fract_add_intCast (x : ℚ) (a : ℤ) :
    Int.fract (x + (a : ℚ)) = Int.fract x := by
  set q1 : ℤ := Int.floor (x + (a : ℚ))
  set q0 : ℤ := Int.floor x
  have h1_le : (q1 : ℚ) ≤ x + (a : ℚ) := Int.floor_le (x + (a : ℚ))
  have h1_lt : x + (a : ℚ) < (q1 : ℚ) + 1 := Int.lt_floor_add_one (x + (a : ℚ))
  have h0_le : (q0 : ℚ) ≤ x := Int.floor_le x
  have h0_lt : x < (q0 : ℚ) + 1 := Int.lt_floor_add_one x
  have hlt_up_q : (q1 : ℚ) < ((q0 + a + 1 : ℤ) : ℚ) := by
    push_cast
    linarith
  have hlt_up : q1 < q0 + a + 1 := by exact_mod_cast hlt_up_q
  have hlt_dn_q : ((q0 + a : ℤ) : ℚ) < ((q1 + 1 : ℤ) : ℚ) := by
    push_cast
    linarith
  have hlt_dn : q0 + a < q1 + 1 := by exact_mod_cast hlt_dn_q
  have hq_eq : q1 = q0 + a := by omega
  change (x + (a : ℚ)) - (q1 : ℚ) = x - (q0 : ℚ)
  rw [hq_eq]
  push_cast
  ring

private lemma list_b_deg_bounds {d : ℕ} :
    ∀ l : List (AlignedHNFactor d),
      0 ≤ (l.map AlignedHNFactor.b_deg).sum ∧
      (l.map AlignedHNFactor.b_deg).sum ≤ ((l.map AlignedHNFactor.u).sum : ℤ) * (d : ℤ) := by
  intro l
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    have ha0 := a.hb_nonneg
    have halt := a.hb_lt
    refine ⟨by linarith [ih.1], ?_⟩
    have hmul : ((a.u : ℤ) + ((tl.map AlignedHNFactor.u).sum : ℤ)) * (d : ℤ) =
        (a.u : ℤ) * (d : ℤ) + ((tl.map AlignedHNFactor.u).sum : ℤ) * (d : ℤ) := by ring
    linarith [ih.2]

lemma untwisted_deg_bounds (C : PolarizedConePackage) (r : ℕ) (hr : 0 < r)
    (P : C.AlignedRestriction r) :
    0 ≤ ((C.hnFactors r hr P).map AlignedHNFactor.b_deg).sum ∧
    ((C.hnFactors r hr P).map AlignedHNFactor.b_deg).sum < (r : ℤ) * (C.d : ℤ) := by
  have hranks := C.hhn_ranks r hr P
  cases hfs : C.hnFactors r hr P with
  | nil =>
    rw [hfs] at hranks
    simp at hranks
    omega
  | cons a tl =>
    rw [hfs] at hranks
    simp only [List.map_cons, List.sum_cons] at hranks ⊢
    obtain ⟨htl0, htl_le⟩ := list_b_deg_bounds tl
    have ha0 := a.hb_nonneg
    have halt := a.hb_lt
    refine ⟨by linarith, ?_⟩
    have hr_eq : (r : ℤ) = (a.u : ℤ) + ((tl.map AlignedHNFactor.u).sum : ℤ) := by
      omega
    rw [hr_eq]
    have hmul : ((a.u : ℤ) + ((tl.map AlignedHNFactor.u).sum : ℤ)) * (C.d : ℤ) =
        (a.u : ℤ) * (C.d : ℤ) + ((tl.map AlignedHNFactor.u).sum : ℤ) * (C.d : ℤ) := by ring
    linarith

/-- Master defect equation instantiated on any aligned restriction `P` in `C : PolarizedConePackage`. -/
lemma cone_master_identity (C : PolarizedConePackage) (r : ℕ) (hr : 0 < r)
    (P : C.AlignedRestriction r) :
    let F := C.latticeOf r hr P;
    let fs := C.hnFactors r hr P;
    (-C.I_rat) / (12 * (C.d : ℚ)) =
      F.epsLat +
        (fs.map (fun f => ((f.u : ℚ) / (r : ℚ)) *
          (f.slope * (1 - f.slope) + f.defect))).sum := by
  set F := C.latticeOf r hr P
  set a := C.latticeTwist r hr P
  set fs := C.hnFactors r hr P
  set wfs : List WeightedFactor :=
    fs.map (fun f => { u := (f.u : ℚ), m_i := f.slope, D_i := f.defect })
  have hr_ne : (r : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hr)
  have hd_ne : (C.d : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt C.hd)
  have hsum_u : (wfs.map WeightedFactor.u).sum = (r : ℚ) := by
    dsimp [wfs]
    rw [List.map_map]
    have h := C.hhn_ranks r hr P
    calc
      (fs.map (fun f : AlignedHNFactor C.d => (f.u : ℚ))).sum
          = ((fs.map AlignedHNFactor.u).map (fun x : ℕ => (x : ℚ))).sum := by
            rw [List.map_map]; rfl
      _ = (((fs.map AlignedHNFactor.u).sum : ℕ) : ℚ) := nat_list_sum_cast _
      _ = (r : ℚ) := by rw [h]

  have hwf_bounds : ∀ wf ∈ wfs, 0 ≤ wf.u ∧ 0 ≤ wf.m_i ∧ wf.m_i < 1 := by
    intro wf hwf
    rcases List.mem_map.mp hwf with ⟨f, _, rfl⟩
    obtain ⟨hs0, hs1, _⟩ := factor_bounds C.hd f
    exact ⟨Nat.cast_nonneg f.u, hs0, hs1⟩

  -- Identify the weighted mean of `wfs` with the untwisted slope `F.mF - a`:
  have hm0_eq :
      (wfs.map (fun g => (g.u / (r : ℚ)) * g.m_i)).sum = F.mF - (a : ℚ) := by
    dsimp [wfs]
    rw [List.map_map]
    simp only [Function.comp_def]
    have hcongr :
        fs.map (fun f : AlignedHNFactor C.d => ((f.u : ℚ) / (r : ℚ)) * f.slope) =
          fs.map (fun f : AlignedHNFactor C.d => (f.b_deg : ℚ) / ((r : ℚ) * (C.d : ℚ))) := by
      refine List.map_congr_left (fun f _ => ?_)
      have hu_ne : (f.u : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt f.hu_pos)
      unfold AlignedHNFactor.slope
      field_simp
    rw [hcongr, list_sum_div_const]
    have hsum_b :
        (fs.map (fun f : AlignedHNFactor C.d => (f.b_deg : ℚ))).sum =
          (F.degF : ℚ) - (r : ℚ) * (C.d : ℚ) * (a : ℚ) := by
      have hdeg_q :
          (F.degF : ℚ) =
            (((fs.map AlignedHNFactor.b_deg).sum : ℤ) : ℚ) +
              (r : ℚ) * (C.d : ℚ) * (a : ℚ) := by
        have h : F.degF = (fs.map AlignedHNFactor.b_deg).sum + (r : ℤ) * (C.d : ℤ) * a :=
          C.hhn_deg r hr P
        have hq := congrArg (fun z : ℤ => (z : ℚ)) h
        push_cast at hq
        rw [int_list_sum_cast] at hq
        exact hq
      have hcast_sum :
          (fs.map (fun f : AlignedHNFactor C.d => (f.b_deg : ℚ))).sum =
            (((fs.map AlignedHNFactor.b_deg).sum : ℤ) : ℚ) := by
        calc
          (fs.map (fun f : AlignedHNFactor C.d => (f.b_deg : ℚ))).sum
              = ((fs.map AlignedHNFactor.b_deg).map (fun x : ℤ => (x : ℚ))).sum := by
                rw [List.map_map]; rfl
          _ = (((fs.map AlignedHNFactor.b_deg).sum : ℤ) : ℚ) := int_list_sum_cast _
      linarith
    rw [hsum_b]
    unfold LayerProfile.mF
    have hN_cast : (F.N : ℚ) = (r : ℚ) * (C.d : ℚ) := by
      exact_mod_cast C.hlattice_rank r hr P
    rw [hN_cast]
    field_simp

  have hv_wfs :
      F.vF = -C.I_rat / (12 * (C.d : ℚ))
        - (wfs.map (fun g => (g.u / (r : ℚ)) * g.D_i)).sum
        + (wfs.map (fun g => (g.u / (r : ℚ)) *
            (g.m_i - (wfs.map (fun h => (h.u / (r : ℚ)) * h.m_i)).sum) ^ 2)).sum := by
    rw [hm0_eq]
    dsimp [wfs, PolarizedConePackage.I_rat]
    simp only [List.map_map]
    exact C.hhn_variance r hr P

  have hmaster :=
    (prove_master_defect_identity (r : ℚ) (C.d : ℚ) C.I_rat F.vF wfs
      hr_ne hd_ne hsum_u hwf_bounds hv_wfs).2
  dsimp only [] at hmaster ⊢
  rw [hm0_eq] at hmaster
  have hfract_shift : Int.fract (F.mF - (a : ℚ)) = Int.fract F.mF := by
    have h := fract_add_intCast (F.mF - (a : ℚ)) a
    rw [sub_add_cancel] at h
    exact h.symm
  rw [hfract_shift] at hmaster
  simpa [wfs, List.map_map, Function.comp_def, LayerProfile.epsLat] using hmaster

lemma cone_factor_sum_nonneg (C : PolarizedConePackage) (r : ℕ) (hr : 0 < r)
    (P : C.AlignedRestriction r) :
    0 ≤ ((C.hnFactors r hr P).map (fun f => ((f.u : ℚ) / (r : ℚ)) *
      (f.slope * (1 - f.slope) + f.defect))).sum := by
  have hr_pos : (0 : ℚ) < (r : ℚ) := by exact_mod_cast hr
  refine list_sum_nonneg_q _ _ (fun f _ => ?_)
  obtain ⟨hs0, hs1, hdef0⟩ := factor_bounds C.hd f
  have hu0 : (0 : ℚ) ≤ (f.u : ℚ) := by exact_mod_cast (Nat.zero_le f.u)
  exact mul_nonneg (div_nonneg hu0 (le_of_lt hr_pos))
    (add_nonneg (mul_nonneg hs0 (by linarith)) hdef0)

/-- Paper, Theorem 1.1(1): sharp local small-CM obstruction `I(X, H) ≤ 0` in all dimensions `m ≥ 2`. -/
theorem prove_sharp_local_obstruction : SharpLocalObstructionProp := by
  refine ⟨?_, ?_, ?_⟩
  · intro C r hr hexists
    have hM : Nonempty (C.LocalMCM r) := by
      rcases hexists with hL | hR
      · exact hL
      · rcases hR with ⟨N⟩
        exact ⟨C.completeMCM r hr N⟩
    rcases hM with ⟨M⟩
    set P := C.alignMCM r hr M
    have hmaster := cone_master_identity C r hr P
    obtain ⟨heps0, _, _⟩ := prove_fractional_part_lattice_bound (C.latticeOf r hr P)
    have hfsum0 := cone_factor_sum_nonneg C r hr P
    have hnegI_div_nonneg : 0 ≤ -C.I_rat / (12 * (C.d : ℚ)) := by linarith
    have h12d_pos : (0 : ℚ) < 12 * (C.d : ℚ) := by
      have : (0 : ℚ) < (C.d : ℚ) := by exact_mod_cast C.hd
      linarith
    have hI_le_q : (C.I_int : ℚ) ≤ 0 := by
      have hmul := mul_nonneg hnegI_div_nonneg (le_of_lt h12d_pos)
      have hsimp : (-C.I_rat / (12 * (C.d : ℚ))) * (12 * (C.d : ℚ)) = -C.I_rat :=
        div_mul_cancel₀ (-C.I_rat) (ne_of_gt h12d_pos)
      have hcast : (C.I_int : ℚ) = C.I_rat := by
        unfold PolarizedConePackage.I_int PolarizedConePackage.I_rat
        push_cast
        ring
      linarith
    exact_mod_cast hI_le_q
  · intro C σ r hr hm2 htwo ⟨M⟩
    -- Obtain `C.I_int ≤ 0` from the first part:
    set P := C.alignMCM r hr M
    have hmaster := cone_master_identity C r hr P
    obtain ⟨heps0, _, _⟩ := prove_fractional_part_lattice_bound (C.latticeOf r hr P)
    have hfsum0 := cone_factor_sum_nonneg C r hr P
    have h12d_pos : (0 : ℚ) < 12 * (C.d : ℚ) := by
      have : (0 : ℚ) < (C.d : ℚ) := by exact_mod_cast C.hd
      linarith
    have hnegI_div_nonneg : 0 ≤ -C.I_rat / (12 * (C.d : ℚ)) := by linarith
    have hI_le_q : C.I_rat ≤ 0 := by
      have hmul := mul_nonneg hnegI_div_nonneg (le_of_lt h12d_pos)
      have hsimp : (-C.I_rat / (12 * (C.d : ℚ))) * (12 * (C.d : ℚ)) = -C.I_rat :=
        div_mul_cancel₀ (-C.I_rat) (ne_of_gt h12d_pos)
      linarith
    have hI_int_le : C.I_int ≤ 0 := by
      have hcast : (C.I_int : ℚ) = C.I_rat := by
        unfold PolarizedConePackage.I_int PolarizedConePackage.I_rat
        push_cast; ring
      have : (C.I_int : ℚ) ≤ 0 := by linarith
      exact_mod_cast this
    unfold PolarizedConePackage.I_int at hI_int_le
    rw [hm2, htwo] at hI_int_le
    omega
  · intro m _
    ring

/-- Paper, Theorem 1.1(2): boundary `I(X, H) = 0` same-rank Ulrich equivalence and defect vanishing. -/
theorem prove_boundary_ulrich_equivalence : BoundaryUlrichEquivalenceProp := by
  intro C hI0 r hr
  have hI_rat0 : C.I_rat = 0 := by
    have hcast : C.I_rat = (C.I_int : ℚ) := by
      unfold PolarizedConePackage.I_int PolarizedConePackage.I_rat
      push_cast; ring
    rw [hcast, hI0]
    simp

  have haligned_vanish : ∀ P : C.AlignedRestriction r,
      (C.latticeOf r hr P).epsLat = 0 ∧
      ((C.hnFactors r hr P).map AlignedHNFactor.b_deg).sum = 0 ∧
      (C.latticeOf r hr P).degF = (r : ℤ) * (C.d : ℤ) * C.latticeTwist r hr P ∧
      ∀ f ∈ C.hnFactors r hr P, f.b_deg = 0 ∧ f.delta_pair = 0 ∧ f.z_sq_pair = 0 := by
    intro P
    have hmaster := cone_master_identity C r hr P
    rw [hI_rat0] at hmaster
    simp only [neg_zero, zero_div] at hmaster
    obtain ⟨heps0, _, _⟩ := prove_fractional_part_lattice_bound (C.latticeOf r hr P)
    have hfsum0 := cone_factor_sum_nonneg C r hr P
    have heps_zero : (C.latticeOf r hr P).epsLat = 0 := by linarith
    have hfsum_zero :
        ((C.hnFactors r hr P).map (fun f => ((f.u : ℚ) / (r : ℚ)) *
          (f.slope * (1 - f.slope) + f.defect))).sum = 0 := by linarith
    have hr_pos : (0 : ℚ) < (r : ℚ) := by exact_mod_cast hr
    have hterm_nonneg : ∀ f ∈ C.hnFactors r hr P,
        0 ≤ ((f.u : ℚ) / (r : ℚ)) * (f.slope * (1 - f.slope) + f.defect) := by
      intro f _
      obtain ⟨hs0, hs1, hdef0⟩ := factor_bounds C.hd f
      exact mul_nonneg (div_nonneg (by exact_mod_cast (Nat.zero_le f.u)) (le_of_lt hr_pos))
        (add_nonneg (mul_nonneg hs0 (by linarith)) hdef0)
    have hall_zero := list_forall_zero_q (C.hnFactors r hr P) _ hterm_nonneg hfsum_zero

    have hf_props : ∀ f ∈ C.hnFactors r hr P,
        f.b_deg = 0 ∧ f.delta_pair = 0 ∧ f.z_sq_pair = 0 := by
      intro f hf
      have hz := hall_zero f hf
      obtain ⟨hs0, hs1, hdef0⟩ := factor_bounds C.hd f
      have hw_pos : 0 < (f.u : ℚ) / (r : ℚ) :=
        div_pos (by exact_mod_cast f.hu_pos) hr_pos
      have hinner0 : f.slope * (1 - f.slope) + f.defect = 0 :=
        (mul_eq_zero.mp hz).resolve_left (ne_of_gt hw_pos)
      have hsl_nonneg : 0 ≤ f.slope * (1 - f.slope) := mul_nonneg hs0 (by linarith)
      have hsl_prod0 : f.slope * (1 - f.slope) = 0 := by linarith
      have hdef_zero : f.defect = 0 := by linarith
      have hslope_zero : f.slope = 0 :=
        (mul_eq_zero.mp hsl_prod0).resolve_right (by linarith)
      have hud_ne : ((f.u : ℚ) * (C.d : ℚ)) ≠ 0 :=
        mul_ne_zero (by exact_mod_cast (ne_of_gt f.hu_pos)) (by exact_mod_cast (ne_of_gt C.hd))
      have hb_zero_q : (f.b_deg : ℚ) = 0 := by
        unfold AlignedHNFactor.slope at hslope_zero
        exact (div_eq_zero_iff.mp hslope_zero).resolve_right hud_ne
      have hb_zero : f.b_deg = 0 := by exact_mod_cast hb_zero_q

      have hd_pos : (0 : ℚ) < (C.d : ℚ) := by exact_mod_cast C.hd
      have hu2d_pos : (0 : ℚ) < (f.u : ℚ) ^ 2 * (C.d : ℚ) :=
        mul_pos (pow_pos (by exact_mod_cast f.hu_pos) 2) hd_pos
      unfold AlignedHNFactor.defect at hdef_zero
      have ht1 : 0 ≤ f.delta_pair / ((f.u : ℚ) ^ 2 * (C.d : ℚ)) :=
        div_nonneg f.hdelta_nonneg (le_of_lt hu2d_pos)
      have ht2 : f.z_sq_pair / (C.d : ℚ) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg f.hz_nonpos (le_of_lt hd_pos)
      have hd1_zero : f.delta_pair / ((f.u : ℚ) ^ 2 * (C.d : ℚ)) = 0 := by linarith
      have hd2_zero : f.z_sq_pair / (C.d : ℚ) = 0 := by linarith
      have hdelta0 : f.delta_pair = 0 :=
        (div_eq_zero_iff.mp hd1_zero).resolve_right (ne_of_gt hu2d_pos)
      have hz0 : f.z_sq_pair = 0 :=
        (div_eq_zero_iff.mp hd2_zero).resolve_right (ne_of_gt hd_pos)
      exact ⟨hb_zero, hdelta0, hz0⟩

    have hb_sum0 : ((C.hnFactors r hr P).map AlignedHNFactor.b_deg).sum = 0 :=
      list_int_sum_eq_zero (C.hnFactors r hr P) AlignedHNFactor.b_deg
        (fun f hf => (hf_props f hf).1)

    have hdeg_twist : (C.latticeOf r hr P).degF = (r : ℤ) * (C.d : ℤ) * C.latticeTwist r hr P := by
      rw [C.hhn_deg r hr P, hb_sum0, zero_add]

    exact ⟨heps_zero, hb_sum0, hdeg_twist, hf_props⟩

  refine ⟨⟨?_, ?_⟩, haligned_vanish, ?_⟩
  · constructor
    · rintro ⟨M⟩
      set P := C.alignMCM r hr M
      obtain ⟨heps0, hb_sum0, _, _⟩ := haligned_vanish P
      exact ⟨C.sectionModule r hr (C.ulrichToACM r hr (C.promoteUlrich r hr P heps0 hb_sum0))⟩
    · rintro ⟨N⟩
      exact ⟨C.completeMCM r hr N⟩
  · constructor
    · rintro ⟨M⟩
      set P := C.alignMCM r hr M
      obtain ⟨heps0, hb_sum0, _, _⟩ := haligned_vanish P
      exact ⟨C.promoteUlrich r hr P heps0 hb_sum0⟩
    · rintro ⟨U⟩
      exact ⟨C.completeMCM r hr (C.sectionModule r hr (C.ulrichToACM r hr U))⟩
  · intro U
    obtain ⟨f, hlist, _, _, _⟩ := C.hulrich_single r hr U
    obtain ⟨_, _, _, hf_props⟩ := haligned_vanish (C.ulrichAligned r hr U)
    have hf_mem : f ∈ C.hnFactors r hr (C.ulrichAligned r hr U) := by
      rw [hlist]; simp
    obtain ⟨_, hdelta0, hz0⟩ := hf_props f hf_mem
    exact ⟨f, hlist, hdelta0, hz0⟩

private lemma epsLat_zero_of_acm_band (C : PolarizedConePackage) (r : ℕ) (hr : 0 < r)
    (hband : -C.I_rat < 24 / (r : ℚ)) (P : C.AlignedRestriction r) :
    (C.latticeOf r hr P).epsLat = 0 := by
  set F := C.latticeOf r hr P
  have hmaster := cone_master_identity C r hr P
  have hfsum0 := cone_factor_sum_nonneg C r hr P
  have heps_le : F.epsLat ≤ -C.I_rat / (12 * (C.d : ℚ)) := by linarith
  obtain ⟨_, _, k, hk_eq⟩ := prove_fractional_part_lattice_bound F
  have hFN : (F.N : ℚ) = (r : ℚ) * (C.d : ℚ) := by
    exact_mod_cast C.hlattice_rank r hr P
  rw [hFN] at hk_eq
  have hr_pos : (0 : ℚ) < (r : ℚ) := by exact_mod_cast hr
  have hd_pos : (0 : ℚ) < (C.d : ℚ) := by exact_mod_cast C.hd
  have _hd_ne : (C.d : ℚ) ≠ 0 := ne_of_gt hd_pos
  have hk_le : (k : ℚ) ≤ -(r : ℚ) * C.I_rat / 24 := by
    have hmul := mul_le_mul_of_nonneg_left heps_le
      (le_of_lt (div_pos (mul_pos hr_pos hd_pos) (by norm_num : (0 : ℚ) < 2)))
    have h1 : ((r : ℚ) * (C.d : ℚ) / 2) * F.epsLat = (k : ℚ) := by linarith
    have h2 : ((r : ℚ) * (C.d : ℚ) / 2) * (-C.I_rat / (12 * (C.d : ℚ))) =
        -(r : ℚ) * C.I_rat / 24 := by
      field_simp
      ring
    linarith
  have hlt_one : -(r : ℚ) * C.I_rat / 24 < 1 := by
    have hmul := (lt_div_iff₀ hr_pos).mp hband
    linarith
  have hk_lt_one_q : (k : ℚ) < 1 := lt_of_le_of_lt hk_le hlt_one
  have hk_lt_one : k < 1 := by exact_mod_cast hk_lt_one_q
  have hk0 : k = 0 := by omega
  rw [hk0] at hk_eq
  simp only [Nat.cast_zero, mul_zero] at hk_eq
  exact (mul_eq_zero.mp hk_eq).resolve_left (ne_of_gt (mul_pos hr_pos hd_pos))

/-- Paper, Corollary 1.2: positive-surplus `H`-ACM replacement band `0 ≤ -I(X, H) < 24 / r`. -/
theorem prove_acm_replacement_band : ACMReplacementBandProp := by
  intro C r hr _ hband
  refine ⟨?_, ?_⟩
  · constructor
    · rintro ⟨M⟩
      set P := C.alignMCM r hr M
      exact ⟨C.promoteACM r hr P (epsLat_zero_of_acm_band C r hr hband P)⟩
    · rintro ⟨E⟩
      exact ⟨C.completeMCM r hr (C.sectionModule r hr E)⟩
  · intro M
    set P := C.alignMCM r hr M
    obtain ⟨hs0, hslt⟩ := untwisted_deg_bounds C r hr P
    exact ⟨epsLat_zero_of_acm_band C r hr hband P, hs0, hslt⟩

private lemma list_term_le_sum {α : Type} (l : List α) (f : α → ℚ)
    (hf : ∀ x ∈ l, 0 ≤ f x) {a : α} (ha : a ∈ l) :
    f a ≤ (l.map f).sum := by
  induction l with
  | nil => cases ha
  | cons b tl ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp ha with rfl | hatl
    · have htl := list_sum_nonneg_q tl f (fun x hx => hf x (List.mem_cons_of_mem a hx))
      linarith
    · have hb := hf b List.mem_cons_self
      have hrec := ih (fun x hx => hf x (List.mem_cons_of_mem b hx)) hatl
      linarith

/-- Paper, Corollary 1.3: positive-surplus `H`-Ulrich replacement band `0 ≤ -I(X, H) < 12(d - 1)/(rd)`
and right-endpoint counterexample invariants in every dimension `m ≥ 2`. -/
theorem prove_ulrich_replacement_band_and_endpoints : UlrichReplacementBandProp := by
  refine ⟨?_, ?_, ?_⟩
  · intro C r hr hd2 _hnonneg hband
    have hr_pos : (0 : ℚ) < (r : ℚ) := by exact_mod_cast hr
    have hd_pos : (0 : ℚ) < (C.d : ℚ) := by exact_mod_cast C.hd
    have hd_ge2 : (2 : ℚ) ≤ (C.d : ℚ) := by exact_mod_cast hd2
    -- Note `12(d - 1)/(rd) < 24/r`:
    have hband_acm : -C.I_rat < 24 / (r : ℚ) := by
      have hnum : 12 * ((C.d : ℚ) - 1) < 24 * (C.d : ℚ) := by linarith
      have hdiv :
          12 * ((C.d : ℚ) - 1) / ((r : ℚ) * (C.d : ℚ)) < 24 / (r : ℚ) := by
        rw [div_lt_div_iff₀ (mul_pos hr_pos hd_pos) hr_pos]
        nlinarith
      exact lt_trans hband hdiv

    constructor
    · rintro ⟨M⟩
      set P := C.alignMCM r hr M
      set F := C.latticeOf r hr P
      set fs := C.hnFactors r hr P
      have hmaster := cone_master_identity C r hr P
      have hfsum0 := cone_factor_sum_nonneg C r hr P

      -- Deduce `F.epsLat = 0` just as in Corollary 1.2:
      have heps_le : F.epsLat ≤ -C.I_rat / (12 * (C.d : ℚ)) := by linarith
      obtain ⟨_, _, k, hk_eq⟩ := prove_fractional_part_lattice_bound F
      have hFN : (F.N : ℚ) = (r : ℚ) * (C.d : ℚ) := by
        exact_mod_cast C.hlattice_rank r hr P
      rw [hFN] at hk_eq
      have hk_le : (k : ℚ) ≤ -(r : ℚ) * C.I_rat / 24 := by
        have hmul := mul_le_mul_of_nonneg_left heps_le
          (le_of_lt (div_pos (mul_pos hr_pos hd_pos) (by norm_num : (0 : ℚ) < 2)))
        have h1 : ((r : ℚ) * (C.d : ℚ) / 2) * F.epsLat = (k : ℚ) := by linarith
        have h2 : ((r : ℚ) * (C.d : ℚ) / 2) * (-C.I_rat / (12 * (C.d : ℚ))) =
            -(r : ℚ) * C.I_rat / 24 := by
          field_simp; ring
        linarith
      have hlt_one : -(r : ℚ) * C.I_rat / 24 < 1 := by
        have hmul := (lt_div_iff₀ hr_pos).mp hband_acm
        linarith
      have hk_lt_one : k < 1 := by exact_mod_cast (lt_of_le_of_lt hk_le hlt_one)
      have hk0 : k = 0 := by omega
      rw [hk0] at hk_eq
      simp only [Nat.cast_zero, mul_zero] at hk_eq
      have heps0 : F.epsLat = 0 :=
        (mul_eq_zero.mp hk_eq).resolve_left (ne_of_gt (mul_pos hr_pos hd_pos))

      -- Now show `f.b_deg = 0` for every HN factor `f ∈ fs`:
      have hb_all_zero : ∀ f ∈ fs, f.b_deg = 0 := by
        intro f hf
        by_contra hb_ne
        have hb_ge1 : 1 ≤ f.b_deg := by
          have := f.hb_nonneg
          omega
        have hb_le : f.b_deg ≤ (f.u : ℤ) * (C.d : ℤ) - 1 := by
          have := f.hb_lt
          omega
        -- Discrete quadratic lower bound `b (u d - b) ≥ u d - 1`:
        have hquad_z :
            (f.u : ℤ) * (C.d : ℤ) - 1 ≤ f.b_deg * ((f.u : ℤ) * (C.d : ℤ) - f.b_deg) := by
          have hprod : 0 ≤ (f.b_deg - 1) * (((f.u : ℤ) * (C.d : ℤ) - 1) - f.b_deg) :=
            mul_nonneg (by omega) (by omega)
          nlinarith
        have hquad_q :
            (f.u : ℚ) * (C.d : ℚ) - 1 ≤
              (f.b_deg : ℚ) * ((f.u : ℚ) * (C.d : ℚ) - (f.b_deg : ℚ)) := by
          exact_mod_cast hquad_z

        have hu_ge1 : (1 : ℚ) ≤ (f.u : ℚ) := by exact_mod_cast f.hu_pos
        have hu_pos : (0 : ℚ) < (f.u : ℚ) := by exact_mod_cast f.hu_pos
        -- Compare `(u d - 1) / (r u d^2)` with `(d - 1) / (r d^2)`:
        have hstep1 :
            ((C.d : ℚ) - 1) / ((r : ℚ) * (C.d : ℚ) ^ 2) ≤
              ((f.u : ℚ) * (C.d : ℚ) - 1) / ((r : ℚ) * (f.u : ℚ) * (C.d : ℚ) ^ 2) := by
          rw [div_le_div_iff₀
            (mul_pos hr_pos (pow_pos hd_pos 2))
            (mul_pos (mul_pos hr_pos hu_pos) (pow_pos hd_pos 2))]
          have hrd2_nonneg : 0 ≤ (r : ℚ) * (C.d : ℚ) ^ 2 :=
            le_of_lt (mul_pos hr_pos (pow_pos hd_pos 2))
          nlinarith [mul_nonneg (sub_nonneg.mpr hu_ge1) hrd2_nonneg]

        have hstep2 :
            ((f.u : ℚ) * (C.d : ℚ) - 1) / ((r : ℚ) * (f.u : ℚ) * (C.d : ℚ) ^ 2) ≤
              ((f.u : ℚ) / (r : ℚ)) * (f.slope * (1 - f.slope)) := by
          have hrhs_eq :
              ((f.u : ℚ) / (r : ℚ)) * (f.slope * (1 - f.slope)) =
                ((f.b_deg : ℚ) * ((f.u : ℚ) * (C.d : ℚ) - (f.b_deg : ℚ))) /
                  ((r : ℚ) * (f.u : ℚ) * (C.d : ℚ) ^ 2) := by
            unfold AlignedHNFactor.slope
            field_simp
          rw [hrhs_eq]
          exact div_le_div_of_nonneg_right hquad_q
            (le_of_lt (mul_pos (mul_pos hr_pos hu_pos) (pow_pos hd_pos 2)))

        obtain ⟨_, _, hdef0⟩ := factor_bounds C.hd f
        have hterm_ge :
            ((C.d : ℚ) - 1) / ((r : ℚ) * (C.d : ℚ) ^ 2) ≤
              ((f.u : ℚ) / (r : ℚ)) * (f.slope * (1 - f.slope) + f.defect) := by
          have hadd :
              ((f.u : ℚ) / (r : ℚ)) * (f.slope * (1 - f.slope)) ≤
                ((f.u : ℚ) / (r : ℚ)) * (f.slope * (1 - f.slope) + f.defect) := by
            nlinarith [div_pos hu_pos hr_pos]
          exact le_trans (le_trans hstep1 hstep2) hadd

        have hsum_ge :
            ((f.u : ℚ) / (r : ℚ)) * (f.slope * (1 - f.slope) + f.defect) ≤
              (fs.map (fun g => ((g.u : ℚ) / (r : ℚ)) *
                (g.slope * (1 - g.slope) + g.defect))).sum := by
          refine list_term_le_sum fs _ (fun g _ => ?_) hf
          obtain ⟨gs0, gs1, gdef0⟩ := factor_bounds C.hd g
          exact mul_nonneg (div_nonneg (by exact_mod_cast (Nat.zero_le g.u)) (le_of_lt hr_pos))
            (add_nonneg (mul_nonneg gs0 (by linarith)) gdef0)

        have hlt_master :
            -C.I_rat / (12 * (C.d : ℚ)) <
              ((C.d : ℚ) - 1) / ((r : ℚ) * (C.d : ℚ) ^ 2) := by
          rw [div_lt_div_iff₀
            (by linarith : (0 : ℚ) < 12 * (C.d : ℚ))
            (mul_pos hr_pos (pow_pos hd_pos 2))]
          have hmul := (lt_div_iff₀ (mul_pos hr_pos hd_pos)).mp hband
          nlinarith
        linarith

      have hb_sum0 : (fs.map AlignedHNFactor.b_deg).sum = 0 :=
        list_int_sum_eq_zero fs AlignedHNFactor.b_deg hb_all_zero

      exact ⟨C.promoteUlrich r hr P heps0 hb_sum0⟩
    · rintro ⟨U⟩
      exact ⟨C.completeMCM r hr (C.sectionModule r hr (C.ulrichToACM r hr U))⟩
  · refine ⟨by norm_num, by norm_num, by omega⟩
  · intro m _hm3
    refine ⟨by ring, by ring, ?_⟩
    have h1 : ((-(m : ℤ) + ((m : ℤ) + 1)) * 2 / 2 : ℤ) = 1 := by omega
    rw [h1]
    omega

end SurfaceConeMCM
