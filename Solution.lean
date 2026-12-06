/-
Copyright (c) 2026 Yanami-manba. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import Statement
import SurfaceConeMCM

/-!
# Complete Machine-Checked Solutions (`Solution.lean`)

Connects each of the sixteen trusted theorem declarations in `Challenge.lean` to its proof in
`SurfaceConeMCM/`. Contains zero `sorry` placeholders and declares zero custom axioms.
-/

namespace Solution

open Statement

theorem layer_packing_identity : LayerPackingIdentityProp :=
  SurfaceConeMCM.prove_layer_packing_identity

theorem fractional_part_lattice_bound : FractionalPartLatticeBoundProp :=
  SurfaceConeMCM.prove_fractional_part_lattice_bound

theorem plane_euler_minimum : PlaneEulerMinProp :=
  SurfaceConeMCM.prove_plane_euler_minimum

theorem layer_and_smith_rigidity : LayerAndSmithRigidityProp :=
  SurfaceConeMCM.prove_layer_and_smith_rigidity

theorem remark_4_2_counterexamples : Remark42CounterexamplesProp :=
  SurfaceConeMCM.prove_remark_4_2_counterexamples

theorem window_alignment_termination : WindowAlignmentTerminationProp :=
  SurfaceConeMCM.prove_window_alignment_termination

theorem reynolds_summand_regular_sequence : ReynoldsDirectSummandRegularProp :=
  SurfaceConeMCM.prove_reynolds_summand_regular_sequence

theorem free_module_regular_sequence : FreeModuleRegularSequenceProp :=
  SurfaceConeMCM.prove_free_module_regular_sequence

theorem todd_and_pushforward_rr : ToddAndPushforwardRRProp :=
  SurfaceConeMCM.prove_todd_and_pushforward_rr

theorem master_defect_identity : MasterDefectIdentityProp :=
  SurfaceConeMCM.prove_master_defect_identity

theorem sharp_local_obstruction : SharpLocalObstructionProp :=
  SurfaceConeMCM.prove_sharp_local_obstruction

theorem boundary_ulrich_equivalence : BoundaryUlrichEquivalenceProp :=
  SurfaceConeMCM.prove_boundary_ulrich_equivalence

theorem acm_replacement_band : ACMReplacementBandProp :=
  SurfaceConeMCM.prove_acm_replacement_band

theorem ulrich_replacement_band_and_endpoints : UlrichReplacementBandProp :=
  SurfaceConeMCM.prove_ulrich_replacement_band_and_endpoints

theorem segre_products_and_uncovered_cones : SegreProductsAndUncoveredConesProp :=
  SurfaceConeMCM.prove_segre_products_and_uncovered_cones

theorem kummer_quadrangle_surfaces_and_gap_cones : KummerQuadrangleAndSurfaceGapProp :=
  SurfaceConeMCM.prove_kummer_quadrangle_surfaces_and_gap_cones

end Solution
