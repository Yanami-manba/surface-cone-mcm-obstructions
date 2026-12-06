/-
Copyright (c) 2026 Yanami-manba. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import Statement

/-!
# Commutative-Algebraic Regular-Sequence Transfers (Paper, §2 & §5)

Proves `ReynoldsDirectSummandRegularProp` (regular sequences descend along an `R`-linear
retraction `ρ : S →ₗ[R] R` of `algebraMap R S`, used for the Veronese invariant subring in
Corollary 1.3) and `FreeModuleRegularSequenceProp` (regular sequences on `A` remain regular on
every nonzero finite free `A`-module `Fin N → A`, used in Theorem 1.1(2) and Corollary 1.2).
-/

namespace SurfaceConeMCM

open Statement

universe u v w

private lemma linearMap_mem_ideal_smul_top {R : Type u} [CommRing R]
    {M : Type v} [AddCommGroup M] [Module R M]
    {M' : Type w} [AddCommGroup M'] [Module R M']
    (I : Ideal R) (f : M →ₗ[R] M') {x : M}
    (hx : x ∈ I • (⊤ : Submodule R M)) :
    f x ∈ I • (⊤ : Submodule R M') := by
  have hle : I • (⊤ : Submodule R M) ≤ (I • (⊤ : Submodule R M')).comap f := by
    refine Submodule.smul_le.mpr (fun r hr m _ => ?_)
    rw [Submodule.mem_comap, f.map_smul]
    exact Submodule.smul_mem_smul hr Submodule.mem_top
  exact hle hx

private lemma one_mem_smul_top_iff_eq_top {R : Type u} [CommRing R]
    {S : Type v} [CommRing S] [Algebra R S] (I : Ideal R) :
    (1 : S) ∈ I • (⊤ : Submodule R S) ↔ I • (⊤ : Submodule R S) = ⊤ := by
  constructor
  · intro h1
    rw [eq_top_iff]
    intro s _
    let mulRight : S →ₗ[R] S :=
      { toFun := fun y => y * s
        map_add' := fun a b => add_mul a b s
        map_smul' := fun r y => smul_mul_assoc r y s }
    have hs := linearMap_mem_ideal_smul_top I mulRight h1
    simpa [mulRight] using hs
  · intro htop
    rw [htop]
    exact Submodule.mem_top

/-- Paper, Proof of Corollary 1.3 (`(P^2, O(2), r=1)` Veronese endpoint): Reynolds direct-summand
transfer of `M`-regular sequences. -/
theorem prove_reynolds_summand_regular_sequence : ReynoldsDirectSummandRegularProp := by
  intro R _ S _ _ ρ hρ xs hregS
  obtain ⟨hproperS, hnzS⟩ := hregS
  let ι : R →ₗ[R] S := Algebra.linearMap R S
  refine ⟨?_, ?_⟩
  · intro htopR
    have h1R : (1 : R) ∈ prefixSubmodule R R xs xs.length := by
      rw [htopR]
      exact Submodule.mem_top
    have h1S : (1 : S) ∈ prefixSubmodule R S xs xs.length := by
      have := linearMap_mem_ideal_smul_top (Ideal.span {r : R | r ∈ xs.take xs.length}) ι h1R
      simpa [ι, prefixSubmodule] using this
    exact hproperS ((one_mem_smul_top_iff_eq_top _).mp h1S)
  · intro i r hr
    have hS : xs[i.val] • ι r ∈ prefixSubmodule R S xs i.val := by
      have hmap := linearMap_mem_ideal_smul_top (Ideal.span {a : R | a ∈ xs.take i.val}) ι hr
      rw [map_smul] at hmap
      exact hmap
    have hmemS : ι r ∈ prefixSubmodule R S xs i.val := hnzS i (ι r) hS
    have hmemR := linearMap_mem_ideal_smul_top (Ideal.span {a : R | a ∈ xs.take i.val}) ρ hmemS
    simpa [ι, prefixSubmodule, hρ r] using hmemR

private lemma pi_mem_ideal_smul_top_iff {A : Type} [CommRing A] {N : ℕ}
    (I : Ideal A) (v : Fin N → A) :
    v ∈ I • (⊤ : Submodule A (Fin N → A)) ↔
      ∀ k : Fin N, v k ∈ I • (⊤ : Submodule A A) := by
  constructor
  · intro hv k
    exact linearMap_mem_ideal_smul_top I (LinearMap.proj k) hv
  · intro hcoord
    have hv_eq : v = ∑ k : Fin N, Pi.single k (v k) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hv_eq]
    refine sum_mem (fun k _ => ?_)
    let singleMap : A →ₗ[A] (Fin N → A) := LinearMap.single A (fun _ : Fin N => A) k
    have := linearMap_mem_ideal_smul_top I singleMap (hcoord k)
    simpa [singleMap] using this

/-- Paper, Proof of Theorem 1.1(2) & Corollary 1.2: an `A`-regular sequence remains regular on
every nonzero finite free `A`-module `Fin N → A`. -/
theorem prove_free_module_regular_sequence : FreeModuleRegularSequenceProp := by
  intro A _ N hN xs hregA
  obtain ⟨hproperA, hnzA⟩ := hregA
  refine ⟨?_, ?_⟩
  · intro htopF
    let k0 : Fin N := ⟨0, hN⟩
    have hone_vec : (fun _ : Fin N => (1 : A)) ∈ prefixSubmodule A (Fin N → A) xs xs.length := by
      rw [htopF]
      exact Submodule.mem_top
    have hone_A : (1 : A) ∈ prefixSubmodule A A xs xs.length :=
      (pi_mem_ideal_smul_top_iff _ _).mp hone_vec k0
    exact hproperA ((one_mem_smul_top_iff_eq_top _).mp hone_A)
  · intro i v hv
    rw [prefixSubmodule, pi_mem_ideal_smul_top_iff] at hv ⊢
    intro k
    have hvk : xs[i.val] • v k ∈ prefixSubmodule A A xs i.val := hv k
    exact hnzA i (v k) hvk

end SurfaceConeMCM
