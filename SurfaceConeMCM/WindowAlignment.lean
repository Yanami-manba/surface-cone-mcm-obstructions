/-
Copyright (c) 2026 Yanami-manba. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import Statement

/-!
# Finite Alignment to Prescribed Harder–Narasimhan Windows (Paper, §3, Lemma 3.1)

Proves `WindowAlignmentTerminationProp`: starting from `μmax 0 < α + 1`, any sequence of
elementary transforms along `X` that increases the average slope `μ` by at least `1 / r` while
`μmin t < α` and keeps `μmin ≤ μ ≤ μmax < α + 1` must reach `α ≤ μmin t` in at most
`⌊r (α + 1 - μ 0)⌋₊` steps.
-/

namespace SurfaceConeMCM

open Statement

/-- Paper, Lemma 3.1: finite termination of elementary modifications into `[α, α + 1)`. -/
theorem prove_window_alignment_termination : WindowAlignmentTerminationProp := by
  intro r hr α μmin μ μmax hle hmax0 hstep
  set B : ℕ := Nat.floor ((r : ℚ) * (α + 1 - μ 0))
  by_contra hno
  push Not at hno
  -- Show inductively for all `t ≤ B + 1` that `μ 0 + t / r ≤ μ t` and `μmax t < α + 1`:
  have hind : ∀ t : ℕ, t ≤ B + 1 →
      μ 0 + (t : ℚ) / (r : ℚ) ≤ μ t ∧ μmax t < α + 1 := by
    intro t ht
    induction t with
    | zero =>
      simp [hmax0]
    | succ k ih =>
      have hk_le : k ≤ B := by omega
      obtain ⟨hμk, hmaxk⟩ := ih (by omega)
      have hlt_α : μmin k < α := by
        by_contra hge
        have hge' : α ≤ μmin k := not_lt.mp hge
        exact not_lt_of_ge (hno k hk_le hge') hmaxk
      obtain ⟨hinc, hmax_succ⟩ := hstep k hlt_α
      refine ⟨?_, hmax_succ⟩
      have hcast : ((k + 1 : ℕ) : ℚ) / (r : ℚ) = (k : ℚ) / (r : ℚ) + 1 / (r : ℚ) := by
        push_cast
        ring
      linarith
  obtain ⟨hμB1, hmaxB1⟩ := hind (B + 1) le_rfl
  have hleB1 := (hle (B + 1)).2
  have hr_pos : (0 : ℚ) < (r : ℚ) := by exact_mod_cast hr
  have hlt_mul : ((B + 1 : ℕ) : ℚ) < (r : ℚ) * (α + 1 - μ 0) := by
    have hdiv : ((B + 1 : ℕ) : ℚ) / (r : ℚ) < α + 1 - μ 0 := by linarith
    have h1 := (div_lt_iff₀ hr_pos).mp hdiv
    linarith
  have hgt_floor : (r : ℚ) * (α + 1 - μ 0) < ((B + 1 : ℕ) : ℚ) := by
    dsimp [B]
    simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ((r : ℚ) * (α + 1 - μ 0))
  linarith

end SurfaceConeMCM
