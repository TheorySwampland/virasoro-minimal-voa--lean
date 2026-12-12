/-
Copyright (c) 2026 Leonardo Rastelli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo Rastelli
-/
/-
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov
-/
-- Atlas 28 extracts Popov's abstract core from LatticeBackgroundChargeA.
-- The charged oscillator and Virasoro proofs are Rastelli's. LeeYangFock
-- expands the abbreviation LatExp.B to the same rank-one polynomial space.
-- The special choice of momentum is omitted.
import VOA.Examples.HeisenbergNVOA

namespace VOA.LatGen.BgA
open Module (End)
section Core

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- **The background-charge deformation of an abstract Virasoro family.**

Given `P : ℤ → End ℂ W` satisfying the Virasoro relation with central charge `c₀`, and a
*weight-one current* `β : ℤ → End ℂ W` — i.e. `[Pₛ, βₜ] = −t·β_{s+t}` on the nose, with the level
`[βₛ, βₜ] = δ_{s+t,0}·κ·s` — the deformed family `Pₙ − (n+1)·βₙ` is again Virasoro, with central
charge `c₀ − 12κ`.

This is `VOA.Lld_virasoro` with the free-boson data (`c₀ = 1`, `κ = 1`) abstracted away;
on a lattice VOA `β` must be the current *including its momentum zero mode*, which is the only
way `hPb` can hold with no `δ_{s+t,0}` residue. -/
theorem bg_virasoro_core (P β : ℤ → End ℂ W) (c₀ κ : ℂ)
    (hPP : ∀ s t : ℤ, P s * P t - P t * P s
      = ((s : ℂ) - t) • P (s + t)
        + (if s + t = 0 then ((s : ℂ) ^ 3 - s) / 12 * c₀ else 0) • (1 : End ℂ W))
    (hPb : ∀ s t : ℤ, P s * β t - β t * P s = (-(t : ℂ)) • β (s + t))
    (hbb : ∀ s t : ℤ, β s * β t - β t * β s
      = (if s + t = 0 then κ * (s : ℂ) else 0) • (1 : End ℂ W))
    (m n : ℤ) :
    (P m - ((m : ℂ) + 1) • β m) * (P n - ((n : ℂ) + 1) • β n)
      - (P n - ((n : ℂ) + 1) • β n) * (P m - ((m : ℂ) + 1) • β m)
      = ((m : ℂ) - n) • (P (m + n) - (((m + n : ℤ) : ℂ) + 1) • β (m + n))
        + (if m + n = 0 then ((m : ℂ) ^ 3 - m) / 12 * (c₀ - 12 * κ) else 0) • (1 : End ℂ W) := by
  classical
  have hbP : β m * P n - P n * β m = ((m : ℂ)) • β (m + n) := by
    have h := hPb n m
    rw [add_comm n m] at h
    rw [← neg_sub, h]
    module
  have hexpand : (P m - ((m : ℂ) + 1) • β m) * (P n - ((n : ℂ) + 1) • β n)
      - (P n - ((n : ℂ) + 1) • β n) * (P m - ((m : ℂ) + 1) • β m)
      = (P m * P n - P n * P m)
        - ((n : ℂ) + 1) • (P m * β n - β n * P m)
        - ((m : ℂ) + 1) • (β m * P n - P n * β m)
        + (((m : ℂ) + 1) * ((n : ℂ) + 1)) • (β m * β n - β n * β m) := by
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]
    module
  rw [hexpand, hPP m n, hPb m n, hbP, hbb m n]
  by_cases hmn : m + n = 0
  · have hn : (n : ℂ) = -(m : ℂ) := by
      have h : n = -m := by omega
      rw [h]; push_cast; ring
    have hz : ((m + n : ℤ) : ℂ) = 0 := by rw [hmn]; norm_num
    simp only [if_pos hmn]
    rw [hz, hn]
    module
  · simp only [if_neg hmn]
    push_cast
    module

end Core

end VOA.LatGen.BgA

namespace VOA.InverseDS.LeeYangFockExponential
noncomputable abbrev LeeYangFock := HeisenbergN.FockN 1
end VOA.InverseDS.LeeYangFockExponential

set_option linter.style.longLine false

namespace VOA
namespace InverseDS
namespace LeeYangFockVirasoro

open Module (End)
open LeeYangFockExponential

noncomputable section

/-- The A1 oscillator on the rank-one polynomial Fock carrier. -/
def alphaMode (n : ℤ) : End ℂ LeeYangFock := HeisenbergN.oscN 1 2 0 n

/-- Current modes in the arbitrary momentum-`p alpha` Fock sector. -/
def sectorCurrent (p : ℂ) (n : ℤ) : End ℂ LeeYangFock :=
  alphaMode n + (if n = 0 then 2 * p else 0) • (1 : End ℂ LeeYangFock)

/-- Sugawara modes in the arbitrary momentum-`p alpha` Fock sector. -/
def sectorSugawara (p : ℂ) (n : ℤ) : End ℂ LeeYangFock :=
  HeisenbergN.LvirN 1 2 n + p • alphaMode n
    + (if n = 0 then p ^ 2 else 0) • (1 : End ℂ LeeYangFock)

/-- A scalar shift of each member of an operator family does not change pairwise commutators. -/
theorem centralShift_comm (A B : End ℂ LeeYangFock) (a b : ℂ) :
    (A + a • (1 : End ℂ LeeYangFock)) * (B + b • (1 : End ℂ LeeYangFock))
      - (B + b • (1 : End ℂ LeeYangFock)) * (A + a • (1 : End ℂ LeeYangFock))
    = A * B - B * A := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  module

/-- Commutator of two members of a linearly perturbed operator family. -/
theorem linearPerturbation_comm (A B C D : End ℂ LeeYangFock) (p : ℂ) :
    (A + p • B) * (C + p • D) - (C + p • D) * (A + p • B) =
      (A * C - C * A) + p • (A * D - D * A) +
        p • (B * C - C * B) + p ^ 2 • (B * D - D * B) := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub,
    smul_smul]
  module

/-- The unshifted A1 current has level two. -/
theorem alphaMode_comm (m n : ℤ) :
    alphaMode m * alphaMode n - alphaMode n * alphaMode m =
      (if m + n = 0 then 2 * (m : ℂ) else 0) • (1 : End ℂ LeeYangFock) := by
  change HeisenbergN.oscN 1 2 0 m * HeisenbergN.oscN 1 2 0 n -
      HeisenbergN.oscN 1 2 0 n * HeisenbergN.oscN 1 2 0 m = _
  rw [HeisenbergN.oscN_comm]
  by_cases hmn : m + n = 0
  · rw [if_pos hmn, if_pos ⟨rfl, hmn⟩]
    congr 1
    ring
  · rw [if_neg hmn, if_neg (by rintro ⟨_, h⟩; exact hmn h)]
    simp

/-- The shifted current still has level two. -/
theorem sectorCurrent_comm (p : ℂ) (m n : ℤ) :
    sectorCurrent p m * sectorCurrent p n - sectorCurrent p n * sectorCurrent p m =
      (if m + n = 0 then 2 * (m : ℂ) else 0) • (1 : End ℂ LeeYangFock) := by
  rw [sectorCurrent, sectorCurrent, centralShift_comm]
  exact alphaMode_comm m n

/-- The undeformed arbitrary-momentum sector has the usual free-boson central charge one. -/
theorem sectorSugawara_virasoro (p : ℂ) (m n : ℤ) :
    sectorSugawara p m * sectorSugawara p n
        - sectorSugawara p n * sectorSugawara p m =
      ((m : ℂ) - n) • sectorSugawara p (m + n)
        + (if m + n = 0 then ((m : ℂ) ^ 3 - m) / 12 else 0) •
          (1 : End ℂ LeeYangFock) := by
  let L : ℤ → End ℂ LeeYangFock := HeisenbergN.LvirN 1 2
  let A : ℤ → End ℂ LeeYangFock := alphaMode
  have hLL := HeisenbergN.L_virasoroN 1 2 (by norm_num : (2 : ℂ) ≠ 0) m n
  have hLAm := HeisenbergN.LvirN_comm_oscN 1 2 (by norm_num : (2 : ℂ) ≠ 0) 0 m n
  have hLAn := HeisenbergN.LvirN_comm_oscN 1 2 (by norm_num : (2 : ℂ) ≠ 0) 0 n m
  have hAA := HeisenbergN.oscN_comm 1 2 (0 : Fin 1) 0 m n
  change
    (L m + p • A m + (if m = 0 then p ^ 2 else 0) • 1) *
        (L n + p • A n + (if n = 0 then p ^ 2 else 0) • 1)
      - (L n + p • A n + (if n = 0 then p ^ 2 else 0) • 1) *
        (L m + p • A m + (if m = 0 then p ^ 2 else 0) • 1)
      = ((m : ℂ) - n) •
          (L (m + n) + p • A (m + n) +
            (if m + n = 0 then p ^ 2 else 0) • 1)
        + (if m + n = 0 then ((m : ℂ) ^ 3 - m) / 12 else 0) • 1
  rw [centralShift_comm]
  change
    (L m + p • A m) * (L n + p • A n) -
        (L n + p • A n) * (L m + p • A m) = _
  have hAL : A m * L n - L n * A m = ((m : ℂ)) • A (m + n) := by
    change L n * A m - A m * L n = (-(m : ℂ)) • A (n + m) at hLAn
    calc
      A m * L n - L n * A m = -(L n * A m - A m * L n) := by abel
      _ = -((-(m : ℂ)) • A (n + m)) := by rw [hLAn]
      _ = (m : ℂ) • A (m + n) := by rw [add_comm n m]; module
  have hAA' := alphaMode_comm m n
  change A m * A n - A n * A m = _ at hAA'
  change L m * A n - A n * L m = (-(n : ℂ)) • A (m + n) at hLAm
  change L m * L n - L n * L m = _ at hLL
  by_cases hmn : m + n = 0
  · have hn : (n : ℂ) = -(m : ℂ) := by
      have : n = -m := by omega
      rw [this]
      push_cast
      ring
    simp only [if_pos hmn]
    rw [linearPerturbation_comm, hLL, hLAm, hAL, hAA']
    simp only [if_pos hmn, hn]
    push_cast
    module
  · simp only [if_neg hmn]
    rw [linearPerturbation_comm, hLL, hLAm, hAL, hAA']
    simp only [if_neg hmn]
    push_cast
    module

/-- The sector Sugawara modes make the shifted current primary of weight one. -/
theorem sectorSugawara_comm_current (p : ℂ) (m n : ℤ) :
    sectorSugawara p m * sectorCurrent p n -
        sectorCurrent p n * sectorSugawara p m =
      (-(n : ℂ)) • sectorCurrent p (m + n) := by
  have hLA := HeisenbergN.LvirN_comm_oscN 1 2
    (by norm_num : (2 : ℂ) ≠ 0) 0 m n
  have hAA := HeisenbergN.oscN_comm 1 2 (0 : Fin 1) 0 m n
  rw [sectorSugawara, sectorCurrent, centralShift_comm]
  have hAA' := alphaMode_comm m n
  change HeisenbergN.LvirN 1 2 m * alphaMode n -
      alphaMode n * HeisenbergN.LvirN 1 2 m =
        (-(n : ℂ)) • alphaMode (m + n) at hLA
  rw [show
      (HeisenbergN.LvirN 1 2 m + p • alphaMode m) * alphaMode n -
          alphaMode n * (HeisenbergN.LvirN 1 2 m + p • alphaMode m) =
        (HeisenbergN.LvirN 1 2 m * alphaMode n -
          alphaMode n * HeisenbergN.LvirN 1 2 m) +
          p • (alphaMode m * alphaMode n - alphaMode n * alphaMode m) by
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
        module,
    hLA, hAA']
  by_cases hmn : m + n = 0
  · have hn : (n : ℂ) = -(m : ℂ) := by
      have : n = -m := by omega
      rw [this]
      push_cast
      ring
    rw [if_pos hmn]
    simp only [sectorCurrent, if_pos hmn, hmn, alphaMode,
      HeisenbergN.oscN_zero, zero_add]
    rw [hn]
    simp only [if_true]
    module
  · rw [if_neg hmn, sectorCurrent, if_neg hmn]
    module

/-- Background-current modes in a momentum sector. -/
def sectorBackgroundCurrent (ell p : ℂ) (n : ℤ) : End ℂ LeeYangFock :=
  ell • sectorCurrent p n

/-- Feigin--Fuchs Virasoro modes in the momentum-`p alpha` sector. -/
def sectorVirasoro (ell p : ℂ) (n : ℤ) : End ℂ LeeYangFock :=
  sectorSugawara p n - ((n : ℂ) + 1) • sectorBackgroundCurrent ell p n

/-- Scaling the current by the background parameter scales its central commutator by the square of that parameter. The momentum shift has no effect on this commutator. -/
theorem sectorBackgroundCurrent_comm (ell p : ℂ) (m n : ℤ) :
    sectorBackgroundCurrent ell p m * sectorBackgroundCurrent ell p n
        - sectorBackgroundCurrent ell p n * sectorBackgroundCurrent ell p m =
      (if m + n = 0 then (2 * ell ^ 2) * (m : ℂ) else 0) •
        (1 : End ℂ LeeYangFock) := by
  rw [sectorBackgroundCurrent, sectorBackgroundCurrent]
  rw [show
      (ell • sectorCurrent p m) * (ell • sectorCurrent p n) -
          (ell • sectorCurrent p n) * (ell • sectorCurrent p m) =
        ell ^ 2 • (sectorCurrent p m * sectorCurrent p n -
          sectorCurrent p n * sectorCurrent p m) by
        simp only [smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul]
        ring]
  rw [sectorCurrent_comm, smul_smul]
  by_cases hmn : m + n = 0
  · rw [if_pos hmn, if_pos hmn]
    congr 1
    ring
  · rw [if_neg hmn, if_neg hmn, mul_zero, zero_smul]

/-- The background current transforms as a weight-one current under the sector Sugawara action. This mixed commutator controls the cross terms when the stress tensor is shifted. -/
theorem sectorSugawara_comm_backgroundCurrent (ell p : ℂ) (m n : ℤ) :
    sectorSugawara p m * sectorBackgroundCurrent ell p n
        - sectorBackgroundCurrent ell p n * sectorSugawara p m =
      (-(n : ℂ)) • sectorBackgroundCurrent ell p (m + n) := by
  rw [sectorBackgroundCurrent, sectorBackgroundCurrent]
  rw [show
      sectorSugawara p m * (ell • sectorCurrent p n) -
          (ell • sectorCurrent p n) * sectorSugawara p m =
        ell • (sectorSugawara p m * sectorCurrent p n -
          sectorCurrent p n * sectorSugawara p m) by
        simp only [mul_smul_comm, smul_mul_assoc, smul_sub]]
  rw [sectorSugawara_comm_current, smul_smul, smul_smul]
  congr 1
  ring

/-- The background-deformed arbitrary-momentum sector is Virasoro of central charge
`1 - 24 ell^2`. -/
theorem sectorVirasoro_virasoro (ell p : ℂ) (m n : ℤ) :
    sectorVirasoro ell p m * sectorVirasoro ell p n
        - sectorVirasoro ell p n * sectorVirasoro ell p m =
      ((m : ℂ) - n) • sectorVirasoro ell p (m + n)
        + (if m + n = 0 then
            ((m : ℂ) ^ 3 - m) / 12 * (1 - 24 * ell ^ 2) else 0) •
          (1 : End ℂ LeeYangFock) := by
  have hcore := LatGen.BgA.bg_virasoro_core
    (sectorSugawara p) (sectorBackgroundCurrent ell p) 1 (2 * ell ^ 2)
    (fun s t => by
      rw [sectorSugawara_virasoro]
      by_cases hst : s + t = 0 <;> simp [hst])
    (sectorSugawara_comm_backgroundCurrent ell p)
    (sectorBackgroundCurrent_comm ell p) m n
  simpa only [sectorVirasoro, mul_one,
    show (1 - 12 * (2 * ell ^ 2) : ℂ) = 1 - 24 * ell ^ 2 by ring] using hcore

end
end LeeYangFockVirasoro
end InverseDS
end VOA
