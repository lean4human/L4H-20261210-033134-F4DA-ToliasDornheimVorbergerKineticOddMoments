import Mathlib

open scoped BigOperators RealInnerProductSpace
open MeasureTheory

noncomputable def ToliasOddMoment.shift {N : ℕ} (j : Fin N)
    (v : EuclideanSpace ℝ (Fin 3)) :
    Module.End ℂ ((Fin N → EuclideanSpace ℝ (Fin 3)) → ℂ) :=
  LinearMap.funLeft ℂ ℂ (fun P => Function.update P j (P j + v))

noncomputable def ToliasOddMoment.rho {N : ℕ} (hbar : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    Module.End ℂ ((Fin N → EuclideanSpace ℝ (Fin 3)) → ℂ) :=
  ∑ j : Fin N, ToliasOddMoment.shift j (hbar • q)

noncomputable def ToliasOddMoment.rhoDag {N : ℕ} (hbar : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    Module.End ℂ ((Fin N → EuclideanSpace ℝ (Fin 3)) → ℂ) :=
  ∑ j : Fin N, ToliasOddMoment.shift j (-(hbar • q))

noncomputable def ToliasOddMoment.energy {N : ℕ} (m : ℝ)
    (P : Fin N → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ j : Fin N, ‖P j‖ ^ 2 / (2 * m)

noncomputable def ToliasOddMoment.kinetic {N : ℕ} (m : ℝ) :
    Module.End ℂ ((Fin N → EuclideanSpace ℝ (Fin 3)) → ℂ) :=
  LinearMap.mulLeft ℂ (fun P => (ToliasOddMoment.energy m P : ℂ))

noncomputable def ToliasOddMoment.delta {N : ℕ} (m : ℝ)
    (X : Module.End ℂ ((Fin N → EuclideanSpace ℝ (Fin 3)) → ℂ)) :
    Module.End ℂ ((Fin N → EuclideanSpace ℝ (Fin 3)) → ℂ) :=
  X * ToliasOddMoment.kinetic m - ToliasOddMoment.kinetic m * X

noncomputable def ToliasOddMoment.C {N : ℕ} (hbar m : ℝ) (q : EuclideanSpace ℝ (Fin 3))
    (k ell : ℕ) : Module.End ℂ ((Fin N → EuclideanSpace ℝ (Fin 3)) → ℂ) :=
  Bracket.bracket ((ToliasOddMoment.delta m)^[2 * k + 1 - ell] (ToliasOddMoment.rho (N := N) hbar q))
    ((ToliasOddMoment.delta m)^[ell] (ToliasOddMoment.rhoDag (N := N) hbar q))

noncomputable def ToliasOddMoment.a (hbar m : ℝ) (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  hbar ^ 2 * ‖q‖ ^ 2 / (2 * m)

noncomputable def ToliasOddMoment.b {N : ℕ} (hbar m : ℝ) (q : EuclideanSpace ℝ (Fin 3))
    (j : Fin N) (P : Fin N → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (hbar / m) * ⟪q, P j⟫

noncomputable def ToliasOddMoment.F {N : ℕ} (hbar m : ℝ) (q : EuclideanSpace ℝ (Fin 3))
    (k ell : ℕ) (P : Fin N → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (-1 : ℝ) ^ ell * ∑ j : Fin N,
    ((ToliasOddMoment.b hbar m q j P + ToliasOddMoment.a hbar m q) ^ (2 * k + 1) -
     (ToliasOddMoment.b hbar m q j P - ToliasOddMoment.a hbar m q) ^ (2 * k + 1))

noncomputable def ToliasOddMoment.simultaneousRotation {N : ℕ}
    (R : (EuclideanSpace ℝ (Fin 3)) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin 3)))
    (P : Fin N → EuclideanSpace ℝ (Fin 3)) : Fin N → EuclideanSpace ℝ (Fin 3) :=
  fun j => R (P j)

def ToliasOddMoment.IsIsotropic {N : ℕ} (ν : Measure (Fin N → EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∀ R : (EuclideanSpace ℝ (Fin 3)) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin 3)),
    LinearMap.det R.toLinearEquiv.toLinearMap = 1 →
    MeasurePreserving (ToliasOddMoment.simultaneousRotation R) ν ν

def ToliasOddMoment.FiniteTopMoment {N : ℕ} (ν : Measure (Fin N → EuclideanSpace ℝ (Fin 3)))
    (k : ℕ) : Prop :=
  ∀ j : Fin N, Integrable (fun P => ‖P j‖ ^ (2 * k)) ν

noncomputable def ToliasOddMoment.momentumMoment {N : ℕ}
    (ν : Measure (Fin N → EuclideanSpace ℝ (Fin 3))) (i : ℕ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ j : Fin N, ∫ P, ‖P j‖ ^ (2 * i) ∂ν

noncomputable def ToliasOddMoment.prefactor (N k ell : ℕ) (hbar : ℝ) : ℂ :=
  (-1 : ℂ) ^ (k + ell + 1) * (hbar / (2 * N) : ℂ) * (Complex.I / hbar) ^ (2 * k + 2)

noncomputable def ToliasOddMoment.formula {N : ℕ} (hbar m : ℝ) (q : EuclideanSpace ℝ (Fin 3))
    (ν : Measure (Fin N → EuclideanSpace ℝ (Fin 3))) (k : ℕ) : ℝ :=
  (hbar * ‖q‖ ^ 2 / (2 * m)) ^ (2 * k + 1) / (2 * k + 2) *
    ∑ i ∈ Finset.range (k + 1),
      ((2 * k + 2).choose (2 * i + 1) : ℝ) * (2 / (hbar * ‖q‖)) ^ (2 * i) *
        ToliasOddMoment.momentumMoment ν i

def wishpool_target_prop : Prop :=
  ∀ (N : ℕ), 1 ≤ N → ∀ (hbar m : ℝ), 0 < hbar → 0 < m →
  ∀ (q : EuclideanSpace ℝ (Fin 3)), q ≠ 0 → ∀ (k ell : ℕ), ell ≤ 2 * k + 1 →
    ToliasOddMoment.C (N := N) hbar m q k ell =
      LinearMap.mulLeft ℂ (fun P => (ToliasOddMoment.F hbar m q k ell P : ℂ)) ∧
    ∀ (ν : Measure (Fin N → EuclideanSpace ℝ (Fin 3))), IsProbabilityMeasure ν →
      ToliasOddMoment.IsIsotropic ν → ToliasOddMoment.FiniteTopMoment ν k →
      ToliasOddMoment.prefactor N k ell hbar *
          (∫ P, ToliasOddMoment.F hbar m q k ell P ∂ν : ℝ) =
        (ToliasOddMoment.formula hbar m q ν k : ℂ)
