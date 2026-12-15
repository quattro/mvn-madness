import GaussianEndpoint.EndpointObstruction
import GaussianEndpoint.InverseTower
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Nonlinear inverse-primitive towers for the bivariate Gaussian witness. -/

namespace GaussianEndpoint

open Filter IntermediateField MeromorphicGerm
open scoped Topology IntermediateField Differential Matrix.Norms.Frobenius

/-- The chain rule turns an actual local inverse of a primitive with
derivative exp(-p) into the pair of equations used in the tower. A complex
inverse branch may be followed along the real endpoint parameter. -/
theorem inverse_primitive_derivatives (p : Polynomial ℂ) (φ : ℂ → ℂ)
    (T g : ℝ → ℂ) (x : ℝ) (hT : DifferentiableAt ℝ T x)
    (hg : g =ᶠ[𝓝 x] φ ∘ T)
    (hφ : HasDerivAt φ (Complex.exp (-(p.eval (T x)))) (T x)) :
    deriv T x = deriv g x * Complex.exp (p.eval (T x)) ∧
    deriv (fun y ↦ Complex.exp (p.eval (T y))) x =
      deriv g x * Complex.exp (p.eval (T x))^2 * p.derivative.eval (T x) := by
  have hg' := ((hφ.scomp x hT.hasDerivAt).congr_of_eventuallyEq hg).deriv
  rw [smul_eq_mul, Complex.exp_neg] at hg'
  have ht : deriv T x = deriv g x * Complex.exp (p.eval (T x)) := by
    rw [hg']; field_simp
  refine ⟨ht,?_⟩
  have hp := ((p.hasDerivAt (T x)).scomp x hT.hasDerivAt).cexp.deriv
  change deriv (fun y ↦ Complex.exp (p.eval (T y))) x =
    Complex.exp (p.eval (T x)) * (deriv T x * p.derivative.eval (T x)) at hp
  rw [hp,ht]
  ring

/-- The unique minimizing coordinate of the explicit bivariate witness
remains transcendental over mixed towers starting at the rational endpoint
parameter. The inverse steps satisfy the coupled equations for an inverse
primitive of exp(-p) with constant coefficients and degree at least two.
Rank-one steps also allow the affine and logarithmic cases. -/
theorem inverse_endpoint_obstruction :
    ∃ g : (ℝ × ℝ) → ℝ, AnalyticAt ℝ g (8,0) ∧ g (8,0) = 0 ∧
      ∀ᶠ p : ℝ × ℝ in 𝓝 (8,0), p.2 ≠ 0 →
        (let E := fun w => ‖cfc Real.log (diagonalLift p.1 2 p.2 p.2 w)‖^2 / 2
         (∀ w, E (g p) ≤ E w) ∧ (∀ w, E w = E (g p) ↔ w = g p)) ∧
        ∃ h : AnalyticAt ℝ (fun t => g (t,p.2)) p.1,
          ∀ F : IntermediateField (RationalParameter p.1) (At p.1), RankOneInverseTower F →
            Transcendental F (ofReal (fun t => g (t,p.2)) h) := by
  obtain ⟨g,ha,h0,hs⟩ := minimizing_spectral_data
  refine ⟨g,ha,h0,?_⟩
  filter_upwards [hs] with p hp he
  obtain ⟨hm,h,W,hw,ht,hr⟩ := hp he
  refine ⟨hm,h,fun F tower ↦ ?_⟩
  rw [← hw]
  exact transcendental_of_closedStage (transcendental_over_rank_one_inverse_tower W ht hr tower.closedStage)

end GaussianEndpoint
