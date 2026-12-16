import GaussianEndpoint.NormLog
import GaussianEndpoint.RankOne
import GaussianEndpoint.DifferentialSubfield

/-! The algebraic base case of the differential-tower obstruction. A
one-variable algebraic function field cannot contain two logarithms with a
nonconstant ratio when their logarithmic derivatives are in that field. -/
namespace GaussianEndpoint
open Polynomial
open scoped IntermediateField

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [CharZero k]

/-- A k-derivation vanishes on each algebraic element in characteristic zero. -/
theorem derivation_zero_of_algebraic (δ : Derivation k K K) (x : K) (hx : IsAlgebraic k x) :
    δ x = 0 := by
  have hsep : IsSeparable k x := PerfectField.separable_of_irreducible (minpoly.irreducible hx.isIntegral)
  have hr := minpoly.aeval k x
  have hd := δ.map_aeval (minpoly k x) x
  rw [hr, map_zero] at hd
  exact (smul_eq_zero.mp hd.symm).resolve_left (hsep.aeval_derivative_ne_zero hr)

/-- Even in a larger ambient field, the differential of an algebraic function
of one parameter has only its coordinate component. -/
theorem differential_of_algebraic_function (δ : Derivation k K K) (t : K) (ht : δ t = 1)
    {x : K} (hx : IsAlgebraic k⟮t⟯ x) :
    KaehlerDifferential.D k K x = δ x • KaehlerDifferential.D k K t := by
  let f := (LinearMap.id (R := K) (M := K)).smulRight (KaehlerDifferential.D k K t)
  let η := KaehlerDifferential.D k K - f.compDer δ
  have hz : η t = 0 := by simp [η, f, ht]
  have hs : IsSeparable k⟮t⟯ x := PerfectField.separable_of_irreducible (minpoly.irreducible hx.isIntegral)
  exact sub_eq_zero.mp (derivation_zero_of_separable_simple η t hz x hs)

/-- Two logarithms of algebraic functions over k(t) cannot themselves be
algebraic over k(t) when the total derivative of their quotient is nonzero. -/
theorem no_algebraic_germs_of_varying_log_ratio (δ : Derivation k K K) (t : K) (ht : δ t = 1)
    (X Y L M : K) (ax : IsAlgebraic k⟮t⟯ X) (ay : IsAlgebraic k⟮t⟯ Y)
    (al : IsAlgebraic k⟮t⟯ L) (am : IsAlgebraic k⟮t⟯ M)
    (hx : δ L = δ X / X) (hy : δ M = δ Y / Y) : δ (L/M) = 0 := by
  have hlog (U V : K) (au : IsAlgebraic k⟮t⟯ U) (av : IsAlgebraic k⟮t⟯ V)
      (h : δ V = δ U/U) : δ V = 0 := by
    apply derivation_zero_of_algebraic
    apply (RationalLog.exact_dlog_algebraic V U ?_).1
    rw [differential_of_algebraic_function δ t ht av,
      differential_of_algebraic_function δ t ht au, smul_smul, h, div_eq_mul_inv, mul_comm]
  simp [Derivation.leibniz_div, hlog X L ax al hx, hlog Y M ay am hy]

end GaussianEndpoint
