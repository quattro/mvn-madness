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

/-- Evaluation at a derivation with δt = 1 detects every relative one-form on
a separable algebraic extension of the coordinate field k(t). -/
theorem injective_coordinate_derivative (δ : Derivation k K K) (t : K) (ht : δ t = 1)
    (hs : ∀ x : K, IsSeparable k⟮t⟯ x) : Function.Injective δ.liftKaehlerDifferential := by
  apply (injective_iff_map_eq_zero _).2
  intro α hα
  have hmem : α ∈ Submodule.span K {KaehlerDifferential.D k K t} := by
    rw [span_parameter_differential t hs]
    exact Submodule.mem_top
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hmem
  simp only [map_smul, Derivation.liftKaehlerDifferential_comp_D, ht, smul_eq_mul, mul_one] at hα
  simp [hα]

/-- The varying ratio of two recovered logarithms rules out an algebraic
function-field model of the minimizing branch over the rational endpoint
parameter. Both logarithms and their arguments are elements of the model. -/
theorem no_algebraic_model_of_varying_log_ratio
    (δ : Derivation k K K) (t : K) (ht : δ t = 1)
    (hs : ∀ x : K, IsSeparable k⟮t⟯ x) (X Y L M : K)
    (hX : δ L = δ X / X) (hY : δ M = δ Y / Y) (hR : δ (L/M) ≠ 0) : False := by
  have inj := injective_coordinate_derivative δ t ht hs
  have hlog (U V : K) (h : δ V = δ U / U) : δ V = 0 := by
    apply derivation_zero_of_algebraic
    apply RationalLog.algebraic_of_exact_eq_log_sum V (Finset.univ : Finset Unit)
      (fun _ => (1:k)) (fun _ => U)
    apply inj
    simpa [h, div_eq_mul_inv, mul_comm] using
      (show δ.liftKaehlerDifferential (U⁻¹ • KaehlerDifferential.D k K U) =
        δ.liftKaehlerDifferential (KaehlerDifferential.D k K V) by
        simp [h, div_eq_mul_inv, mul_comm])
  exact hR (by simp [Derivation.leibniz_div, hlog X L hX, hlog Y M hY])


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
