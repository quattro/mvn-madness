import GaussianEndpoint.AdmissibleTower
import GaussianEndpoint.InverseEndpoint
import GaussianEndpoint.ElementarySteps

/-! Realizing a complex inverse-primitive branch in the differential field
of meromorphic germs of the real endpoint parameter. -/

namespace GaussianEndpoint

open Filter IntermediateField MeromorphicGerm Polynomial
open scoped Topology Differential IntermediateField

noncomputable section

private theorem coe_aeval_germ {a : ℝ} (T : ℝ → ℂ) (hT : MeromorphicAt T a) (q : ℂ[X]) :
    ((aeval (of a T hT) q : At a) : Ambient a) = Germ.ofFun (fun t ↦ q.eval (T t)) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add,Subring.coe_add,hp,hq]
    exact Germ.coe_eq.mpr (Eventually.of_forall fun _ ↦ (Polynomial.eval_add ..).symm)
  | monomial n c =>
    rw [aeval_monomial,Subring.coe_mul,Subring.coe_pow]
    exact Germ.coe_eq.mpr (Eventually.of_forall fun _ ↦ (Polynomial.eval_monomial ..).symm)

/-- Local inverse branches which give meromorphic output satisfy the
inverse-stage equations as identities of germs. The input can have a pole
at the center. The local inverse identity is used only away from it. -/
theorem inverse_germ_system {a : ℝ} (p : ℂ[X]) (φ : ℂ → ℂ) (T g : ℝ → ℂ)
    (ht : MeromorphicAt T a) (hg : MeromorphicAt g a)
    (hH : MeromorphicAt (fun t ↦ Complex.exp (p.eval (T t))) a)
    (localEq : ∀ᶠ x in 𝓝[≠] a, g =ᶠ[𝓝 x] φ ∘ T)
    (primitive : ∀ᶠ x in 𝓝[≠] a, HasDerivAt φ (Complex.exp (-(p.eval (T x)))) (T x)) :
    let t := of a T ht
    let b := (of a g hg)′
    let u := of a (fun x ↦ Complex.exp (p.eval (T x))) hH
    u ≠ 0 ∧ t′ = b*u ∧ u′ = b*u^2*aeval t p.derivative := by
  let u := fun x ↦ Complex.exp (p.eval (T x))
  have diff : ∀ᶠ x in 𝓝[≠] a, deriv T x = deriv g x*u x ∧
      deriv u x = deriv g x*(u x)^2*p.derivative.eval (T x) := by
    filter_upwards [ht.eventually_analyticAt,localEq,primitive] with x hx he hφ
    exact inverse_primitive_derivatives p φ T g x hx.differentiableAt he hφ
  refine ⟨fun hz ↦ ?_, Subtype.ext (Germ.coe_eq.mpr (diff.mono fun _ h ↦ h.1)),?_⟩
  · have e : (Germ.ofFun u : Ambient a) = Germ.ofFun (fun _ ↦ (0:ℂ)) := congrArg Subtype.val hz
    obtain ⟨x,hx⟩ := (Germ.coe_eq.mp e).exists
    exact Complex.exp_ne_zero _ hx
  · apply Subtype.ext
    rw [Subring.coe_mul,coe_aeval_germ]
    exact Germ.coe_eq.mpr (diff.mono fun _ h ↦ h.2)

/-- A meromorphic inverse-primitive germ applied to a represented input
belongs to a mixed tower extending the original one. This includes constant
inputs and all degrees of the defining polynomial. -/
theorem inverse_primitive_in_tower {a : ℝ} (F : IntermediateField (RationalParameter a) (At a))
    (tower : FieldCopies.Admissible F) (p : ℂ[X]) (φ : ℂ → ℂ) (T g : ℝ → ℂ)
    (ht : MeromorphicAt T a) (hg : MeromorphicAt g a)
    (hH : MeromorphicAt (fun t ↦ Complex.exp (p.eval (T t))) a)
    (gm : of a g hg ∈ F)
    (localEq : ∀ᶠ x in 𝓝[≠] a, g =ᶠ[𝓝 x] φ ∘ T)
    (primitive : ∀ᶠ x in 𝓝[≠] a, HasDerivAt φ (Complex.exp (-(p.eval (T x)))) (T x)) :
    ∃ G : IntermediateField (RationalParameter a) (At a), FieldCopies.Admissible G ∧ F ≤ G ∧ of a T ht ∈ G := by
  let B := RationalParameter a
  let := restrictedDifferential B (rationalParameter_closed a)
  let : DifferentialAlgebra B (At a) := restrictedDifferential_algebra _ _
  let t := of a T ht
  let h := of a (fun y ↦ Complex.exp (p.eval (T y))) hH
  let z := of a g hg
  have hF := FieldCopies.Admissible.closed tower
  let emb : ℂ →+* F := (algebraMap B F).comp (algebraMap ℂ B)
  have cm (x : ℂ) : algebraMap ℂ (At a) x ∈ F := (emb x).property
  have cd (x : ℂ) : (algebraMap ℂ (At a) x)′=0 := (derivation a).map_algebraMap x
  have const_mem (v : At a) (hv : v′=0) : v ∈ F := by
    obtain ⟨x,eq⟩ := constants v hv
    exact eq ▸ cm x
  let b : F := ⟨z′,hF z gm⟩
  obtain ⟨hn,dt,dh⟩ := inverse_germ_system p φ T g ht hg hH localEq primitive
  change h ≠ 0 at hn
  change t′ = z′*h at dt
  change h′ = z′*h^2*aeval t p.derivative at dh
  by_cases bn : b=0
  · have hz : z′ = 0 := congrArg Subtype.val bn
    exact ⟨F,tower,le_rfl,const_mem t (by rw [dt,hz,zero_mul])⟩
  by_cases hd : 2 ≤ p.natDegree
  · let := restrictedDifferential F hF
    let := emb.toAlgebra
    let : IsScalarTower ℂ F (At a) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let q := p.map emb
    have qc : Differential.mapCoeffs q = 0 := by
      apply AddMonoidAlgebra.ext
      ext n : 1
      rw [Differential.coeff_mapCoeffs,Polynomial.coeff_zero,show q.coeff n = emb (p.coeff n) from coeff_map ..]
      apply Subtype.ext
      exact cd _
    have qd : aeval t q.derivative = aeval t p.derivative := by
      rw [show q.derivative = p.derivative.map emb from derivative_map ..]
      exact aeval_map_algebraMap F t _
    refine ⟨F⟮t,h⟯.restrictScalars B, FieldCopies.Reach.inverse tower hF t h q b
      (by simpa [q] using hd) qc hn bn dt (qd ▸ dh), ?_, subset_adjoin _ _ (by simp [t])⟩
    exact fun x hx ↦ F⟮t,h⟯.algebraMap_mem (⟨x,hx⟩ : F)
  · let c := p.derivative.coeff 0
    have cp := Polynomial.eq_C_of_natDegree_le_zero (p := p.derivative)
      (by have := natDegree_derivative_le p; omega)
    have hh : h⁻¹ + algebraMap ℂ (At a) c*z ∈ F := by
      apply const_mem
      rw [map_add, Derivation.leibniz_inv, Derivation.leibniz, cd, smul_zero, add_zero,
        smul_eq_mul,smul_eq_mul,dh,cp,aeval_C]
      dsimp [c]
      field_simp [hn]
      ring
    have hm : h ∈ F := by
      have hi := F.sub_mem hh (F.mul_mem (cm c) (show z ∈ F from gm))
      rw [add_sub_cancel_right] at hi
      exact inv_inv h ▸ F.inv_mem hi
    let G := F⟮t⟯.restrictScalars B
    have inc : F ≤ G := fun x hx ↦ F⟮t⟯.algebraMap_mem (⟨x,hx⟩ : F)
    have tg : t′ ∈ G := inc (dt ▸ F.mul_mem b.property hm)
    have closed : DifferentiallyClosed G := by
      intro x hx
      apply IntermediateField.adjoin_induction (motive := fun y _ ↦ y′ ∈ G) (s := {t}) (x := x) (h := hx)
      · intro y hy; exact (Set.mem_singleton_iff.mp hy) ▸ tg
      · intro y; exact inc (hF _ y.property)
      · intro x y _ _ dx dy; rw [map_add]; exact add_mem dx dy
      · intro x hx dx; rw [Derivation.leibniz_inv,smul_eq_mul]; exact mul_mem (neg_mem (pow_mem (inv_mem hx) 2)) dx
      · intro x y hx hy dx dy; rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]; exact add_mem (mul_mem hx dy) (mul_mem hy dx)
    exact ⟨G,.rankOne tower inc closed (trdeg_simple_le_one t (B := F)),inc,mem_adjoin_simple_self _ _⟩

/-- For an analytic branch the exponential is automatically a valid germ.
A primitive identity and a local inverse identity therefore suffice for
adjoining its output, for every complex polynomial p. -/
theorem analytic_inverse_in_tower {a : ℝ} (F : IntermediateField (RationalParameter a) (At a))
    (tower : FieldCopies.Admissible F) (p : ℂ[X]) (φ : ℂ → ℂ) (T g : ℝ → ℂ)
    (ht : AnalyticAt ℝ T a) (hg : MeromorphicAt g a) (gm : of a g hg ∈ F)
    (inverse : g =ᶠ[𝓝 a] φ ∘ T)
    (primitive : ∀ᶠ y in 𝓝 (T a), HasDerivAt φ (Complex.exp (-(p.eval y))) y) :
    ∃ G : IntermediateField (RationalParameter a) (At a), FieldCopies.Admissible G ∧ F ≤ G ∧
      of a T ht.meromorphicAt ∈ G := by
  have poly (q : ℂ[X]) : AnalyticAt ℝ (fun x ↦ q.eval (T x)) a := by
    induction q using Polynomial.induction_on' with
    | add r s hr hs => simpa only [eval_add,Pi.add_def] using hr.add hs
    | monomial n c => simpa only [eval_monomial,Pi.mul_def,Pi.pow_def] using
        (show AnalyticAt ℝ (fun _ : ℝ ↦ c) a from analyticAt_const).mul (ht.pow n)
  apply inverse_primitive_in_tower F tower p φ T g ht.meromorphicAt hg _ gm
    (inverse.eventually_nhds.filter_mono nhdsWithin_le_nhds)
    ((ht.continuousAt.tendsto.eventually primitive).filter_mono nhdsWithin_le_nhds)
  exact (analyticAt_cexp.restrictScalars.comp (poly p)).meromorphicAt

end
end GaussianEndpoint
