import GaussianEndpoint.NormalizedEnergy
import Mathlib.RingTheory.Algebraic.Basic

/-! The distance envelope of the regular two-root branch and its rational
dependence on the bivariate skew. -/

namespace GaussianEndpoint.Distance

open Polynomial Filter
open scoped Topology

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

/-- Two distinct sample ratios certify that the envelope polynomial is
nonzero for *every* value of the output in the coordinate field. -/
theorem recover_of_rational_envelope (N D : K[X]) (w : E) (v : K)
    (htest : N.eval 0 * D.eval 1 ≠ N.eval 1 * D.eval 0)
    (hw : aeval w N = algebraMap K E v * aeval w D) : IsAlgebraic K w := by
  refine ⟨N - C v * D, ?_, ?_⟩
  · intro hp
    have h := sub_eq_zero.mp hp
    apply htest
    simp [h]
    ring
  · simp [hw]

/-- The squared derivative of distance from the stationary log-vector.
`Xₜ,Yₜ` and `Xw,Yw` are partial derivatives of the two spectral logs.
The total derivatives include the unknown derivative of the minimizing gauge. -/
theorem envelope_squared {X Y d : ℝ → ℝ} {t Xₜ Yₜ Xw Yw dw dd : ℝ}
    (hX : HasDerivAt X (Xₜ+Xw*dw) t) (hY : HasDerivAt Y (Yₜ+Yw*dw) t)
    (hd : HasDerivAt d dd t)
    (hdist : (fun s ↦ d s^2) =ᶠ[𝓝 t] (fun s ↦ X s^2 + Y s^2))
    (hstat : X t * Xw + Y t * Yw = 0) (hpos : d t ≠ 0)
    (hreg : Xw^2+Yw^2 ≠ 0) :
    8*dd^2 = 8*(Xw*Yₜ - Yw*Xₜ)^2/(Xw^2+Yw^2) := by
  have hs := hdist.eq_of_nhds
  have hd' := HasDerivAt.unique (hd.pow 2)
    (HasDerivAt.congr_of_eventuallyEq (HasDerivAt.add (hX.pow 2) (hY.pow 2)) hdist)
  have hdot : d t * dd = X t * Xₜ + Y t * Yₜ := by
    dsimp at hd'
    linear_combination hd'/2 + dw*hstat
  have ha : Xw*(X t*Xₜ+Y t*Yₜ) = Y t*(Xw*Yₜ-Yw*Xₜ) := by linear_combination Xₜ*hstat
  have hb : Yw*(X t*Xₜ+Y t*Yₜ) = -X t*(Xw*Yₜ-Yw*Xₜ) := by linear_combination Yₜ*hstat
  have hg : (Xw^2+Yw^2)*(d t*dd)^2 = (d t)^2*(Xw*Yₜ-Yw*Xₜ)^2 := by
    calc
      _ = (Xw*(d t*dd))^2+(Yw*(d t*dd))^2 := by ring
      _ = _ := by rw [hdot, ha, hb, hs]; ring
  apply (eq_div_iff hreg).mpr
  apply mul_left_cancel₀ (pow_ne_zero 2 hpos)
  linear_combination 8*hg

def numerator {R : Type*} [CommRing R] (Sw Pw St Pt : R) : R := 8*(Sw*Pt-Pw*St)^2

def denominator {R : Type*} [CommRing R] (S P Sw Pw : R) : R :=
  Sw^2*(2*P^2-4*S^2+8*P) - 2*Sw*Pw*S*(P-4) + Pw^2*(S^2-2*P-8)

/-- Clearing the two root gaps in the squared norm of the log slopes
gives the symmetric denominator. -/
theorem scaled_norm (x y a b Sw Pw : K) (hxy : x-y ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (ha₂ : a^2=x^2-4) (hb₂ : b^2=y^2-4) :
    (((Sw*x-Pw)/((x-y)*a))^2 + ((Pw-Sw*y)/((x-y)*b))^2) * ((x-y)*a*b)^2 =
      denominator (x+y) (x*y) Sw Pw := by
  calc
    _ = (Sw*x-Pw)^2*b^2+(Pw-Sw*y)^2*a^2 := by field_simp
    _ = _ := by rw [ha₂, hb₂]; unfold denominator; ring

/-- Substituting the implicit derivatives of the spectral roots expresses
the log envelope entirely in the symmetric invariants S=x+y and P=xy.
The variables a and b are the two square-root gaps. -/
theorem envelope_symmetric (x y a b Sw Pw St Pt : K) (hxy : x-y ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (ha₂ : a^2=x^2-4) (hb₂ : b^2=y^2-4)
    (hD : denominator (x+y) (x*y) Sw Pw ≠ 0) :
    let Xw := (Sw*x-Pw)/((x-y)*a)
    let Yw := (Pw-Sw*y)/((x-y)*b)
    let Xt := (St*x-Pt)/((x-y)*a)
    let Yt := (Pt-St*y)/((x-y)*b)
    8*(Xw*Yt-Yw*Xt)^2/(Xw^2+Yw^2) =
      numerator Sw Pw St Pt / denominator (x+y) (x*y) Sw Pw := by
  let Xw := (Sw*x-Pw)/((x-y)*a)
  let Yw := (Pw-Sw*y)/((x-y)*b)
  let Xt := (St*x-Pt)/((x-y)*a)
  let Yt := (Pt-St*y)/((x-y)*b)
  let c := (x-y)*a*b
  have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero hxy ha) hb
  have hdet : (Xw*Yt-Yw*Xt)*c = Sw*Pt-Pw*St := by
    dsimp [Xw, Yw, Xt, Yt, c]
    field_simp
    ring
  have hnorm : (Xw^2+Yw^2)*c^2 = denominator (x+y) (x*y) Sw Pw :=
    scaled_norm x y a b Sw Pw hxy ha hb ha₂ hb₂
  have hr : Xw^2+Yw^2 ≠ 0 := by intro hz; apply hD; rw [← hnorm, hz, zero_mul]
  change 8*(Xw*Yt-Yw*Xt)^2/(Xw^2+Yw^2) = _
  rw [numerator, ← hdet, ← hnorm]
  field_simp

/-- Values of S and P and their two partial derivatives. -/
structure SpectralJet (R : Type*) where
  S : R
  P : R
  Sw : R
  Pw : R
  St : R
  Pt : R

/-- Put h=1/√(2t). Taking the coefficient map to be C gives precisely
the polynomials in the independent gauge variable. -/
def sliceJet {R : Type*} [CommRing R] (f : K →+* R) (t e h : K) (w : R) :
    SpectralJet R :=
  let z := f (e^2/2)
  let A := f ((1+e^2/2)^2) + (w+z)^2
  let B := f ((1+e^2/2)^2) + (w-z)^2
  let S := (f ((t+1)*3 + 3*e^2/2 + (t+1)*e^2/2) + w^2)*f h
  ⟨S, f (t+2+2*e^2)+A*f t⁻¹+B*f (1/2),
    2*w*f h, f ((1/t-1/2)*e^2)+f (2*(1/t+1/2))*w,
    f ((3+e^2/2)*h)-S*f (1/(2*t)), 1-A*f (t^2)⁻¹⟩

def SpectralJet.N {R : Type*} [CommRing R] (j : SpectralJet R) : R :=
  numerator j.Sw j.Pw j.St j.Pt

def SpectralJet.D {R : Type*} [CommRing R] (j : SpectralJet R) : R :=
  denominator j.S j.P j.Sw j.Pw

theorem eval_ND (t e h w : K) :
    let jp := sliceJet (C : K →+* K[X]) t e h X
    let j := sliceJet (RingHom.id K) t e h w
    jp.N.eval w = j.N ∧ jp.D.eval w = j.D := by
  constructor <;>
    simp only [SpectralJet.N, SpectralJet.D, sliceJet, numerator, denominator, eval_add,
      eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one, eval_ofNat,
      RingHom.id_apply]

theorem aeval_ND (t e h : K) (w : E) :
    let jp := sliceJet (C : K →+* K[X]) t e h X
    let j := sliceJet (algebraMap K E) t e h w
    aeval w jp.N = j.N ∧ aeval w jp.D = j.D := by
  constructor <;>
    simp only [SpectralJet.N, SpectralJet.D, sliceJet, numerator, denominator, map_add,
      map_sub, map_mul, map_pow, aeval_C, aeval_X, map_one, map_ofNat]

/-- A distance derivative in the base field forces the endpoint gauge
to be algebraic, for the particular bivariate family of this manuscript. -/
theorem distance_derivative_recovers_skew (t e h dd : K) (w : E)
    (htest : let p := sliceJet (C : K →+* K[X]) t e h X
             p.N.eval 0 * p.D.eval 1 ≠ p.N.eval 1 * p.D.eval 0)
    (hreg : (sliceJet (algebraMap K E) t e h w).D ≠ 0)
    (henv : let j := sliceJet (algebraMap K E) t e h w
            8*(algebraMap K E dd)^2 = j.N/j.D) : IsAlgebraic K w := by
  let p := sliceJet (C : K →+* K[X]) t e h X
  apply recover_of_rational_envelope p.N p.D w (8*dd^2) htest
  rw [(aeval_ND t e h w).1, (aeval_ND t e h w).2]
  simpa only [map_mul, map_pow, map_ofNat] using ((eq_div_iff hreg).mp henv).symm

/-- The removable continuation at W=0 divides the original numerator
and denominator by Pw². For a genuine positive mean and t≠2 that factor
is nonzero. -/
def zeroNumerator {R : Type*} [CommRing R] (j : SpectralJet R) : R := 8*j.St^2
def zeroDenominator {R : Type*} [CommRing R] (j : SpectralJet R) : R := j.S^2-2*j.P-8

/-- The two finite trial values at the limiting endpoint (8,0). At zero
use the continuation of the nonzero-mean expression. -/
theorem exact_trials :
    let j₀ := sliceJet (RingHom.id ℝ) 8 0 (1/4) 0
    let j₁ := sliceJet (RingHom.id ℝ) 8 0 (1/4) 1
    zeroNumerator j₀ / zeroDenominator j₀ = 49/928 ∧ j₁.N/j₁.D = 1/32 := by
  norm_num [sliceJet, SpectralJet.N, SpectralJet.D, numerator, denominator,
    zeroNumerator, zeroDenominator]

end GaussianEndpoint.Distance

namespace GaussianEndpoint.NormalizedDistance
open Filter Distance NormalizedWitness
open scoped Topology
noncomputable section

/-- The six scalar invariants and partial derivatives packed in a single jet. -/
def jet (p : Params) (w : ℝ) : SpectralJet ℝ :=
  ⟨S p w,P p w,2*reciprocalRoot p*w,linearCoeff p + 2*quadCoeff p*w,
    (p.2.1+1+p.2.2.2^2/2)*reciprocalRoot p-S p w*(1/(2*p.1)),
    1-((1+p.2.2.1^2/2)^2+(w+p.2.2.1*p.2.2.2/2)^2)/(p.1^2)⟩

private def reducedTrial (p : Params) :=
  zeroNumerator (jet p 0)*(jet p 1).D - (jet p 1).N*zeroDenominator (jet p 0)

set_option maxHeartbeats 3500000 in
/-- The evaluations at gauges zero and one distinguish the two distance polynomials
on every nearby parameter slice with positive product of mean coordinates. -/
theorem trial_separation : ∀ᶠ p : Params in 𝓝 base, positiveMeans p →
    (jet p 0).N*(jet p 1).D ≠ (jet p 1).N*(jet p 0).D := by
  have hr : Real.sqrt 16 = 4 := by rw [show (16:ℝ) = 4^2 by norm_num,Real.sqrt_sq (by norm_num)]
  have hc : ContinuousAt reducedTrial base := by
    unfold reducedTrial zeroNumerator zeroDenominator SpectralJet.N SpectralJet.D numerator denominator jet
      S P GaussianEndpoint.spectralSum spectralSumNumerator GaussianEndpoint.spectralProduct
      linearCoeff quadCoeff reciprocalRoot
    dsimp
    fun_prop (disch := norm_num [base,Real.sqrt_ne_zero'])
  have hv : reducedTrial base ≠ 0 := by
    norm_num [reducedTrial,jet,base,zeroNumerator,zeroDenominator,SpectralJet.N,SpectralJet.D,
      numerator,denominator,S,P,GaussianEndpoint.spectralSum,spectralSumNumerator,
      GaussianEndpoint.spectralProduct,linearCoeff,quadCoeff,reciprocalRoot,hr]
  have hlin : ContinuousAt (fun p : Params => 1/p.1-1/p.2.1) base := by
    fun_prop (disch := norm_num [base])
  filter_upwards [hc.eventually_ne hv,hlin.eventually_ne (by norm_num [base] : 1/base.1-1/base.2.1 ≠ 0)] with p hp hlin hmean
  have hpw : (jet p 0).Pw ≠ 0 := by simpa [jet,linearCoeff] using mul_ne_zero hlin hmean.ne'
  have fN : (jet p 0).N = (jet p 0).Pw^2 * zeroNumerator (jet p 0) := by
    simp only [SpectralJet.N,numerator,jet,zeroNumerator]; ring
  have fD : (jet p 0).D = (jet p 0).Pw^2 * zeroDenominator (jet p 0) := by
    simp only [SpectralJet.D,denominator,jet,zeroDenominator]; ring
  rw [fN,fD]
  apply sub_ne_zero.mp
  convert mul_ne_zero (pow_ne_zero 2 hpw) hp using 1
  unfold reducedTrial
  ring

end
end GaussianEndpoint.NormalizedDistance

namespace GaussianEndpoint.Distance
open Filter Polynomial NormalizedWitness NormalizedDistance
open scoped Topology

/-- The analytic jet on the standard slice agrees with the two-parameter polynomial jet. -/
theorem standardSlice_jet (p : ℝ × ℝ) (w : ℝ) :
    jet (standardSlice p) w =
      sliceJet (RingHom.id ℝ) p.1 p.2 (Real.sqrt (2*p.1))⁻¹ w := by
  simp only [jet, standardSlice, S, P, linearCoeff, quadCoeff, reciprocalRoot, spectralSum,
    spectralSumNumerator, spectralProduct, sliceJet, RingHom.id_apply, mul_comm p.1 2,
    div_eq_mul_inv]
  congr 1 <;> ring

/-- Nonconstancy of the actual rational expression on an open neighborhood
of (t,e)=(8,0), with the unperturbed line e=0 excluded. -/
theorem nearby_polynomial_separation :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (8,0), p.2 ≠ 0 →
      let jp := sliceJet (C : ℝ →+* ℝ[X]) p.1 p.2 (Real.sqrt (2*p.1))⁻¹ X
      jp.N.eval 0 * jp.D.eval 1 ≠ jp.N.eval 1 * jp.D.eval 0 := by
  filter_upwards [on_standardSlice trial_separation] with p hp he
  dsimp only
  rw [(eval_ND _ _ _ 0).1, (eval_ND _ _ _ 0).2, (eval_ND _ _ _ 1).1, (eval_ND _ _ _ 1).2]
  simpa only [standardSlice_jet] using hp he

end GaussianEndpoint.Distance
