import GaussianEndpoint.Spectra
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FunProp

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

theorem no_distance_derivative_of_transcendental (N D : K[X]) (w : E)
    (htest : N.eval 0 * D.eval 1 ≠ N.eval 1 * D.eval 0) (hw : Transcendental K w) :
    ¬ ∃ v : K, aeval w N = algebraMap K E (8*v^2) * aeval w D := by
  rintro ⟨v,h⟩
  exact hw (recover_of_rational_envelope N D w _ htest h)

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
  have hnorm : (Xw^2+Yw^2)*c^2 = denominator (x+y) (x*y) Sw Pw := by
    calc
      _ = (Sw*x-Pw)^2*b^2+(Pw-Sw*y)^2*a^2 := by
        dsimp [Xw, Yw, c]
        field_simp
      _ = _ := by rw [ha₂, hb₂]; unfold denominator; ring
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

theorem actual_invariants (t e w : ℝ) :
    let j := sliceJet (RingHom.id ℝ) t e (Real.sqrt (2*t))⁻¹ w
    j.S = spectralSum t 2 e e w ∧ j.P = spectralProduct t 2 e e w := by
  constructor <;> simp only [sliceJet, RingHom.id_apply, spectralSum, spectralSumNumerator,
    spectralProduct, div_eq_mul_inv, mul_comm t 2] <;> ring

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

/-- The jet used in the polynomial envelope gives the four actual partial
derivatives of the bivariate lift's spectral invariants. -/
theorem actual_derivatives {t : ℝ} (ht : 0 < t) (e w : ℝ) :
    let j := sliceJet (RingHom.id ℝ) t e (Real.sqrt (2*t))⁻¹ w
    HasDerivAt (spectralSum t 2 e e) j.Sw w ∧
    HasDerivAt (spectralProduct t 2 e e) j.Pw w ∧
    HasDerivAt (fun z ↦ spectralSum z 2 e e w) j.St t ∧
    HasDerivAt (fun z ↦ spectralProduct z 2 e e w) j.Pt t := by
  have ht2 : 0 < t*2 := by positivity
  have hs : 0 < Real.sqrt (t*2) := Real.sqrt_pos.mpr ht2
  have hr : Real.sqrt (t*2)^2 = t*2 := Real.sq_sqrt ht2.le
  have hs0 := hs.ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply ((((hasDerivAt_id w).pow 2).const_add _).div_const _).congr_deriv
    simp only [sliceJet, RingHom.id_apply, mul_comm t 2, id_eq]
    ring
  · have h₁ := ((((hasDerivAt_id w).add_const (e*e/2)).pow 2).const_add
      ((1+e^2/2)^2)).div_const t
    have h₂ := ((((hasDerivAt_id w).sub_const (e*e/2)).pow 2).const_add
      ((1+e^2/2)^2)).div_const 2
    apply ((h₁.const_add (t+2+e^2+e^2)).add h₂).congr_deriv
    simp only [sliceJet, RingHom.id_apply]
    dsimp
    ring
  · have hn := (((((hasDerivAt_id t).add_const 1).mul_const (2+1)).add_const
      ((2+1)*e^2/2)).add ((((hasDerivAt_id t).add_const 1).mul_const (e^2)).div_const 2)).add_const (w^2)
    have hden := ((hasDerivAt_id t).mul_const 2).sqrt ht2.ne'
    apply (hn.div hden hs0).congr_deriv
    dsimp [sliceJet]
    rw [mul_comm 2 t]
    rw [← hr, Real.sqrt_sq hs.le]
    field_simp
    ring
  · have h₁ := (hasDerivAt_const t ((1+e^2/2)^2+(w+e*e/2)^2)).div (hasDerivAt_id t) ht.ne'
    apply (((((hasDerivAt_id t).add_const 2).add_const (e^2)).add_const (e^2)).add h₁
      |>.add_const (((1+e^2/2)^2+(w-e*e/2)^2)/2)).congr_deriv
    dsimp [sliceJet]
    ring

/-- The removable continuation at W=0 divides the original numerator
and denominator by Pw². For a genuine positive mean and t≠2 that factor
is nonzero. -/
def zeroNumerator {R : Type*} [CommRing R] (j : SpectralJet R) : R := 8*j.St^2
def zeroDenominator {R : Type*} [CommRing R] (j : SpectralJet R) : R := j.S^2-2*j.P-8

theorem zero_factors (t e h : K) :
    let j := sliceJet (RingHom.id K) t e h 0
    j.N = j.Pw^2*zeroNumerator j ∧ j.D = j.Pw^2*zeroDenominator j := by
  constructor <;> simp [SpectralJet.N, SpectralJet.D, numerator, denominator,
    zeroNumerator, zeroDenominator, sliceJet]
  ring

/-- The two finite trial values at the limiting endpoint (8,0). At zero
use the continuation of the nonzero-mean expression. -/
theorem exact_trials :
    let j₀ := sliceJet (RingHom.id ℝ) 8 0 (1/4) 0
    let j₁ := sliceJet (RingHom.id ℝ) 8 0 (1/4) 1
    zeroNumerator j₀ / zeroDenominator j₀ = 49/928 ∧ j₁.N/j₁.D = 1/32 := by
  norm_num [sliceJet, SpectralJet.N, SpectralJet.D, numerator, denominator,
    zeroNumerator, zeroDenominator]

/-- Cross-multiplied finite trial separation after removing Pw(0)². -/
noncomputable def trialSeparation (t e : ℝ) : ℝ :=
  let h := (Real.sqrt (2*t))⁻¹
  let j₀ := sliceJet (RingHom.id ℝ) t e h 0
  let j₁ := sliceJet (RingHom.id ℝ) t e h 1
  zeroNumerator j₀*j₁.D - j₁.N*zeroDenominator j₀

private theorem trial_limits : trialSeparation 8 0 ≠ 0 := by
  have hr : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4^2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [trialSeparation, sliceJet, SpectralJet.N, SpectralJet.D, numerator,
    denominator, zeroNumerator, zeroDenominator, hr]

set_option maxHeartbeats 2500000 in
/-- Nonconstancy of the actual rational expression on an open neighborhood
of (t,e)=(8,0), with the unperturbed line e=0 excluded. -/
theorem nearby_polynomial_separation :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (8,0), p.2 ≠ 0 →
      let jp := sliceJet (C : ℝ →+* ℝ[X]) p.1 p.2 (Real.sqrt (2*p.1))⁻¹ X
      jp.N.eval 0 * jp.D.eval 1 ≠ jp.N.eval 1 * jp.D.eval 0 := by
  have hc : ContinuousAt (fun p : ℝ × ℝ ↦ trialSeparation p.1 p.2) (8,0) := by
    unfold trialSeparation zeroNumerator zeroDenominator SpectralJet.N SpectralJet.D
      numerator denominator sliceJet
    dsimp
    fun_prop (disch := norm_num [Real.sqrt_ne_zero'])
  have hsep := hc.eventually_ne trial_limits
  have hc' : ContinuousAt (fun p : ℝ × ℝ ↦ 1/p.1-1/2) (8,0) := by
    fun_prop (disch := norm_num [Real.sqrt_ne_zero'])
  filter_upwards [hsep, hc'.eventually_ne (by norm_num : 1/(8:ℝ)-1/2 ≠ 0)] with p hp hp' he
  dsimp only
  rw [(eval_ND _ _ _ 0).1, (eval_ND _ _ _ 0).2, (eval_ND _ _ _ 1).1, (eval_ND _ _ _ 1).2,
    (zero_factors ..).1, (zero_factors ..).2]
  apply sub_ne_zero.mp
  set j₀ := sliceJet (RingHom.id ℝ) p.1 p.2 (Real.sqrt (2*p.1))⁻¹ 0
  set j₁ := sliceJet (RingHom.id ℝ) p.1 p.2 (Real.sqrt (2*p.1))⁻¹ 1
  rw [show j₀.Pw^2*zeroNumerator j₀*j₁.D - j₁.N*(j₀.Pw^2*zeroDenominator j₀) =
    j₀.Pw^2*trialSeparation p.1 p.2 by change _ = j₀.Pw^2*(_-_); ring]
  apply mul_ne_zero _ hp
  apply pow_ne_zero
  simpa [j₀, sliceJet] using (mul_ne_zero hp' (pow_ne_zero 2 he))

end GaussianEndpoint.Distance
