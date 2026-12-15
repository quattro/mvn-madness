import GaussianEndpoint.Distance
import GaussianEndpoint.Witness

/-! Algebraic recovery of the fiber coordinate from the stationary logarithm
ratio. Two finite trial fibers certify nonconstancy, including after perturbing
the endpoint away from the zero-mean family. -/
namespace GaussianEndpoint.RatioRecovery
open Distance Polynomial Filter
open scoped Topology

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

/-- Product of the numerator and denominator of the squared ratio. -/
def product {A : Type*} [CommRing A] (j : SpectralJet A) : A :=
  (j.Sw^2*j.P - j.Sw*j.Pw*j.S + j.Pw^2)^2 * ((j.P+4)^2-4*j.S^2)

/-- Square of their sum. -/
def total {A : Type*} [CommRing A] (j : SpectralJet A) : A := j.D^2

theorem symmetric_ratio (j : SpectralJet E) (x y r : E)
    (hs : j.S = x+y) (hp : j.P = x*y) (hr : r ≠ 0)
    (he : (j.Sw*y-j.Pw)^2*(x^2-4) = r^2*((j.Sw*x-j.Pw)^2*(y^2-4))) :
    total j = (r+r⁻¹)^2 * product j := by
  let n := (j.Sw*y-j.Pw)^2*(x^2-4)
  let d := (j.Sw*x-j.Pw)^2*(y^2-4)
  have h₁ : j.D = n+d := by unfold SpectralJet.D denominator n d; rw [hs,hp]; ring
  have h₂ : product j = n*d := by unfold product n d; rw [hs,hp]; ring
  have h₃ : n = r^2*d := he
  rw [total,h₁,h₂,h₃]
  field_simp

theorem ratio_recovers_skew (t e h r : K) (w x y : E) (hr : r ≠ 0)
    (htest : let j := sliceJet (C : K →+* K[X]) t e h X
             (total j).eval 0 * (product j).eval 1 ≠ (total j).eval 1 * (product j).eval 0)
    (hs : (sliceJet (algebraMap K E) t e h w).S = x+y)
    (hp : (sliceJet (algebraMap K E) t e h w).P = x*y)
    (he : let j := sliceJet (algebraMap K E) t e h w
          (j.Sw*y-j.Pw)^2*(x^2-4) =
            (algebraMap K E r)^2*((j.Sw*x-j.Pw)^2*(y^2-4))) : IsAlgebraic K w := by
  let jp := sliceJet (C : K →+* K[X]) t e h X
  apply recover_of_rational_envelope (total jp) (product jp) w ((r+r⁻¹)^2) htest
  simpa only [jp, total, product, SpectralJet.D, sliceJet, denominator, map_pow, map_add,
    map_mul, map_sub, map_inv₀, map_ofNat, aeval_C, aeval_X, map_one] using
    symmetric_ratio (sliceJet (algebraMap K E) t e h w) x y (algebraMap K E r)
      hs hp ((_root_.map_ne_zero _).2 hr) he

private def zeroTotal {A : Type*} [CommRing A] (j : SpectralJet A) := (j.S^2-2*j.P-8)^2
private def zeroProduct {A : Type*} [CommRing A] (j : SpectralJet A) := (j.P+4)^2-4*j.S^2

private theorem factors (t e h : K) :
    let j := sliceJet (RingHom.id K) t e h 0
    total j = j.Pw^4*zeroTotal j ∧ product j = j.Pw^4*zeroProduct j := by
  let j := sliceJet (RingHom.id K) t e h 0
  have hs : j.Sw = 0 := by simp [j, sliceJet]
  change total j = _ ∧ product j = _
  constructor <;> simp only [total, product, zeroTotal, zeroProduct, SpectralJet.D,
    denominator, hs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
    mul_zero, zero_sub, sub_zero, zero_add, add_zero] <;> ring

private noncomputable def separation (t e : ℝ) : ℝ :=
  let h := (Real.sqrt (2*t))⁻¹
  let j₀ := sliceJet (RingHom.id ℝ) t e h 0
  let j₁ := sliceJet (RingHom.id ℝ) t e h 1
  zeroTotal j₀ * product j₁ - total j₁ * zeroProduct j₀

private theorem separation_base : separation 8 0 ≠ 0 := by
  have hr : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4^2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [separation, zeroTotal, zeroProduct, total, product, SpectralJet.D, denominator,
    sliceJet, hr]

theorem eval_pair (t e h w : K) :
    let jp := sliceJet (C : K →+* K[X]) t e h X
    let j := sliceJet (RingHom.id K) t e h w
    (total jp).eval w = total j ∧ (product jp).eval w = product j := by
  constructor <;> simp only [total, product, SpectralJet.D, sliceJet, denominator, eval_sub,
    eval_add, eval_pow, eval_mul, eval_C, eval_X, eval_ofNat, RingHom.id_apply]

set_option maxHeartbeats 3500000 in
theorem nearby_ratio_separation :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (8,0), p.2 ≠ 0 →
      let j := sliceJet (C : ℝ →+* ℝ[X]) p.1 p.2 (Real.sqrt (2*p.1))⁻¹ X
      (total j).eval 0 * (product j).eval 1 ≠ (total j).eval 1 * (product j).eval 0 := by
  have hc : ContinuousAt (fun p : ℝ × ℝ => separation p.1 p.2) (8,0) := by
    unfold separation zeroTotal zeroProduct total product SpectralJet.D denominator sliceJet
    dsimp
    fun_prop (disch := norm_num [Real.sqrt_ne_zero'])
  have hc' : ContinuousAt (fun p : ℝ × ℝ => 1/p.1-1/2) (8,0) := by
    fun_prop (disch := norm_num)
  filter_upwards [hc.eventually_ne separation_base,
    hc'.eventually_ne (by norm_num : 1/(8:ℝ)-1/2 ≠ 0)] with p hp hp' he
  dsimp only
  rw [(eval_pair _ _ _ 0).1, (eval_pair _ _ _ 0).2, (eval_pair _ _ _ 1).1,
    (eval_pair _ _ _ 1).2, (factors ..).1, (factors ..).2]
  apply sub_ne_zero.mp
  set j₀ := sliceJet (RingHom.id ℝ) p.1 p.2 (Real.sqrt (2*p.1))⁻¹ 0
  set j₁ := sliceJet (RingHom.id ℝ) p.1 p.2 (Real.sqrt (2*p.1))⁻¹ 1
  rw [show j₀.Pw^4*zeroTotal j₀*product j₁ - total j₁*(j₀.Pw^4*zeroProduct j₀) =
      j₀.Pw^4 * separation p.1 p.2 by
    change _ = j₀.Pw^4*(_-_)
    ring]
  apply mul_ne_zero _ hp
  apply pow_ne_zero
  simpa [j₀, sliceJet] using (mul_ne_zero hp' (pow_ne_zero 2 he))

end GaussianEndpoint.RatioRecovery
