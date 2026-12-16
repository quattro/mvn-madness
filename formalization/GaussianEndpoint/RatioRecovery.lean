import GaussianEndpoint.Distance

/-! Algebraic recovery of the fiber coordinate from the stationary logarithm
ratio using two distinct trial values. -/
namespace GaussianEndpoint.RatioRecovery
open Distance Polynomial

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

theorem eval_pair (t e h w : K) :
    let jp := sliceJet (C : K →+* K[X]) t e h X
    let j := sliceJet (RingHom.id K) t e h w
    (total jp).eval w = total j ∧ (product jp).eval w = product j := by
  constructor <;> simp only [total, product, SpectralJet.D, sliceJet, denominator, eval_sub,
    eval_add, eval_pow, eval_mul, eval_C, eval_X, eval_ofNat, RingHom.id_apply]

end GaussianEndpoint.RatioRecovery
