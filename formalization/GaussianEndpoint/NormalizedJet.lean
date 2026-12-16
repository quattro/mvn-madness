import GaussianEndpoint.GermJet
import GaussianEndpoint.RatioRecovery
import GaussianEndpoint.WitnessCurve

/-! The symmetric spectral invariants and their first partial derivatives for arbitrary
normalized bivariate endpoints. The coefficient map permits evaluation at a formal gauge. -/

namespace GaussianEndpoint.NormalizedJet
open Distance Polynomial Filter GermJet MeromorphicGerm RatioRecovery

variable {K L : Type*} [Field K] [Field L]

/-- The partials are taken in the skew coordinate and the first covariance eigenvalue.
Over the reals the coefficient `h` is the reciprocal square root of `a*b`. -/
def sliceJet {R : Type*} [CommRing R] (f : K →+* R) (a b u v h : K) (w : R) :
    SpectralJet R :=
  let z := f (u*v/2)
  let A := f ((1+u^2/2)^2)+(w+z)^2
  let B := f ((1+v^2/2)^2)+(w-z)^2
  let S := (f ((a+1)*(b+1)+(b+1)*u^2/2+(a+1)*v^2/2)+w^2)*f h
  ⟨S,f (a+b+u^2+v^2)+A*f a⁻¹+B*f b⁻¹,
    2*f h*w, f ((1/a-1/b)*(u*v))+f (2*(1/a+1/b))*w,
    f ((b+1+v^2/2)*h)-S*f (1/(2*a)), 1-A*f (a^2)⁻¹⟩

noncomputable def realJet (p : NormalizedWitness.Params) (w : ℝ) : SpectralJet ℝ :=
  sliceJet (RingHom.id ℝ) p.1 p.2.1 p.2.2.1 p.2.2.2 (NormalizedWitness.reciprocalRoot p) w

theorem actual_invariants (p : NormalizedWitness.Params) (w : ℝ) :
    (realJet p w).S = NormalizedWitness.S p w ∧ (realJet p w).P = NormalizedWitness.P p w := by
  constructor <;> simp only [realJet, sliceJet, RingHom.id_apply, NormalizedWitness.S,
    NormalizedWitness.P, NormalizedWitness.reciprocalRoot, spectralSum, spectralSumNumerator,
    spectralProduct, div_eq_mul_inv]

theorem eval_ND (a b u v h w : K) :
    let jp := sliceJet (C : K →+* K[X]) a b u v h X
    let j := sliceJet (RingHom.id K) a b u v h w
    jp.N.eval w = j.N ∧ jp.D.eval w = j.D := by
  constructor <;> simp only [SpectralJet.N, SpectralJet.D, sliceJet, numerator, denominator,
    eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one, eval_ofNat, RingHom.id_apply]

theorem map_ND (i : K →+* L) (a b u v h w : K) :
    let j := sliceJet (RingHom.id K) a b u v h w
    let q := sliceJet (RingHom.id L) (i a) (i b) (i u) (i v) (i h) (i w)
    i j.N = q.N ∧ i j.D = q.D := by
  constructor <;> simp only [SpectralJet.N, SpectralJet.D, numerator, denominator, sliceJet,
    RingHom.id_apply, map_add, map_sub, map_mul, map_pow, map_div₀, map_inv₀, map_one, map_ofNat]

theorem aeval_ND [Algebra K L] (a b u v h : K) (w : L) :
    let jp := sliceJet (C : K →+* K[X]) a b u v h X
    let q := sliceJet (RingHom.id L) (algebraMap K L a) (algebraMap K L b) (algebraMap K L u)
      (algebraMap K L v) (algebraMap K L h) w
    aeval w jp.N = q.N ∧ aeval w jp.D = q.D := by
  constructor <;> simp only [SpectralJet.N, SpectralJet.D, numerator, denominator, sliceJet,
    RingHom.id_apply, map_add, map_sub, map_mul, map_pow, map_div₀, map_inv₀, map_one, map_ofNat,
    aeval_C, aeval_X]

theorem jet_data {c : ℝ} {A B U V H W : At c} {a b u v h w : ℝ → ℝ}
    (a' : Rep A a) (b' : Rep B b) (u' : Rep U u) (v' : Rep V v) (h' : Rep H h) (w' : Rep W w) :
    let p := sliceJet (RingHom.id (At c)) A B U V H W
    let j := fun t => sliceJet (RingHom.id ℝ) (a t) (b t) (u t) (v t) (h t) (w t)
    (Rep p.N (fun t => (j t).N) ∧ Rep p.D (fun t => (j t).D)) ∧
    (Rep (total p) (fun t => total (j t)) ∧ Rep (product p) (fun t => product (j t))) := by
  have c1 := rep_nat (a := c) 1
  have c2 := rep_nat (a := c) 2
  have c4 := rep_nat (a := c) 4
  have c8 := rep_nat (a := c) 8
  have z := rep_div (rep_mul u' v') c2
  have aa := rep_add (rep_pow (rep_add c1 (rep_div (rep_pow u' 2) c2)) 2) (rep_pow (rep_add w' z) 2)
  have bb := rep_add (rep_pow (rep_add c1 (rep_div (rep_pow v' 2) c2)) 2) (rep_pow (rep_sub w' z) 2)
  have S := rep_mul (rep_add (rep_add (rep_add (rep_mul (rep_add a' c1) (rep_add b' c1))
    (rep_div (rep_mul (rep_add b' c1) (rep_pow u' 2)) c2))
    (rep_div (rep_mul (rep_add a' c1) (rep_pow v' 2)) c2)) (rep_pow w' 2)) h'
  have P := rep_add (rep_add (rep_add (rep_add (rep_add a' b') (rep_pow u' 2)) (rep_pow v' 2))
    (rep_mul aa (rep_inv a'))) (rep_mul bb (rep_inv b'))
  have Sw := rep_mul (rep_mul c2 h') w'
  have Pw := rep_add (rep_mul (rep_sub (rep_div c1 a') (rep_div c1 b')) (rep_mul u' v'))
    (rep_mul (rep_mul c2 (rep_add (rep_div c1 a') (rep_div c1 b'))) w')
  have St := rep_sub (rep_mul (rep_add (rep_add b' c1) (rep_div (rep_pow v' 2) c2)) h')
    (rep_mul S (rep_div c1 (rep_mul c2 a')))
  have Pt := rep_sub c1 (rep_mul aa (rep_inv (rep_pow a' 2)))
  have N := rep_mul c8 (rep_pow (rep_sub (rep_mul Sw Pt) (rep_mul Pw St)) 2)
  have D := rep_add (rep_sub (rep_mul (rep_pow Sw 2)
    (rep_add (rep_sub (rep_mul c2 (rep_pow P 2)) (rep_mul c4 (rep_pow S 2))) (rep_mul c8 P)))
    (rep_mul (rep_mul (rep_mul (rep_mul c2 Sw) Pw) S) (rep_sub P c4)))
    (rep_mul (rep_pow Pw 2) (rep_sub (rep_sub (rep_pow S 2) (rep_mul c2 P)) c8))
  refine ⟨⟨N,D⟩, rep_pow D 2, ?_⟩
  exact rep_mul (rep_pow (rep_add (rep_sub (rep_mul (rep_pow Sw 2) P) (rep_mul (rep_mul Sw Pw) S))
    (rep_pow Pw 2)) 2) (rep_sub (rep_pow (rep_add P c4) 2) (rep_mul c4 (rep_pow S 2)))

theorem reciprocal_rep {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    RepresentsIn (Coefficients a) (fun t => (Real.sqrt (t*b))⁻¹) := by
  apply RepresentsIn.inv
  apply ((sqrt_coordinate_mem_coefficients ha).mul (RepresentsIn.const _ (Real.sqrt (b/2)))).congr
  apply Filter.Eventually.of_forall
  intro t
  change Real.sqrt (2*t) * Real.sqrt (b/2) = Real.sqrt (t*b)
  rw [← Real.sqrt_mul' _ (show 0 ≤ b/2 by positivity)]
  congr 1
  ring

end GaussianEndpoint.NormalizedJet

namespace GaussianEndpoint.NormalizedDistance
open NormalizedWitness

/-- The pointwise partial derivatives agree with evaluation of the polynomial jet. -/
theorem jet_eq (p : Params) (w : ℝ) : jet p w = NormalizedJet.realJet p w := by
  simp only [jet, NormalizedJet.realJet, NormalizedJet.sliceJet, RingHom.id_apply, S, P,
    linearCoeff, quadCoeff, reciprocalRoot, spectralSum, spectralSumNumerator, spectralProduct,
    div_eq_mul_inv]

end GaussianEndpoint.NormalizedDistance
