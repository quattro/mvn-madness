import GaussianEndpoint.NormalizedJet

/-! The stationary logarithm ratio algebraically determines the minimizing
gauge throughout an open four-parameter family of normalized endpoints. -/

namespace GaussianEndpoint.NormalizedRatio
open Distance Polynomial Filter GermJet MeromorphicGerm RatioRecovery NormalizedWitness
open NormalizedJet (realJet)
open scoped Topology
noncomputable section

variable {K L : Type*} [Field K] [Field L]

/-- Finite trial gauges certify nonconstancy over the coefficient field. -/
def Separated (p : Params) : Prop :=
  let l := realJet p 0
  let r := realJet p 1
  total l * product r ≠ total r * product l

/-- Symmetric polynomial form of the stationary logarithm-ratio identity. -/
def Envelope (p : Params) (w r : ℝ) : Prop :=
  total (realJet p w) = (r+r⁻¹)^2 * product (realJet p w)

private def zeroTotal (j : SpectralJet ℝ) := (j.S^2-2*j.P-8)^2
private def zeroProduct (j : SpectralJet ℝ) := (j.P+4)^2-4*j.S^2

private theorem factors (p : Params) :
    let j := realJet p 0
    total j = j.Pw^4*zeroTotal j ∧ product j = j.Pw^4*zeroProduct j := by
  let j := realJet p 0
  have hs : j.Sw = 0 := by simp [j, realJet, NormalizedJet.sliceJet]
  change total j = _ ∧ product j = _
  constructor <;> simp only [total, product, zeroTotal, zeroProduct, SpectralJet.D,
    denominator, hs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
    mul_zero, sub_zero, zero_add] <;> ring

private def separation (p : Params) : ℝ :=
  zeroTotal (realJet p 0) * product (realJet p 1) - total (realJet p 1) * zeroProduct (realJet p 0)

private theorem separation_base : separation base ≠ 0 := by
  have hr : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4^2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [separation, zeroTotal, zeroProduct, total, product, SpectralJet.D, denominator,
    realJet, NormalizedJet.sliceJet, reciprocalRoot, hr]

set_option maxHeartbeats 3500000 in
theorem nearby_ratio_separation : ∀ᶠ p in 𝓝 base, positiveMeans p → Separated p := by
  have hc : ContinuousAt separation base := by
    unfold separation zeroTotal zeroProduct total product SpectralJet.D denominator realJet
      NormalizedJet.sliceJet reciprocalRoot
    dsimp
    fun_prop (disch := norm_num [Real.sqrt_ne_zero'])
  have hc' : ContinuousAt (fun p : Params => 1/p.1-1/p.2.1) base := by
    fun_prop (disch := norm_num)
  filter_upwards [hc.eventually_ne separation_base, hc'.eventually_ne (by norm_num : 1/(8:ℝ)-1/2≠0)] with p hp hp' hmeans
  have hn : (realJet p 0).Pw ≠ 0 := by
    simpa [realJet, NormalizedJet.sliceJet] using mul_ne_zero hp' hmeans.ne'
  unfold Separated
  dsimp only
  rw [(factors p).1, (factors p).2]
  apply sub_ne_zero.mp
  convert mul_ne_zero (pow_ne_zero 4 hn) hp using 1
  unfold separation
  ring

theorem envelope_of_critical {p : Params} {w : ℝ} (hb : 0 < p.2.1) (ha : p.2.1 < p.1)
    (huv : positiveMeans p) (hy : 2 < low p w) (hxy : low p w < high p w)
    (hc : deriv (E p) w = 0) :
    Envelope p w (Stationarity.spectralLog (high p w) / Stationarity.spectralLog (low p w)) := by
  let x := high p w
  let y := low p w
  let r := algebraicRatio p w
  let j := realJet p w
  have eqn := critical_ratio hb ha huv hy hxy hc
  have hr : r ≠ 0 := by
    intro h
    change Stationarity.spectralLog x = r * Stationarity.spectralLog y at eqn
    rw [h, zero_mul] at eqn
    exact (Stationarity.spectralLog_pos (hy.trans hxy)).ne' eqn
  unfold Envelope
  rw [(div_eq_iff (Stationarity.spectralLog_pos hy).ne').mpr eqn]
  obtain ⟨js,jp⟩ := NormalizedJet.actual_invariants p w
  obtain ⟨sum,prod⟩ := roots hxy
  have sx : j.S = x+y := js.trans sum.symm
  have px : j.P = x*y := jp.trans prod.symm
  apply symmetric_ratio j x y r sx px hr
  let A := Real.sqrt (x^2-4)
  let B := Real.sqrt (y^2-4)
  have rx : r = ((j.Sw*y-j.Pw)*A)/((j.Sw*x-j.Pw)*B) := rfl
  have den : (j.Sw*x-j.Pw)*B ≠ 0 := by intro hz; exact hr (by rw [rx,hz,div_zero])
  have cross := congrArg (fun z : ℝ => z^2) ((eq_div_iff den).mp rx)
  have hxg : 0 < x^2-4 := by have : 2<x := hy.trans hxy; nlinarith
  have hyg : 0 < y^2-4 := by change 2 < y at hy; nlinarith
  rw [← Real.sq_sqrt hxg.le,← Real.sq_sqrt hyg.le]
  change _ * A^2 = r^2 * (_ * B^2)
  linear_combination (norm := ring) -cross

private theorem map_pair (i : K →+* L) (a b u v h w : K) :
    let j := NormalizedJet.sliceJet (RingHom.id K) a b u v h w
    let q := NormalizedJet.sliceJet (RingHom.id L) (i a) (i b) (i u) (i v) (i h) (i w)
    i (total j) = total q ∧ i (product j) = product q := by
  constructor <;> simp only [total, product, SpectralJet.D, denominator, NormalizedJet.sliceJet,
    RingHom.id_apply, map_pow, map_mul, map_add, map_sub, map_ofNat, map_one, map_div₀, map_inv₀]

private theorem eval_pair (a b u v h w : K) :
    let jp := NormalizedJet.sliceJet (C : K →+* K[X]) a b u v h X
    let j := NormalizedJet.sliceJet (RingHom.id K) a b u v h w
    (total jp).eval w = total j ∧ (product jp).eval w = product j := by
  constructor <;> simp only [total, product, SpectralJet.D, NormalizedJet.sliceJet, denominator,
    eval_sub, eval_add, eval_pow, eval_mul, eval_C, eval_X, eval_ofNat, RingHom.id_apply]

private theorem aeval_pair [Algebra K L] (a b u v h : K) (w : L) :
    let jp := NormalizedJet.sliceJet (C : K →+* K[X]) a b u v h X
    let q := NormalizedJet.sliceJet (RingHom.id L) (algebraMap K L a) (algebraMap K L b)
      (algebraMap K L u) (algebraMap K L v) (algebraMap K L h) w
    aeval w (total jp) = total q ∧ aeval w (product jp) = product q := by
  constructor <;> simp only [total, product, SpectralJet.D, denominator, NormalizedJet.sliceJet,
    RingHom.id_apply, map_pow, map_mul, map_add, map_sub, map_ofNat, aeval_C, aeval_X, map_one,
    map_div₀, map_inv₀]

/-- Algebraic recovery in any germ field containing the stationary logarithm ratio. -/
theorem ratio_recovers_germ {a b u v : ℝ} {w r : ℝ → ℝ} (ha : 0 < a) (hb : 0 < b)
    (hw : AnalyticAt ℝ w a) (hr : AnalyticAt ℝ r a)
    (htest : ∀ᶠ t in 𝓝 a, Separated (t,b,u,v))
    (henv : ∀ᶠ t in 𝓝 a, Envelope (t,b,u,v) (w t) (r t))
    {F : IntermediateField (Coefficients a) (At a)} (rr : ofReal r hr ∈ F) :
    IsAlgebraic F (ofReal w hw) := by
  let C₀ := Coefficients a
  let i := algebraMap F (At a)
  obtain ⟨t₀,mt,rt⟩ := coordinate_mem_coefficients a
  obtain ⟨b₀,mb,rb⟩ := RepresentsIn.const C₀ b
  obtain ⟨u₀,mu,ru⟩ := RepresentsIn.const C₀ u
  obtain ⟨v₀,mv,rv⟩ := RepresentsIn.const C₀ v
  obtain ⟨h₀,mh,rh⟩ := NormalizedJet.reciprocal_rep ha hb
  let T := algebraMap C₀ F ⟨t₀,mt⟩
  let B := algebraMap C₀ F ⟨b₀,mb⟩
  let U := algebraMap C₀ F ⟨u₀,mu⟩
  let V := algebraMap C₀ F ⟨v₀,mv⟩
  let H := algebraMap C₀ F ⟨h₀,mh⟩
  let W := ofReal w hw
  let R : F := ⟨ofReal r hr,rr⟩
  have t' : Rep (i T) id := rt
  have b' : Rep (i B) (fun _ => b) := rb
  have u' : Rep (i U) (fun _ => u) := ru
  have v' : Rep (i V) (fun _ => v) := rv
  have h' : Rep (i H) (fun t => (Real.sqrt (t*b))⁻¹) := rh
  have w' : Rep W w := rfl
  have r' : Rep (i R) r := rfl
  let jf := fun z => NormalizedJet.sliceJet (RingHom.id F) T B U V H z
  let jr := fun t z => realJet (t,b,u,v) z
  let jh := NormalizedJet.sliceJet (RingHom.id (At a)) (i T) (i B) (i U) (i V) (i H) W
  let jp := NormalizedJet.sliceJet (C : F →+* F[X]) T B U V H X
  have eval_at (n : ℕ) :
      Rep (i (total (jf n))) (fun t => total (jr t n)) ∧
      Rep (i (product (jf n))) (fun t => product (jr t n)) := by
    obtain ⟨hn,hd⟩ := map_pair i T B U V H (n:F)
    dsimp only [jf,jr]
    rw [hn,hd,map_natCast]
    exact (NormalizedJet.jet_data t' b' u' v' h' (rep_nat n)).2
  have r₀ := eval_at 0
  have r₁ := eval_at 1
  simp only [Nat.cast_zero,Nat.cast_one] at r₀ r₁
  have rtrial := rep_sub (rep_mul r₀.1 r₁.2) (rep_mul r₁.1 r₀.2)
  rw [← map_mul, ← map_mul, ← map_sub] at rtrial
  have htF := sub_ne_zero.mp ((_root_.map_ne_zero i).mp
    (rep_ne rtrial (htest.mono fun _ ht => sub_ne_zero.mpr ht)))
  obtain ⟨rtot,rprod⟩ := (NormalizedJet.jet_data t' b' u' v' h' w').2
  have hv : total jh = (i R + (i R)⁻¹)^2 * product jh := rep_eq rtot
    (rep_mul (rep_pow (rep_add r' (rep_inv r')) 2) rprod) henv
  apply recover_of_rational_envelope (total jp) (product jp) W ((R+R⁻¹)^2)
  · simpa only [jp, (eval_pair T B U V H 0).1, (eval_pair T B U V H 0).2,
      (eval_pair T B U V H 1).1, (eval_pair T B U V H 1).2] using htF
  · rw [(aeval_pair T B U V H W).1, (aeval_pair T B U V H W).2, map_pow, map_add, map_inv₀]
    exact hv

end
end GaussianEndpoint.NormalizedRatio

namespace GaussianEndpoint.RatioRecovery
open Distance Polynomial Filter NormalizedWitness
open scoped Topology

/-- Specialize the two trial values to the family with equal means. -/
theorem nearby_ratio_separation :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (8,0), p.2 ≠ 0 →
      let j := sliceJet (C : ℝ →+* ℝ[X]) p.1 p.2 (Real.sqrt (2*p.1))⁻¹ X
      (total j).eval 0 * (product j).eval 1 ≠ (total j).eval 1 * (product j).eval 0 := by
  filter_upwards [on_standardSlice NormalizedRatio.nearby_ratio_separation] with p hp he
  dsimp only
  rw [(eval_pair _ _ _ 0).1, (eval_pair _ _ _ 0).2,
    (eval_pair _ _ _ 1).1, (eval_pair _ _ _ 1).2]
  simpa only [NormalizedRatio.Separated, ← NormalizedDistance.jet_eq, standardSlice_jet] using hp he

end GaussianEndpoint.RatioRecovery
