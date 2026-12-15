import GaussianEndpoint.ScalarGaussian
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.FinCases

/-! Scalar counterexample to the midpoint and subdivision rules in Algorithms 1
and 2 of Nielsen, arXiv:2307.10644v3. All estimates use exact real arithmetic.
The source embeds as the identity, so the proposed midpoint uses one principal
matrix square root. We allow arbitrary further subdivision after the first cut. -/

namespace GaussianEndpoint.Nielsen
open ScalarGaussian Real Matrix
open scoped MatrixOrder
noncomputable section

def p : Point := ⟨0, 1, one_pos⟩
def q : Point := ⟨7/6, 1, one_pos⟩
def m : Point := ⟨2/3, √(29/24), by positivity⟩

abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

/-- The factors in (8)–(9) of v3, specialized to one dimension. -/
def embed (a : Point) : Mat :=
  let L : Mat := !![1, 0, 0; a.mean, 1, 0; 0, -a.mean, 1]
  L * diagonal ![(a.sd ^ 2)⁻¹, 1, a.sd ^ 2] * Lᵀ

/-- Output in mean and variance coordinates, as in (10)–(11). -/
def project (A : Mat) : ℝ × ℝ := ((A 0 0)⁻¹ * A 0 1, (A 0 0)⁻¹)

def H : Mat :=
  !![144/174, 96/174, 18/174;
     96/174, 238/174, -75/174;
     18/174, -75/174, 256/174]

local macro "entries" : tactic => `(tactic|
  (ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.one_apply, Matrix.diagonal_apply,
      Fin.sum_univ_succ, Matrix.conjTranspose_apply, Matrix.transpose_apply] <;> norm_num))

theorem source_identity : embed p = 1 := by
  unfold embed p
  entries

theorem principal_root : CFC.sqrt (embed q) = H := by
  apply CFC.sqrt_unique
  · unfold H embed q
    entries
  · let L : Mat := !![1, 0, 0; 2/3, 1, 0; 1/8, -1/2, 1]
    let D : Mat := diagonal ![24/29, 1, 29/24]
    have hd : D.PosSemidef := by
      unfold D
      rw [Matrix.posSemidef_diagonal_iff]
      intro i
      fin_cases i <;> norm_num
    have he : H = L * D * Lᴴ := by
      unfold H L D
      entries
    rw [he]
    exact (hd.mul_mul_conjTranspose_same L).nonneg

/-- At the proposed mean the true semicircle has variance 7/6. -/
theorem midpoint_off_arc :
    embed p = 1 ∧ project (CFC.sqrt (embed q)) = (m.mean, m.sd ^ 2) ∧
    m.sd ^ 2 = 29/24 ∧ 1 + m.mean * (q.mean - m.mean) / 2 = 7/6 ∧
    m.sd ^ 2 ≠ 1 + m.mean * (q.mean - m.mean) / 2 := by
  rw [principal_root]
  refine ⟨source_identity, ?_⟩
  simp only [m, q, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 29/24)]
  norm_num [project, H]

/- The scalar distance is √2 times hyperbolic distance. -/
private def point (a : Point) : UpperHalfPlane :=
  ⟨⟨a.mean / √2, a.sd⟩, a.positive⟩

private def d (a b : Point) := dist (point a) (point b)

private theorem cosh_d (a b : Point) :
    cosh (d a b) = ((a.mean - b.mean)^2 + 2*a.sd^2 + 2*b.sd^2)/(4*a.sd*b.sd) := by
  rw [d, UpperHalfPlane.cosh_dist']
  change ((a.mean / √2 - b.mean / √2)^2 + a.sd^2 + b.sd^2)/(2*a.sd*b.sd) = _
  rw [← sub_div, div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

private theorem distance_eq (a b : Point) : distance a b = √2 * d a b := by
  unfold distance
  congr 1
  conv_rhs => rw [← Real.arcosh_cosh (show 0 ≤ d a b from dist_nonneg), cosh_d]
  congr 1
  field_simp [a.positive.ne', b.positive.ne']
  ring

private theorem triangle (a b c : Point) :
    distance a c ≤ distance a b + distance b c := by
  rw [distance_eq, distance_eq, distance_eq, ← mul_add]
  exact mul_le_mul_of_nonneg_left (dist_triangle _ _ _) (sqrt_nonneg _)

/-- Jeffreys divergence, the sum of the two directed KL divergences. -/
def jeffreys (a b : Point) :=
  ((a.sd^2-b.sd^2)^2 + (a.sd^2+b.sd^2)*(a.mean-b.mean)^2)/(2*a.sd^2*b.sd^2)

private theorem half_angle (x : ℝ) : cosh x = 1 + 2 * sinh (x/2)^2 := by
  calc
    _ = cosh (2 * (x/2)) := by ring_nf
    _ = _ := by rw [cosh_two_mul, cosh_sq']; ring

theorem jeffreys_bound (a b : Point) : distance a b ≤ √(jeffreys a b) := by
  apply Real.le_sqrt_of_sq_le
  calc
    _ ≤ 4 * (cosh (d a b) - 1) := by
      have hn : 0 ≤ d a b / 2 := div_nonneg dist_nonneg (by norm_num)
      have hs := pow_le_pow_left₀ hn (Real.self_le_sinh_iff.mpr hn) 2
      rw [distance_eq, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), half_angle]
      linarith
    _ ≤ jeffreys a b := by
      have ha := a.positive
      have hb := b.positive
      rw [cosh_d, jeffreys]
      field_simp
      nlinarith only [sq_nonneg ((a.sd-b.sd)^2), sq_nonneg ((a.sd-b.sd)*(a.mean-b.mean))]

private theorem direct_cosh : cosh (d p q) = 193/144 := by
  rw [cosh_d]
  norm_num [p, q]

/-- Two applications of the half-angle identity give a rational upper bound. -/
private theorem direct_lt : d p q < 81/100 := by
  let u := d p q
  have hu : 0 ≤ u := dist_nonneg
  have ht : cosh (u/2) < 1082/1000 := by
    apply (sq_lt_sq₀ (Real.cosh_pos _).le (by norm_num : (0:ℝ) ≤ 1082/1000)).mp
    have h : 193/144 = 1 + 2 * sinh (u/2)^2 := direct_cosh.symm.trans (half_angle u)
    rw [cosh_sq']
    linarith
  rw [half_angle] at ht
  have hl := Real.self_le_sinh_iff.mpr (show 0 ≤ u/2/2 by linarith)
  change u < _
  nlinarith [sq_nonneg (sinh (u/2/2) - 81/400)]

private theorem detour_cosh :
    193/144 + 73/100000 < cosh (d p m + d m q) ∧
    cosh (d p m + d m q) < 1342/1000 := by
  have hs2 := midpoint_off_arc.2.2.1
  have ha : cosh (d p m) = (175/144) / m.sd := by
    rw [cosh_d, hs2]
    change ((0-2/3)^2 + 2*1^2 + 2*(29/24))/(4*1*m.sd) = _
    ring
  have hb : cosh (d m q) = (7/6) / m.sd := by
    rw [cosh_d, hs2]
    change ((2/3-7/6)^2 + 2*(29/24) + 2*1^2)/(4*m.sd*1) = _
    ring
  have hc : cosh (d p m) * cosh (d m q) = 1225/1044 := by
    rw [ha, hb, div_mul_div_comm, ← sq, hs2]
    norm_num
  have hsq : (sinh (d p m) * sinh (d m q))^2 = 61259/2179872 := by
    rw [mul_pow, sinh_sq, sinh_sq, ha, hb, div_pow, div_pow (7/6:ℝ) m.sd, hs2]
    norm_num
  have hn := mul_nonneg (sinh_nonneg_iff.mpr (show 0 ≤ d p m from dist_nonneg))
    (sinh_nonneg_iff.mpr (show 0 ≤ d m q from dist_nonneg))
  rw [cosh_add, hc]
  constructor
  · rw [← sub_lt_iff_lt_add', ← sq_lt_sq₀ (by norm_num) hn, hsq]
    norm_num
  · rw [← lt_sub_iff_add_lt', ← sq_lt_sq₀ hn (by norm_num), hsq]
    norm_num

/-- The length forced by a visit to m exceeds the target by over 0.1%. -/
theorem detour_gap : (1 + 1/1000) * distance p q < distance p m + distance m q := by
  let u := d p q
  let v := d p m + d m q
  have hu : 0 ≤ u := dist_nonneg
  have hv : 0 ≤ v := add_nonneg dist_nonneg dist_nonneg
  have hu' : u < 81/100 := direct_lt
  have hd : 73/100000 < cosh v - cosh u := by
    rw [show cosh u = 193/144 from direct_cosh]
    linarith only [show 193/144 + 73/100000 < cosh v from detour_cosh.1]
  have huv : u < v := by
    apply (Real.cosh_strictMonoOn.lt_iff_lt hu hv).mp
    linarith
  have hv' : sinh v < 9/10 := by
    apply (sq_lt_sq₀ (sinh_nonneg_iff.mpr hv) (by norm_num : (0:ℝ) ≤ 9/10)).mp
    rw [sinh_sq]
    have hc : cosh v < 1342/1000 := detour_cosh.2
    nlinarith [Real.cosh_pos v]
  obtain ⟨c, hc, hs⟩ := exists_hasDerivAt_eq_slope cosh sinh huv
    Real.continuous_cosh.continuousOn (fun x _ => Real.hasDerivAt_cosh x)
  have hdiff := (div_lt_iff₀ (sub_pos.mpr huv)).mp
    (hs ▸ (Real.sinh_lt_sinh.mpr hc.2).trans hv' : (cosh v - cosh u)/(v-u) < 9/10)
  rw [distance_eq, distance_eq, distance_eq, ← mul_add, mul_left_comm]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  change (1 + 1/1000) * u < v
  linarith

/-- Restrict a scalar Fisher curve to an arbitrary subinterval, then rescale
to the unit interval used in the path-length infimum. -/
private theorem segment (C : Curve) {a b : Point} {u v : ℝ} (huv : u ≤ v)
    (h₁ : C.x u = a.x) (h₂ : C.y u = a.sd) (h₃ : C.x v = b.x) (h₄ : C.y v = b.sd) :
    distance a b ≤ ∫ t in u..v, C.speed t := by
  let f : ℝ → ℝ := fun t => (v-u)*t + u
  have hf : ContDiff ℝ 1 f := by unfold f; fun_prop
  let B : Curve := ⟨C.x ∘ f, C.y ∘ f, C.hx.comp hf, C.hy.comp hf,
    fun t => C.positive (f t)⟩
  have hj : B.joins a b := by
    simpa [Curve.joins, B, f] using And.intro h₁ ⟨h₂, h₃, h₄⟩
  have hs : B.speed = fun t => (v-u) * C.speed (f t) := by
    funext t
    have ht : HasDerivAt f (v-u) t := by
      simpa [f] using (((hasDerivAt_id' t).const_mul (v-u)).add_const u)
    have hx := (((C.hx.differentiable (by simp)) (f t)).hasDerivAt.comp t ht).deriv
    have hy := (((C.hy.differentiable (by simp)) (f t)).hasDerivAt.comp t ht).deriv
    simp only [Curve.speed, B, hx, hy, Function.comp_apply]
    rw [mul_pow, mul_pow, ← add_mul, Real.sqrt_mul' _ (sq_nonneg (v-u)),
      Real.sqrt_sq (sub_nonneg.mpr huv)]
    ring
  have hlen : B.length = ∫ t in u..v, C.speed t := by
    rw [Curve.length, hs, intervalIntegral.integral_const_mul]
    simpa only [smul_eq_mul, mul_zero, zero_add, mul_one, sub_add_cancel, f] using
      (intervalIntegral.smul_integral_comp_mul_add (a := 0) (b := 1) C.speed (v-u) u)
  exact ((geodesic_minimizes a b).2.2.2 B hj).trans_eq hlen

/-- No change of speed can make a path through the projected point minimizing. -/
theorem path_gap (C : Curve) (hj : C.joins p q) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hx : C.x t = m.x) (hy : C.y t = m.sd) :
    (1 + 1/1000) * distance p q < C.length := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hj
  have hs : Continuous C.speed := continuous_const.mul
    (((C.hx.continuous_deriv_one.pow 2).add (C.hy.continuous_deriv_one.pow 2)).sqrt.div
      C.hy.continuous fun t => (C.positive t).ne')
  have h := add_le_add (segment C ht.1 h₁ h₂ hx hy) (segment C ht.2 hx hy h₃ h₄)
  rw [intervalIntegral.integral_add_adjacent_intervals
    (hs.intervalIntegrable _ _) (hs.intervalIntegrable _ _)] at h
  exact detour_gap.trans_le h

/-- A finite sum of leaf estimates, allowing any intermediate points. -/
inductive Subdivision : Point → Point → ℝ → Prop
  | leaf (a b : Point) : Subdivision a b (√(jeffreys a b))
  | split {a b c : Point} {x y : ℝ} :
      Subdivision a b x → Subdivision b c y → Subdivision a c (x+y)

theorem Subdivision.lower {a b : Point} {x : ℝ} (h : Subdivision a b x) :
    distance a b ≤ x := by
  induction h with
  | leaf a b => exact jeffreys_bound a b
  | split _ _ ih₁ ih₂ => exact (triangle _ _ _).trans (add_le_add ih₁ ih₂)

/-- Every finite output either stops immediately or retains the first cut.
No assumptions are made on how the later points or stopping tests are chosen. -/
def Output (s : ℝ) : Prop :=
  s = √(jeffreys p q) ∨
  ∃ (r : Point) (x y : ℝ), project (CFC.sqrt (embed q)) = (r.mean, r.sd^2) ∧
    Subdivision p r x ∧ Subdivision r q y ∧ s = x+y

theorem subdivision_gap {s : ℝ} (h : Output s) :
    (1 + 1/1000) * distance p q < s := by
  rcases h with rfl | ⟨r, x, y, hr, hx, hy, rfl⟩
  · have hu := direct_lt
    have hu₀ : 0 ≤ d p q := dist_nonneg
    have hub : √(2:ℝ) < 10/7 := by
      rw [Real.sqrt_lt (by norm_num) (by norm_num)]
      norm_num
    have hj : jeffreys p q = (7/6:ℝ)^2 := by norm_num [jeffreys, p, q]
    rw [hj, Real.sqrt_sq (by norm_num), distance_eq]
    nlinarith [mul_le_mul_of_nonneg_right hub.le hu₀]
  · have he := Prod.mk.inj (hr.symm.trans midpoint_off_arc.2.1)
    have hsd := (sq_eq_sq₀ r.positive.le m.positive.le).mp he.2
    have hm : r = m := by
      have hmean := he.1
      cases r
      simp_all only [m]
    subst r
    exact detour_gap.trans_le (add_le_add hx.lower hy.lower)

end
end GaussianEndpoint.Nielsen
