import GaussianEndpoint.DifferentialSubfield
import GaussianEndpoint.SpectralCover

/-! First-stage reduction for finite towers of differential intermediate fields. -/

namespace GaussianEndpoint

open IntermediateField
open scoped Differential IntermediateField

noncomputable section

variable {B H : Type*} [Field B] [Field H] [Algebra B H] [Differential H]

/-- Ordinary transcendence degree of a tower step, with its algebra structure
given by inclusion in the common overfield. -/
def RankOneStep {F G : IntermediateField B H} (inc : F ≤ G) : Prop :=
  letI := (IntermediateField.inclusion inc).toRingHom.toAlgebra
  Algebra.trdeg F G ≤ 1

/-- Finite towers starting at the parameter field B. Every step is closed
under the ambient derivative and has ordinary transcendence degree at most one. -/
inductive RankOneTower : IntermediateField B H → Prop
  | base : RankOneTower ⊥
  | step {F G : IntermediateField B H} (previous : RankOneTower F) (inc : F ≤ G)
      (closed : DifferentiallyClosed G) (degree : RankOneStep inc) : RankOneTower G

omit [Differential H] in
/-- Both reciprocal spectral arguments are algebraic in the fiber coordinate.
Each is obtained from the root of a monic quadratic by another monic quadratic. -/
theorem spectral_arguments_algebraic_over_parameter
    (s₀ s₂ p₀ p₁ p₂ : B) (w X Y : H) (nX : X ≠ 0) (nY : Y ≠ 0)
    (hs : (X+X⁻¹)+(Y+Y⁻¹) = algebraMap B H s₀ + algebraMap B H s₂*w^2)
    (hp : (X+X⁻¹)*(Y+Y⁻¹) =
      algebraMap B H p₀ + algebraMap B H p₁*w + algebraMap B H p₂*w^2) :
    IsAlgebraic B⟮w⟯ X ∧ IsAlgebraic B⟮w⟯ Y := by
  let L := B⟮w⟯
  let t := AdjoinSimple.gen B w
  let s := algebraMap B L s₀ + algebraMap B L s₂*t^2
  let p := algebraMap B L p₀ + algebraMap B L p₁*t + algebraMap B L p₂*t^2
  have root (u v : H) (nu : u ≠ 0) (hs' : (u+u⁻¹)+v = (s : H)) (hp' : (u+u⁻¹)*v = (p : H)) :
      IsAlgebraic L u := by
    let z := u+u⁻¹
    let f : Polynomial L := Polynomial.X^2 - Polynomial.C s*Polynomial.X + Polynomial.C p
    have hzf : IsIntegral L z := by
      refine ⟨f, ?_, ?_⟩
      · dsimp [f]; monicity!
      · change Polynomial.aeval z f = 0
        simp only [f, map_add, map_sub, map_pow, Polynomial.aeval_X, map_mul, Polynomial.aeval_C]
        change z^2 - (s:H)*z + (p:H) = 0
        rw [← hs', ← hp']
        dsimp [z]
        ring
    let A := algebraicClosure L H
    let z' : A := ⟨z, mem_algebraicClosure_iff'.2 hzf⟩
    have hu : IsIntegral A u := by
      refine ⟨Polynomial.X^2 - Polynomial.C z' * Polynomial.X + 1, ?_, ?_⟩
      · monicity!
      · change Polynomial.aeval u (Polynomial.X^2 - Polynomial.C z' * Polynomial.X + 1 : Polynomial A) = 0
        simp only [map_add, map_sub, map_mul, map_pow, map_one, Polynomial.aeval_X, Polynomial.aeval_C]
        change u^2 - (u+u⁻¹)*u + 1 = 0
        field_simp
        ring
    exact (isIntegral_trans (R := L) u hu).isAlgebraic
  exact ⟨root X _ nX hs hp, root Y _ nY ((add_comm _ _).trans hs) ((mul_comm _ _).trans hp)⟩

theorem RankOneTower.closed [Differential B] [DifferentialAlgebra B H] {F : IntermediateField B H}
    (tower : RankOneTower F) : DifferentiallyClosed F := by
  cases tower with
  | base =>
    intro x hx
    obtain ⟨b, rfl⟩ := IntermediateField.mem_bot.1 hx
    simpa only [deriv_algebraMap] using (⊥ : IntermediateField B H).algebraMap_mem b′
  | step _ _ h _ => exact h

/-- Spectral data of a differential branch in H. The total logarithms and
their ratio are ambient field elements, and the coefficients lie in B. -/
structure SpectralLogData (B H : Type*) [Field B] [Field H] [Algebra B H] [Differential H] where
  s₀ : B
  s₂ : B
  p₀ : B
  p₁ : B
  p₂ : B
  w : H
  X : H
  Y : H
  R : H
  lX : H
  lY : H
  s₂_ne : s₂ ≠ 0
  p₁_ne : p₁ ≠ 0
  p₂_ne : p₂ ≠ 0
  X_ne : X ≠ 0
  Y_ne : Y ≠ 0
  sum_eq : (X+X⁻¹)+(Y+Y⁻¹) = algebraMap B H s₀ + algebraMap B H s₂*w^2
  product_eq : (X+X⁻¹)*(Y+Y⁻¹) =
    algebraMap B H p₀ + algebraMap B H p₁*w + algebraMap B H p₂*w^2
  R_algebraic : IsAlgebraic B⟮w⟯ R
  varying : R′ ≠ 0
  stationary : lX = R*lY
  logX_deriv : lX′ = X′ / X
  logY_deriv : lY′ = Y′ / Y

theorem SpectralLogData.X_algebraic (d : SpectralLogData B H) : IsAlgebraic B⟮d.w⟯ d.X :=
  (spectral_arguments_algebraic_over_parameter _ _ _ _ _ _ _ _ d.X_ne d.Y_ne
    d.sum_eq d.product_eq).1

theorem SpectralLogData.Y_algebraic (d : SpectralLogData B H) : IsAlgebraic B⟮d.w⟯ d.Y :=
  (spectral_arguments_algebraic_over_parameter _ _ _ _ _ _ _ _ d.X_ne d.Y_ne
    d.sum_eq d.product_eq).2

/-- The varying stationary ratio recovers the second logarithm in any
differential field containing the ratio and both spectral arguments. -/
theorem SpectralLogData.recover_logY (d : SpectralLogData B H) :
    d.lY = (d.X′ / d.X - d.R * (d.Y′ / d.Y)) / d.R′ := by
  have h := congrArg (fun x : H => x′) d.stationary
  simp only [d.logX_deriv, Derivation.leibniz, smul_eq_mul, d.logY_deriv] at h
  apply (eq_div_iff d.varying).2
  linear_combination -h

variable [CharZero B] [Differential.ContainConstants B H]

/-- A step of ordinary transcendence degree at most one cannot be the first
place in the tower at which the fiber parameter becomes algebraic. -/
theorem SpectralLogData.transcendental_step (d : SpectralLogData B H) {F G : IntermediateField B H}
    (inc : F ≤ G) (hF : DifferentiallyClosed F) (hG : DifferentiallyClosed G)
    (degree : RankOneStep inc) (hwF : Transcendental F d.w) : Transcendental G d.w := by
  intro hwG
  let := (IntermediateField.inclusion inc).toRingHom.toAlgebra
  let A := algebraicClosure G H
  let A₀ := A.restrictScalars B
  have incl : F ≤ A₀ := fun x hx => A.algebraMap_mem (⟨x,inc hx⟩ : G)
  let : Algebra F A := (IntermediateField.inclusion incl).toRingHom.toAlgebra
  let : IsScalarTower F G A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : IsScalarTower F A H := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap B F).injective
  have hA := differentiallyClosed_algebraicClosure G hG
  let := restrictedDifferential F hF
  let : Differential A := restrictedDifferential A₀ hA
  let : DifferentialAlgebra F A := ⟨fun _ => Subtype.ext rfl⟩
  let : Differential.ContainConstants F A := ⟨fun {x} hx => by
    have hd : (x : H)′ = 0 := congrArg Subtype.val hx
    obtain ⟨b, hb⟩ := mem_range_of_deriv_eq_zero B hd
    exact ⟨algebraMap B F b, Subtype.ext hb⟩⟩
  have hdeg : Algebra.trdeg F A ≤ 1 := by
    rw [← trdeg_add_eq F G, trdeg_eq_zero_iff.2 (algebraicClosure.isAlgebraic G H), add_zero]
    exact degree
  let w : A := ⟨d.w, mem_algebraicClosure_iff.2 hwG⟩
  let X : A := ⟨d.X, mem_algebraicClosure_iff.2 (isAlgebraic_over_stage G hwG d.X_algebraic)⟩
  let Y : A := ⟨d.Y, mem_algebraicClosure_iff.2 (isAlgebraic_over_stage G hwG d.Y_algebraic)⟩
  have Rm : d.R ∈ A := mem_algebraicClosure_iff.2 (isAlgebraic_over_stage G hwG d.R_algebraic)
  have ym : d.lY ∈ A := by
    rw [d.recover_logY]
    exact div_mem (sub_mem (div_mem (hA _ X.property) X.property)
      (mul_mem Rm (div_mem (hA _ Y.property) Y.property))) (hA _ Rm)
  have xm : d.lX ∈ A := d.stationary ▸ mul_mem Rm ym
  have hwt : Transcendental F w := (transcendental_algebraMap_iff (algebraMap A H).injective).1 hwF
  apply no_two_spectral_logs_in_rank_one
    (algebraMap B F d.s₀) (algebraMap B F d.s₂) (algebraMap B F d.p₀)
    (algebraMap B F d.p₁) (algebraMap B F d.p₂) w X Y
    ((map_ne_zero _).2 d.s₂_ne) ((map_ne_zero _).2 d.p₁_ne) ((map_ne_zero _).2 d.p₂_ne)
    hwt (fun h => d.X_ne (congrArg Subtype.val h)) (fun h => d.Y_ne (congrArg Subtype.val h))
    (Subtype.ext d.sum_eq) (Subtype.ext d.product_eq) hdeg
  exact ⟨⟨d.lX,xm⟩, ⟨d.lY,ym⟩, Subtype.ext d.logX_deriv, Subtype.ext d.logY_deriv⟩

/-- If the endpoint parameter is transcendental over the initial field, it
remains transcendental after every finite tower of rank-one differential
extensions in the ambient field. -/
theorem transcendental_over_rank_one_tower [Differential B] [DifferentialAlgebra B H]
    (d : SpectralLogData B H) (base : Transcendental B d.w) {F : IntermediateField B H}
    (tower : RankOneTower F) : Transcendental F d.w := by
  induction tower with
  | base =>
    intro h
    exact base (isIntegral_trans (R := B) d.w h.isIntegral).isAlgebraic
  | step previous inc closed degree ih =>
    exact d.transcendental_step inc previous.closed closed degree ih

end
end GaussianEndpoint
