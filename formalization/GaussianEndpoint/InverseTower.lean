import GaussianEndpoint.InverseStep
import GaussianEndpoint.Tower
import GaussianEndpoint.SlopeField
import GaussianEndpoint.TowerBaseChange

/-! Realizing an inverse-primitive stage in a common differential overfield
and restricting its spectral logarithms to a relative algebraic closure. -/

namespace GaussianEndpoint

open Polynomial IntermediateField
open scoped Differential IntermediateField

noncomputable section

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- Algebraicity over a field of generators is unchanged by a simultaneous
embedding of the ambient field and all the generators. -/
theorem algebraic_over_image_adjoin_iff {N : Type*} [Field N] [Algebra k N]
    (j : K →ₐ[k] N) (s : Set K) (x : K) :
    IsAlgebraic (adjoin k (j '' s)) (j x) ↔ IsAlgebraic (adjoin k s) x := by
  rw [← IntermediateField.adjoin_map]
  exact isAlgebraic_ringHom_iff_of_comp_eq ((adjoin k s).equivMap j) j j.injective rfl

/-- The defining system makes k(T,H) stable under the total derivative. -/
theorem inverse_field_closed [Differential k] [Differential K] [DifferentialAlgebra k K]
    (T H : K) (b : k) (p : k[X]) (hT : T′ = algebraMap k K b * H)
    (hH : H′ = algebraMap k K b * H^2 * aeval T p.derivative) : DifferentiallyClosed k⟮T,H⟯ := by
  let G := k⟮T,H⟯
  have tm : T ∈ G := subset_adjoin _ _ (by simp)
  have hm : H ∈ G := subset_adjoin _ _ (by simp)
  have ev (q : k[X]) : aeval T q ∈ G := by
    induction q using Polynomial.induction_on' with
    | add f g hf hg => simpa using G.add_mem hf hg
    | monomial n a => simpa [aeval_monomial] using G.mul_mem (G.algebraMap_mem a) (pow_mem tm n)
  intro x hx
  induction hx using adjoin_induction with
  | mem y hy =>
    rcases hy with rfl | rfl
    · rw [hT]; exact mul_mem (G.algebraMap_mem _) hm
    · rw [hH]; exact mul_mem (mul_mem (G.algebraMap_mem _) (pow_mem hm _)) (ev _)
  | algebraMap a => rw [deriv_algebraMap]; exact G.algebraMap_mem _
  | add x y _ _ dx dy => rw [map_add]; exact add_mem dx dy
  | inv x hx dx => rw [Derivation.leibniz_inv,smul_eq_mul]; exact mul_mem (neg_mem (pow_mem (inv_mem hx) 2)) dx
  | mul x y hx hy dx dy =>
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]; exact add_mem (mul_mem hx dy) (mul_mem hy dx)

variable [Differential K]

/-- Extending the coefficient field inside the ambient field preserves all
spectral identities, including the polynomial relation for the stationary ratio. -/
def SpectralLogData.extendBase (d : SpectralLogData k K) (F : IntermediateField k K) :
    SpectralLogData F K where
  s₀ := algebraMap k F d.s₀
  s₂ := algebraMap k F d.s₂
  p₀ := algebraMap k F d.p₀
  p₁ := algebraMap k F d.p₁
  p₂ := algebraMap k F d.p₂
  w := d.w
  X := d.X
  Y := d.Y
  R := d.R
  lX := d.lX
  lY := d.lY
  s₂_ne := (_root_.map_ne_zero _).mpr d.s₂_ne
  p₁_ne := (_root_.map_ne_zero _).mpr d.p₁_ne
  p₂_ne := (_root_.map_ne_zero _).mpr d.p₂_ne
  X_ne := d.X_ne
  Y_ne := d.Y_ne
  sum_eq := d.sum_eq
  product_eq := d.product_eq
  R_algebraic := by
    let G := (F⟮d.w⟯).restrictScalars k
    have incl : k⟮d.w⟯ ≤ G := adjoin_simple_le_iff.mpr (mem_adjoin_simple_self F d.w)
    let := (inclusion incl).toRingHom.toAlgebra
    let : IsScalarTower k⟮d.w⟯ G K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    exact d.R_algebraic.extendScalars (S := G) (algebraMap k⟮d.w⟯ G).injective
  varying := d.varying
  stationary := d.stationary
  logX_deriv := d.logX_deriv
  logY_deriv := d.logY_deriv

/-- A differential subfield containing the fiber parameter algebraically
contains both logarithms in its relative algebraic closure. -/
theorem SpectralLogData.logs_algebraic [CharZero k] (d : SpectralLogData k K)
    (F : IntermediateField k K) (hF : DifferentiallyClosed F) (hw : IsAlgebraic F d.w) :
    IsAlgebraic F d.lX ∧ IsAlgebraic F d.lY := by
  let A := algebraicClosure F K
  have hA := differentiallyClosed_algebraicClosure F hF
  have xm : d.X ∈ A := mem_algebraicClosure_iff.mpr (isAlgebraic_over_stage F hw d.X_algebraic)
  have ym : d.Y ∈ A := mem_algebraicClosure_iff.mpr (isAlgebraic_over_stage F hw d.Y_algebraic)
  have rm : d.R ∈ A := mem_algebraicClosure_iff.mpr (isAlgebraic_over_stage F hw d.R_algebraic)
  have ly : d.lY ∈ A := by
    rw [d.recover_logY]
    exact div_mem (sub_mem (div_mem (hA _ xm) xm) (mul_mem rm (div_mem (hA _ ym) ym))) (hA _ rm)
  exact ⟨mem_algebraicClosure_iff.mp (d.stationary ▸ A.mul_mem rm ly),mem_algebraicClosure_iff.mp ly⟩

/-- Restrict spectral data to any differential subfield which contains all
six branch coordinates and both logarithms. -/
def SpectralLogData.onSubfield (d : SpectralLogData k K) (N : IntermediateField k K)
    (hN : DifferentiallyClosed N) (hw : d.w ∈ N) (hX : d.X ∈ N) (hY : d.Y ∈ N)
    (hR : d.R ∈ N) (hL : d.lX ∈ N) (hM : d.lY ∈ N) :
    letI := restrictedDifferential N hN
    SpectralLogData k N := by
  let := restrictedDifferential N hN
  let w : N := ⟨_,hw⟩
  let r : N := ⟨_,hR⟩
  refine {
    s₀ := d.s₀, s₂ := d.s₂, p₀ := d.p₀, p₁ := d.p₁, p₂ := d.p₂,
    w := w, X := ⟨_,hX⟩, Y := ⟨_,hY⟩, R := r, lX := ⟨_,hL⟩, lY := ⟨_,hM⟩,
    s₂_ne := d.s₂_ne, p₁_ne := d.p₁_ne, p₂_ne := d.p₂_ne,
    X_ne := fun h ↦ d.X_ne (congrArg Subtype.val h), Y_ne := fun h ↦ d.Y_ne (congrArg Subtype.val h),
    sum_eq := Subtype.ext d.sum_eq, product_eq := Subtype.ext d.product_eq,
    R_algebraic := ?_, varying := fun h ↦ d.varying (congrArg Subtype.val h),
    stationary := Subtype.ext d.stationary, logX_deriv := Subtype.ext d.logX_deriv,
    logY_deriv := Subtype.ext d.logY_deriv }
  apply (algebraic_over_image_adjoin_iff N.val {w} r).mp
  rw [Set.image_singleton]
  exact d.R_algebraic

/-- The fiber parameter stays transcendental after a nonlinear inverse
primitive is adjoined to a differential field. The spectral data and the
slope are restricted to the relative algebraic closure of the putative stage. -/
theorem SpectralLogData.transcendental_inverse [CharZero k] [Differential k]
    [DifferentialAlgebra k K] [Differential.ContainConstants k K] (d : SpectralLogData k K)
    (hw : Transcendental k d.w) (hr : IsAlgebraic k⟮d.R⟯ d.w)
    (T H : K) (p : k[X]) (b : k) (hp : 2 ≤ p.natDegree) (hc : Differential.mapCoeffs p=0)
    (hn : H ≠ 0) (hb : b ≠ 0) (hT : T′ = algebraMap k K b * H)
    (hH : H′ = algebraMap k K b * H^2 * aeval T p.derivative)
    :
    Transcendental k⟮T,H⟯ d.w := by
  classical
  intro h
  let G := k⟮T,H⟯
  let N := (algebraicClosure G K).restrictScalars k
  have hG := inverse_field_closed T H b p hT hH
  have hN : DifferentiallyClosed N := differentiallyClosed_algebraicClosure G hG
  let := restrictedDifferential N hN
  let : DifferentialAlgebra k N := ⟨fun a ↦ Subtype.ext (deriv_algebraMap a)⟩
  let : Differential.ContainConstants k N := ⟨fun {z} hz ↦ by
    obtain ⟨a,ha⟩ := mem_range_of_deriv_eq_zero k (show (z:K)′=0 from congrArg Subtype.val hz)
    exact ⟨a,Subtype.ext ha⟩⟩
  have wm : d.w ∈ N := mem_algebraicClosure_iff.mpr h
  have xm : d.X ∈ N := mem_algebraicClosure_iff.mpr (isAlgebraic_over_stage G h d.X_algebraic)
  have ym : d.Y ∈ N := mem_algebraicClosure_iff.mpr (isAlgebraic_over_stage G h d.Y_algebraic)
  have rm : d.R ∈ N := mem_algebraicClosure_iff.mpr (isAlgebraic_over_stage G h d.R_algebraic)
  obtain ⟨al,am⟩ := d.logs_algebraic G hG h
  let d₀ := d.onSubfield N hN wm xm ym rm (mem_algebraicClosure_iff.mpr al) (mem_algebraicClosure_iff.mpr am)
  have wt : Transcendental k d₀.w := (transcendental_algebraMap_iff (algebraMap N K).injective).mp hw
  have wr : IsAlgebraic k⟮d₀.R⟯ d₀.w := by
    apply (algebraic_over_image_adjoin_iff N.val {d₀.R} d₀.w).mp
    rw [Set.image_singleton]
    exact hr
  have liftgen (x : K) (hx : x ∈ G) : x ∈ N := (algebraicClosure G K).algebraMap_mem (⟨x,hx⟩ : G)
  let t : N := ⟨T,liftgen T (subset_adjoin _ _ (by simp))⟩
  let u : N := ⟨H,liftgen H (subset_adjoin _ _ (by simp))⟩
  have gen (z : N) : IsAlgebraic k⟮t,u⟯ z := by
    apply (algebraic_over_image_adjoin_iff N.val {t,u} z).mp
    rw [Set.image_insert_eq,Set.image_singleton]
    exact mem_algebraicClosure_iff.mp z.property
  have ty : Transcendental k (d₀.Y + d₀.Y⁻¹) := by
    apply spectralRoot_transcendental d₀.s₀ d₀.s₂ d₀.p₀ d₀.p₁ d₀.p₂ d₀.w _ d₀.p₁_ne wt
    rw [← d₀.sum_eq, ← d₀.product_eq]; ring
  have slope := SlopeField.slope_mem d₀.w d₀.X d₀.Y d₀.R d₀.lX d₀.lY d₀.stationary
    d₀.logX_deriv d₀.logY_deriv d₀.X_algebraic d₀.Y_algebraic d₀.R_algebraic wr
    (reciprocalArgument_transcendental _ ty)
  apply InverseStep.no_inverse_stage d₀.s₀ d₀.s₂ d₀.p₀ d₀.p₁ d₀.p₂ d₀.w d₀.X d₀.Y d₀.R
    d₀.lX d₀.lY t u p b d₀.s₂_ne d₀.p₁_ne d₀.p₂_ne wt d₀.X_ne d₀.Y_ne d₀.sum_eq
    d₀.product_eq d₀.X_algebraic d₀.Y_algebraic d₀.R_algebraic d₀.stationary d₀.logX_deriv
    d₀.logY_deriv gen hp hc (fun h ↦ hn (congrArg Subtype.val h)) hb (Subtype.ext hT) _ slope
  apply Subtype.ext
  change H′ = algebraMap k K b * H^2 * N.val (aeval t p.derivative)
  rw [← Polynomial.aeval_algHom_apply]
  exact hH

/-- Finite towers allowing ordinary differential steps of transcendence
degree at most one and inverse primitives of nonlinear constant-coefficient
polynomials. The inverse constructor records the two first-order equations. -/
inductive RankOneInverseTower : IntermediateField k K → Prop
  | base : RankOneInverseTower ⊥
  | rankOne {F G : IntermediateField k K} (previous : RankOneInverseTower F) (inc : F ≤ G)
      (closed : DifferentiallyClosed G) (degree : RankOneStep inc) : RankOneInverseTower G
  | inverse {F : IntermediateField k K} (previous : RankOneInverseTower F)
      (closed : DifferentiallyClosed F) (T H : K) (p : F[X]) (b : F)
      (degree : 2 ≤ p.natDegree)
      (constant : letI := restrictedDifferential F closed; Differential.mapCoeffs p = 0)
      (hH : H ≠ 0) (hb : b ≠ 0) (dT : T′ = algebraMap F K b * H)
      (dH : H′ = algebraMap F K b * H^2 * aeval T p.derivative) :
      RankOneInverseTower (F⟮T,H⟯.restrictScalars k)

theorem RankOneInverseTower.closed [Differential k] [DifferentialAlgebra k K]
    {F : IntermediateField k K} (tower : RankOneInverseTower F) : DifferentiallyClosed F := by
  cases tower with
  | base => exact RankOneTower.closed RankOneTower.base
  | rankOne _ _ closed _ => exact closed
  | @inverse F _ hF T H p b _ _ _ _ dT dH =>
    let := restrictedDifferential F hF
    let : DifferentialAlgebra F K := restrictedDifferential_algebra F hF
    exact fun x hx ↦ inverse_field_closed T H b p dT dH x hx

/-- Every rank-one tower embeds into the mixed tower. -/
theorem RankOneTower.withInverse {F : IntermediateField k K} (tower : RankOneTower F) :
    RankOneInverseTower F := by
  induction tower with
  | base => exact .base
  | step _ inc hc degree ih => exact .rankOne ih inc hc degree

/-- Transport recovery of the fiber parameter from its stationary ratio
under extension of coefficients. -/
theorem SpectralLogData.ratio_recovery_over (d : SpectralLogData k K) (F : IntermediateField k K)
    (h : IsAlgebraic k⟮d.R⟯ d.w) : IsAlgebraic F⟮d.R⟯ d.w := by
  let G := F⟮d.R⟯.restrictScalars k
  have incl : k⟮d.R⟯ ≤ G := adjoin_simple_le_iff.mpr (mem_adjoin_simple_self F d.R)
  let := (inclusion incl).toRingHom.toAlgebra
  let : IsScalarTower k⟮d.R⟯ G K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact h.extendScalars (S := G) (algebraMap k⟮d.R⟯ G).injective

/-- The obstruction for every finite tower mixing arbitrary rank-one
differential steps with inverse primitives of nonlinear polynomials. -/
theorem transcendental_over_rank_one_inverse_tower [CharZero k] [Differential k] [DifferentialAlgebra k K]
    [Differential.ContainConstants k K] (d : SpectralLogData k K) (hw : Transcendental k d.w)
    (hr : IsAlgebraic k⟮d.R⟯ d.w) {F : IntermediateField k K} (tower : RankOneInverseTower F) :
    Transcendental F d.w := by
  induction tower with
  | base =>
    intro h
    exact hw (isIntegral_trans (R := k) d.w h.isIntegral).isAlgebraic
  | rankOne previous inc closed degree ih =>
    exact d.transcendental_step inc previous.closed closed degree ih
  | @inverse F previous hF T H p b hp hc hH hb ht dh ih =>
    let := restrictedDifferential F hF
    let : DifferentialAlgebra F K := restrictedDifferential_algebra F hF
    let : Differential.ContainConstants F K := ⟨fun {x} hx ↦ by
      obtain ⟨a,ha⟩ := mem_range_of_deriv_eq_zero k hx
      exact ⟨algebraMap k F a,ha⟩⟩
    exact (d.extendBase F).transcendental_inverse ih (d.ratio_recovery_over F hr) T H p b hp hc hH hb ht dh

omit [Differential K] in
private theorem algebraic_between {F J N : IntermediateField k K}
    (fj : F ≤ J) (jn : J ≤ N) (halg : ∀ x ∈ N, IsAlgebraic F x) : RankOneStep jn := by
  let := (inclusion fj).toRingHom.toAlgebra
  let := (inclusion jn).toRingHom.toAlgebra
  let := (inclusion (fj.trans jn)).toRingHom.toAlgebra
  let : IsScalarTower F J N := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let : IsScalarTower F N K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let : Algebra.IsAlgebraic F N := ⟨fun x ↦
    (isAlgebraic_algebraMap_iff (algebraMap N K).injective).1 (halg x x.property)⟩
  let : Algebra.IsAlgebraic J N := Algebra.IsAlgebraic.extendScalars (algebraMap F J).injective
  change Algebra.trdeg J N ≤ 1
  rw [trdeg_eq_zero_iff.mpr (inferInstance : Algebra.IsAlgebraic J N)]
  exact zero_le

/-- Enlarging the initial coefficient field algebraically preserves a mixed
tower after taking relative algebraic closures of its stages. At an inverse
step we first adjoin the same two generators over the enlarged field, then
take the remaining algebraic extension. -/
theorem RankOneInverseTower.closedStage [CharZero k] {Z : IntermediateField k K}
    (tower : RankOneInverseTower Z) : RankOneInverseTower (GaussianEndpoint.closedStage Z) := by
  classical
  induction tower with
  | base => exact (RankOneTower.closedStage (RankOneTower.base (B := k) (H := K))).withInverse
  | @rankOne F G _ inc closed degree ih =>
    have hc : DifferentiallyClosed (GaussianEndpoint.closedStage G) :=
      fun x hx ↦ differentiallyClosed_algebraicClosure G closed x hx
    exact .rankOne ih (closedStage_mono inc) hc (closedStage_degree inc degree)
  | @inverse F _ hF t u p b hp hc hu hb hT hH ih =>
    let C := algebraicClosure k K
    let F' := GaussianEndpoint.closedStage F
    let G := (F⟮t,u⟯).restrictScalars k
    let G' := GaussianEndpoint.closedStage G
    let J := (F'⟮t,u⟯).restrictScalars C
    have hF' : DifferentiallyClosed F' := fun x hx ↦ differentiallyClosed_algebraicClosure F hF x hx
    let := restrictedDifferential F hF
    let : DifferentialAlgebra F K := restrictedDifferential_algebra _ _
    let := restrictedDifferential F' hF'
    let : DifferentialAlgebra F' K := restrictedDifferential_algebra _ _
    let emb : F →+* F' := algebraMap F (algebraicClosure F K)
    let q := p.map emb
    have qd : aeval t q.derivative = aeval t p.derivative := by
      rw [show q.derivative = p.derivative.map emb from Polynomial.derivative_map ..]
      exact aeval_map_algebraMap (algebraicClosure F K) t _
    have qc : Differential.mapCoeffs q = 0 := by
      apply AddMonoidAlgebra.ext
      ext n : 1
      rw [Differential.coeff_mapCoeffs,Polynomial.coeff_zero]
      rw [show q.coeff n = emb (p.coeff n) from Polynomial.coeff_map ..]
      apply Subtype.ext
      have he := congrArg (fun f : F[X] ↦ f.coeff n) hc
      rw [Differential.coeff_mapCoeffs,Polynomial.coeff_zero] at he
      exact congrArg (fun y : F ↦ (y:K)) he
    have jstep : RankOneInverseTower J := .inverse ih hF' t u q (emb b)
      (by simpa [q] using hp) qc hu ((_root_.map_ne_zero emb).mpr hb) hT (qd ▸ hH)
    have fG : F ≤ G := fun x hx ↦ F⟮t,u⟯.algebraMap_mem (⟨x,hx⟩ : F)
    have fG' : F' ≤ G' := closedStage_mono fG
    have iG (x : K) (hx : x ∈ G) : x ∈ G' := (algebraicClosure G K).algebraMap_mem (⟨x,hx⟩ : G)
    have inc : J ≤ G' := by
      let target : IntermediateField F' K := IntermediateField.extendScalars fG'
      change F'⟮t,u⟯ ≤ target
      apply adjoin_le_iff.mpr
      rintro _ (rfl|rfl) <;> apply iG <;> exact subset_adjoin _ _ (by simp)
    have hG : DifferentiallyClosed G := fun x hx ↦ inverse_field_closed t u b p hT hH x hx
    have hG' : DifferentiallyClosed G' := fun x hx ↦ differentiallyClosed_algebraicClosure G hG x hx
    apply RankOneInverseTower.rankOne jstep inc hG'
    let J₀ := J.restrictScalars k
    have fJ : F ≤ J₀ := fun x hx ↦ F'⟮t,u⟯.algebraMap_mem (emb (⟨x,hx⟩ : F))
    have gj : G ≤ J₀ := by
      let target : IntermediateField F K := IntermediateField.extendScalars fJ
      change F⟮t,u⟯ ≤ target
      apply adjoin_le_iff.mpr
      rintro _ (rfl|rfl) <;> exact subset_adjoin F' _ (by simp)
    exact algebraic_between gj (show J₀ ≤ G'.restrictScalars k from inc) fun _ hx ↦
      mem_algebraicClosure_iff.mp hx

end

end GaussianEndpoint
