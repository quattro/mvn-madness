import GaussianEndpoint.CopyDescent

/-! Strong normality enters through the compositum with constants of two
differential copies. A transcendence basis makes the second copy independent
of the entire original algebraic cover. -/
namespace GaussianEndpoint.FieldCopies

open IntermediateField
open scoped Differential IntermediateField

universe u

variable {k F : Type u} [Field k] [Field F] [Algebra k F]
  [Differential k] [Differential F] [DifferentialAlgebra k F]

/-- The containment part of the definition of strong normality.
Interchanging the embeddings gives equality after adjoining constants. -/
def ConstantCompositum (k F : Type u) [Field k] [Field F] [Algebra k F]
    [Differential F] : Prop :=
  ∀ (U : Type u) [Field U] [Algebra k U] [Differential U] [IsAlgClosed U]
    (σ j : F →ₐ[k] U), (∀ x, (σ x)′ = σ x′) → (∀ x, (j x)′ = j x′) →
    letI := σ.toRingHom.toAlgebra
    ∀ x, j x ∈ adjoin F {c : U | c′ = 0}

variable [CharZero k]

/-- The difference of the two derivatives along an embedding is a
derivation. Vanishing on the basis and k forces it to vanish everywhere. -/
private theorem differential_on_basis {U ι : Type*} [Field U] [Algebra k U]
    [Differential U] [DifferentialAlgebra k U]
    (σ : F →ₐ[k] U) {t : ι → F} (ht : IsTranscendenceBasis k t)
    (hs : ∀ j, (σ (t j))′ = σ (t j)′) : ∀ x, (σ x)′ = σ x′ := by
  let := σ.toRingHom.toAlgebra
  let δ : Derivation ℤ F U :=
    { toFun := fun x ↦ (σ x)′ - σ x′
      map_add' := by intros; simp only [map_add]; abel
      map_smul' := by intros; simp [smul_sub]
      map_one_eq_zero' := by simp
      leibniz' := by
        intro a b
        change (σ (a*b))′ - σ (a*b)′ =
          σ a * ((σ b)′ - σ b′) + σ b * ((σ a)′ - σ a′)
        simp only [map_mul, Derivation.leibniz, map_add, smul_eq_mul]
        ring }
  let A := adjoin k (Set.range t)
  have hA (x : F) (hx : x ∈ A) : δ x = 0 := by
    induction hx using adjoin_induction with
    | mem x hx => obtain ⟨j,rfl⟩ := hx; exact sub_eq_zero.mpr (hs j)
    | algebraMap a =>
      change (σ (algebraMap k F a))′ - σ (algebraMap k F a)′ = 0
      rw [σ.commutes, deriv_algebraMap, deriv_algebraMap, σ.commutes, sub_self]
    | add x y _ _ dx dy => rw [map_add,dx,dy,add_zero]
    | inv x _ dx => rw [Derivation.leibniz_inv,dx,smul_zero]
    | mul x y _ _ dx dy => rw [Derivation.leibniz,dx,dy,smul_zero,smul_zero,add_zero]
  let D : Derivation A F U :=
    { toFun := δ
      map_add' := δ.map_add
      map_one_eq_zero' := δ.map_one_eq_zero
      leibniz' := δ.leibniz
      map_smul' := by
        intro a x
        rw [Algebra.smul_def, Derivation.leibniz]
        change (a:F) • δ x + x • δ (a:F) = a • δ x
        rw [hA _ a.property, smul_zero, add_zero]
        rfl }
  intro x
  have sep : IsSeparable A x := PerfectField.separable_of_irreducible
    (minpoly.irreducible (ht.isAlgebraic_field.1 x).isIntegral)
  have root := minpoly.aeval A x
  have hd := D.map_aeval (minpoly A x) x
  rw [root,map_zero] at hd
  apply sub_eq_zero.mp
  exact (smul_eq_zero.mp hd.symm).resolve_left (sep.aeval_derivative_ne_zero root)

variable {K : Type u} [Field K] [Algebra k K] [Algebra F K] [IsScalarTower k F K]
  [Differential K] [DifferentialAlgebra k K] [DifferentialAlgebra F K]
  [Algebra.IsAlgebraic F K]

/-- In an algebraic cover of a field with the strong-normal embedding
property, every logarithmic primitive has derivative algebraic over k. -/
theorem strongly_normal_log_derivative (normal : ConstantCompositum k F)
    (l u : K) (hu : u ≠ 0) (hl : l′ = u′ / u) : IsAlgebraic k l′ := by
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨ι,t,ht⟩ := exists_isTranscendenceBasis' k F
  obtain ⟨U,_,_,_,y,hy,assign⟩ := fresh_family K ι
  let : Algebra k U := ((algebraMap K U).comp (algebraMap k K)).toAlgebra
  let : IsScalarTower k K U := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨σ,hσ⟩ := embed_on_basis ht.1
    (hy.1.restrictScalars (algebraMap k K).injective) ht.isAlgebraic_field
  obtain ⟨_,_,dy⟩ := assign (fun i ↦ σ (t i)′)
  let : DifferentialAlgebra k U := ⟨fun a ↦ by
    change (algebraMap K U (algebraMap k K a))′ = algebraMap K U (algebraMap k K a′)
    rw [deriv_algebraMap,deriv_algebraMap]⟩
  have ds := differential_on_basis σ ht (fun i ↦ by rw [hσ,dy])
  let j := (IsScalarTower.toAlgHom k K U).comp (IsScalarTower.toAlgHom k F K)
  have dj (a : F) : (j a)′ = j a′ := by
    change (algebraMap K U (algebraMap F K a))′ = algebraMap K U (algebraMap F K a′)
    rw [deriv_algebraMap,deriv_algebraMap]
  have incl := normal U σ j ds dj
  let := σ.toRingHom.toAlgebra
  let : IsScalarTower k F U := IsScalarTower.of_algebraMap_eq fun a ↦ (σ.commutes a).symm
  let : DifferentialAlgebra F U := ⟨ds⟩
  let A := adjoin F {c : U | c′ = 0}
  let f : F →+* A := j.toRingHom.codRestrict A.toSubalgebra incl
  have alg (z : K) : IsAlgebraic A (algebraMap K U z) :=
    (Algebra.IsAlgebraic.isAlgebraic (R := F) z).ringHom_of_comp_eq f (algebraMap K U)
      f.injective rfl
  have gen (z : U) : IsAlgebraic A z := by
    let W := algebraicClosure A U
    have h : IsAlgebraic W z := by
      apply algebraic_image (RingHom.id U) W _ _ (hy.isAlgebraic_field.1 z)
      · exact fun a ↦ mem_algebraicClosure_iff.mpr (alg a)
      · rintro _ ⟨i,rfl⟩
        rw [RingHom.id_apply, ← hσ]
        exact W.algebraMap_mem (algebraMap F A (t i))
    exact (isIntegral_trans (R := A) z h.isIntegral).isAlgebraic
  have rel : (algebraMap K U l)′ = (algebraMap K U u)′ / algebraMap K U u := by
    rw [deriv_algebraMap,deriv_algebraMap,hl,map_div₀]
  have result := log_derivative_descent gen _ _ ((map_ne_zero _).mpr hu) rel
  rw [deriv_algebraMap] at result
  have ind : AlgebraicIndependent K (algebraMap F U ∘ t) := by
    rw [show algebraMap F U ∘ t = y from funext hσ]
    exact hy.1
  exact independent_descent ht ind result

/-- A strongly normal stage cannot be the first place where the
stationary parameter becomes algebraic. K is the original algebraic
cover containing the data, with no new constants over k. -/
theorem no_strongly_normal_cover [Differential.ContainConstants k K]
    (normal : ConstantCompositum k F) (d : SpectralLogData k K)
    (hw : Transcendental k d.w) (hr : IsAlgebraic k⟮d.R⟯ d.w) : False :=
  no_algebraic_log_derivatives d hw hr
    (strongly_normal_log_derivative normal _ _ d.X_ne d.logX_deriv)
    (strongly_normal_log_derivative normal _ _ d.Y_ne d.logY_deriv)

/-- Restrict to the relative algebraic closure of the putative stage.
Stationarity puts both logarithms there as soon as w is algebraic. -/
theorem transcendental_strongly_normal [Differential.ContainConstants k K]
    (d : SpectralLogData k K) (hw : Transcendental k d.w) (hr : IsAlgebraic k⟮d.R⟯ d.w)
    (G : IntermediateField k K) (hG : DifferentiallyClosed G)
    (normal : letI := restrictedDifferential G hG; ConstantCompositum k G) :
    Transcendental G d.w := by
  intro h
  let N := (algebraicClosure G K).restrictScalars k
  have hN : DifferentiallyClosed N := differentiallyClosed_algebraicClosure G hG
  let := restrictedDifferential N hN
  let := restrictedDifferential G hG
  let : DifferentialAlgebra k G := ⟨fun a ↦ Subtype.ext (deriv_algebraMap a)⟩
  let : DifferentialAlgebra k N := ⟨fun a ↦ Subtype.ext (deriv_algebraMap a)⟩
  have inc : G ≤ N := fun x hx ↦ (algebraicClosure G K).algebraMap_mem (⟨x,hx⟩ : G)
  let : Algebra G N := (inclusion inc).toRingHom.toAlgebra
  let : IsScalarTower k G N := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let : DifferentialAlgebra G N := ⟨fun _ ↦ Subtype.ext rfl⟩
  let : Algebra.IsAlgebraic G N := algebraicClosure.isAlgebraic G K
  let : Differential.ContainConstants k N := ⟨fun {z} hz ↦ by
    obtain ⟨a,ha⟩ := mem_range_of_deriv_eq_zero k (show (z:K)′=0 from congrArg Subtype.val hz)
    exact ⟨a,Subtype.ext ha⟩⟩
  have wm : d.w ∈ N := mem_algebraicClosure_iff.mpr h
  have xm : d.X ∈ N := mem_algebraicClosure_iff.mpr (isAlgebraic_over_stage G h d.X_algebraic)
  have ym : d.Y ∈ N := mem_algebraicClosure_iff.mpr (isAlgebraic_over_stage G h d.Y_algebraic)
  have rm : d.R ∈ N := mem_algebraicClosure_iff.mpr (isAlgebraic_over_stage G h d.R_algebraic)
  obtain ⟨al,am⟩ := d.logs_algebraic G hG h
  let d₀ := d.onSubfield N hN wm xm ym rm (mem_algebraicClosure_iff.mpr al) (mem_algebraicClosure_iff.mpr am)
  apply no_strongly_normal_cover normal d₀
  · exact (transcendental_algebraMap_iff (algebraMap N K).injective).mp hw
  · apply (algebraic_over_image_adjoin_iff N.val {d₀.R} d₀.w).mp
    rw [Set.image_singleton]
    exact hr

end GaussianEndpoint.FieldCopies
