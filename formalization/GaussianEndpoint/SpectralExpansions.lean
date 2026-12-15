import GaussianEndpoint.PoleCoordinate
import GaussianEndpoint.SpectralOrders
import Mathlib.Algebra.CharP.Algebra
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.HahnSeries.Binomial
import Mathlib.Tactic.ComputeDegree

/-! Laurent expansions for successive quadratic field adjunctions. -/

namespace GaussianEndpoint

noncomputable section

open HahnSeries

attribute [local instance 2000] HahnSeries.instAlgebra

variable {E k F K : Type*} [Field E] [Field k] [Field F] [Field K]

private def doubleIndex : ℤ →+ ℤ := (2 : ℕ) • AddMonoidHom.id ℤ

private theorem doubleIndex_apply (n : ℤ) : doubleIndex n = 2 * n := by
  simp [doubleIndex, two_nsmul, two_mul]

private def doubleEmbedding : ℤ ↪o ℤ :=
  OrderEmbedding.ofStrictMono doubleIndex (by intro i j hij; simp only [doubleIndex_apply]; omega)

/-- Substitution of `q²` for `q` doubles all nonzero exponents. -/
def ramifyLaurent (E : Type*) [Field E] : E⟦ℤ⟧ →ₐ[E] E⟦ℤ⟧ :=
  HahnSeries.embDomainAlgHom doubleIndex doubleEmbedding.injective
    (fun _ _ => doubleEmbedding.le_iff_le)

theorem ramifyLaurent_order (f : E⟦ℤ⟧) : (ramifyLaurent E f).order = 2 * f.order := by
  obtain rfl | hf := eq_or_ne f 0
  · simp
  have hn := (map_ne_zero (ramifyLaurent E)).2 hf
  rw [← WithTop.coe_eq_coe, order_eq_orderTop_of_ne_zero hn]
  change (embDomain doubleEmbedding f).orderTop = _
  rw [orderTop_embDomain, ← order_eq_orderTop_of_ne_zero hf, WithTop.map_coe]
  rfl

private theorem ramify_single (n : ℤ) (a : E) :
    ramifyLaurent E (single n a) = single (2*n) a := by
  change embDomain doubleEmbedding (single n a) = _
  rw [embDomain_single]
  exact congrArg (fun i : ℤ => single i a) (doubleIndex_apply n)

private theorem sqrt_of_unit_part [CharZero E] (v : E⟦ℤ⟧)
    (hv : 0 < (v-1).orderTop) : ∃ s : E⟦ℤ⟧, s^2 = v := by
  let a := PowerSeries.binomialSeries E (1/2 : ℚ)
  have ha : a^2 = 1 + PowerSeries.X := by
    rw [pow_two, ← PowerSeries.binomialSeries_add]
    norm_num
    simpa using PowerSeries.binomialSeries_nat (A := E) (R := ℚ) 1
  use PowerSeries.heval (v-1) a
  rw [← map_pow, ha, map_add, map_one, PowerSeries.heval_X _ hv]
  ring

/-- Over algebraically closed coefficients of characteristic zero, doubling
the parameter makes every Laurent series a square. The leading monomial has
even order after substitution and the normalized unit has a binomial square
root. -/
theorem exists_sqrt_ramifyLaurent [CharZero E] [IsAlgClosed E] (f : E⟦ℤ⟧) :
    ∃ s : E⟦ℤ⟧, s^2 = ramifyLaurent E f := by
  obtain rfl | hf := eq_or_ne f 0
  · exact ⟨0, by simp⟩
  let m := single f.order f.leadingCoeff
  have hc := leadingCoeff_ne_zero.mpr hf
  have hm : m ≠ 0 := single_ne_zero hc
  let v := f / m
  have hvm : v * m = f := div_mul_cancel₀ _ hm
  have hn : v ≠ 0 := div_ne_zero hf hm
  have hv : 0 < (v-1).orderTop := by
    apply (orderTop_self_sub_one_pos_iff _).2
    have ho := congrArg HahnSeries.order hvm
    rw [order_mul hn hm, show m.order = f.order from order_single hc] at ho
    have hl := congrArg HahnSeries.leadingCoeff hvm
    rw [leadingCoeff_mul, show m.leadingCoeff = f.leadingCoeff from leadingCoeff_of_single] at hl
    exact ⟨by rw [← order_eq_orderTop_of_ne_zero hn, show v.order = 0 by omega]; rfl,
      (mul_eq_right₀ hc).1 hl⟩
  obtain ⟨s, hs⟩ := sqrt_of_unit_part v hv
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq f.leadingCoeff (show 0 < 2 by decide)
  use ramifyLaurent E s * single f.order b
  calc
    _ = ramifyLaurent E v * ramifyLaurent E m := by
      rw [mul_pow, ← map_pow, hs]
      congr 1
      rw [pow_two, single_mul_single, ← pow_two, hb, show m = _ from rfl, ramify_single, two_mul]
    _ = _ := by rw [← map_mul, hvm]

open Polynomial IntermediateField

variable [Algebra k E] [Algebra k K]

/-- A Laurent expansion of an intermediate field extends to a single quadratic
adjunction after substituting `q²`. Reducible quadratic relations are allowed. -/
theorem extend_quadratic_expansion [CharZero E] [IsAlgClosed E]
    (L : IntermediateField k K) (φ : L →ₐ[k] E⟦ℤ⟧) (z : K) (A B : L)
    (hz : z^2 - (A : K)*z - (B : K) = 0) :
    ∃ ψ : L⟮z⟯ →ₐ[k] E⟦ℤ⟧, ∀ a : L,
      ψ (algebraMap L L⟮z⟯ a) = ramifyLaurent E (φ a) := by
  let g := ((ramifyLaurent E).restrictScalars k).comp φ
  let := g.toRingHom.toAlgebra
  let _ : CharZero E⟦ℤ⟧ := charZero_of_injective_algebraMap (algebraMap E E⟦ℤ⟧).injective
  have two_ne : (2 : E⟦ℤ⟧) ≠ 0 := by exact_mod_cast (by decide : (2 : ℕ) ≠ 0)
  let p : Polynomial L := X^2 - Polynomial.C A * X - Polynomial.C B
  have hm : p.Monic := by dsimp [p]; monicity!
  have hr : aeval z p = 0 := by simpa [p] using hz
  have hi : IsIntegral L z := ⟨p, hm, hr⟩
  obtain ⟨d, hd⟩ := exists_sqrt_ramifyLaurent ((φ A)^2 + 4 * φ B)
  have disc : d^2 = (g A)^2 + 4 * g B := by
    simpa [g, map_ofNat] using hd
  let u := (g A + d) / 2
  let v := (g A - d) / 2
  have huv : u + v = g A := by dsimp [u,v]; field_simp; ring
  have hpv : u * v = -(g B) := by
    dsimp [u,v]
    field_simp
    linear_combination -disc
  have fac : p.map (algebraMap L E⟦ℤ⟧) = (X - Polynomial.C u) * (X - Polynomial.C v) := by
    change p.map g.toRingHom = _
    simp [p]
    rw [show g A = u+v from huv.symm, show g B = -(u*v) by rw [hpv, neg_neg],
      map_add, map_neg, map_mul]
    ring
  have hs : (p.map (algebraMap L E⟦ℤ⟧)).Splits := fac ▸ (Splits.X_sub_C _).mul (.X_sub_C _)
  have hsmin : ((minpoly L z).map (algebraMap L E⟦ℤ⟧)).Splits :=
    hs.of_dvd ((Polynomial.map_ne_zero_iff (algebraMap L E⟦ℤ⟧).injective).2 hm.ne_zero)
      (Polynomial.map_dvd _ (minpoly.dvd L z hr))
  obtain ⟨r, hr⟩ := hsmin.exists_eval_eq_zero (by
    rw [degree_map_eq_of_injective (algebraMap L E⟦ℤ⟧).injective]
    exact (minpoly.degree_pos hi).ne')
  let ψ := (algHomAdjoinIntegralEquiv L hi (K := E⟦ℤ⟧)).symm
    ⟨r, mem_aroots.mpr ⟨minpoly.ne_zero hi, by rwa [← eval_map_algebraMap]⟩⟩
  exact ⟨ψ.restrictScalars k, fun a => ψ.commutes a⟩

private def HasPoleExpansion (E : Type*) [Field E] [Algebra k E]
    (L : IntermediateField k K) (t : K) : Prop :=
  ∃ (ht : t ∈ L) (φ : L →ₐ[k] E⟦ℤ⟧), (φ ⟨t, ht⟩).order < 0

private theorem extend_pole [CharZero E] [IsAlgClosed E] {L : IntermediateField k K}
    {t : K} (h : HasPoleExpansion E L t) (z A B : K) (hA : A ∈ L) (hB : B ∈ L)
    (hz : z^2 - A*z - B = 0) :
    ∃ M : IntermediateField k K, L ≤ M ∧ z ∈ M ∧ HasPoleExpansion E M t := by
  obtain ⟨ht, φ, htφ⟩ := h
  let M := (L⟮z⟯).restrictScalars k
  have inc : L ≤ M := fun a ha => (L⟮z⟯).algebraMap_mem ⟨a, ha⟩
  obtain ⟨ψ, hψ⟩ := extend_quadratic_expansion L φ z ⟨A, hA⟩ ⟨B, hB⟩ hz
  refine ⟨M, inc, IntermediateField.mem_adjoin_simple_self L z, inc ht, ψ, ?_⟩
  change (ψ (algebraMap L L⟮z⟯ ⟨t, ht⟩)).order < 0
  rw [hψ, ramifyLaurent_order]
  omega

private theorem finish_pole {L : IntermediateField k K} {t w X Y : K}
    (h : HasPoleExpansion E L t) (hw : w ∈ L) (hx : X ∈ L) (hy : Y ∈ L)
    (gen : IntermediateField.adjoin k {w, X, Y} = ⊤) :
    ∃ φ : K →ₐ[k] E⟦ℤ⟧, (φ t).order < 0 := by
  have eqn : L = ⊤ := by
    apply top_unique
    rw [← gen, IntermediateField.adjoin_le_iff]
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨hw, hx, hy⟩
  subst L
  obtain ⟨ht, φ, hφ⟩ := h
  exact ⟨φ.comp IntermediateField.topEquiv.symm.toAlgHom, hφ⟩

private theorem pole_over_fiber [CharZero E] [IsAlgClosed E]
    (s₀ s₂ p₀ p₁ p₂ : k) (w X Y : K) (nX : X ≠ 0) (nY : Y ≠ 0)
    (hs : (X + X⁻¹) + (Y + Y⁻¹) = algebraMap k K s₀ + algebraMap k K s₂ * w^2)
    (hp : (X + X⁻¹) * (Y + Y⁻¹) =
      algebraMap k K p₀ + algebraMap k K p₁ * w + algebraMap k K p₂ * w^2)
    (gen : IntermediateField.adjoin k {w, X, Y} = ⊤)
    (start : HasPoleExpansion E k⟮w⟯ w) : ∃ φ : K →ₐ[k] E⟦ℤ⟧, (φ w).order < 0 := by
  let F := k⟮w⟯
  let S := algebraMap k K s₀ + algebraMap k K s₂ * w^2
  let P := algebraMap k K p₀ + algebraMap k K p₁ * w + algebraMap k K p₂ * w^2
  let x := X + X⁻¹
  let y := Y + Y⁻¹
  have hw : w ∈ F := IntermediateField.mem_adjoin_simple_self _ _
  have Sm : S ∈ F := add_mem (F.algebraMap_mem _) (mul_mem (F.algebraMap_mem _) (pow_mem hw _))
  have Pm : P ∈ F := add_mem (add_mem (F.algebraMap_mem _) (mul_mem (F.algebraMap_mem _) hw))
    (mul_mem (F.algebraMap_mem _) (pow_mem hw _))
  have hxy : x+y=S := hs
  have pxy : x*y=P := hp
  obtain ⟨F₁, h₁, xm, e₁⟩ := extend_pole start x S (-P) Sm (neg_mem Pm) (by rw [← hxy, ← pxy]; ring)
  obtain ⟨F₂, h₂, Xm, e₂⟩ := extend_pole e₁ X x (-1) xm (neg_mem (one_mem _)) (by
    dsimp [x]; field_simp; ring)
  have ym : y ∈ F₂ := by
    rw [show y = S-x by rw [← hxy]; abel]
    exact sub_mem (h₂ (h₁ Sm)) (h₂ xm)
  obtain ⟨F₃, h₃, Ym, e₃⟩ := extend_pole e₂ Y y (-1) ym (neg_mem (one_mem _)) (by
    dsimp [y]; field_simp; ring)
  exact finish_pole e₃ (h₃ (h₂ (h₁ hw))) (h₃ Xm) Ym gen

private theorem pole_over_argument [CharZero E] [IsAlgClosed E]
    (s₀ s₂ p₀ p₁ p₂ : k) (w X Y : K) (hs₂ : s₂ ≠ 0)
    (nx : Transcendental k (X+X⁻¹)) (nY : Y ≠ 0)
    (hs : (X + X⁻¹) + (Y + Y⁻¹) = algebraMap k K s₀ + algebraMap k K s₂ * w^2)
    (hp : (X + X⁻¹) * (Y + Y⁻¹) =
      algebraMap k K p₀ + algebraMap k K p₁ * w + algebraMap k K p₂ * w^2)
    (gen : IntermediateField.adjoin k {w, X, Y} = ⊤)
    (start : HasPoleExpansion E k⟮X⟯ X) : ∃ φ : K →ₐ[k] E⟦ℤ⟧, (φ X).order < 0 := by
  let F := k⟮X⟯
  let x := X+X⁻¹
  have Xm : X ∈ F := IntermediateField.mem_adjoin_simple_self _ _
  have xm : x ∈ F := add_mem Xm (inv_mem Xm)
  let a := algebraMap k K p₂ - algebraMap k K s₂ * x
  let b := algebraMap k K p₁
  let c := x^2 - algebraMap k K s₀ * x + algebraMap k K p₀
  have am : a ∈ F := sub_mem (F.algebraMap_mem _) (mul_mem (F.algebraMap_mem _) xm)
  have bm : b ∈ F := F.algebraMap_mem _
  have cm : c ∈ F := add_mem (sub_mem (pow_mem xm _) (mul_mem (F.algebraMap_mem _) xm)) (F.algebraMap_mem _)
  have an : a ≠ 0 := by
    intro ha
    have xe : x = algebraMap k K (p₂/s₂) := by
      rw [map_div₀, eq_div_iff ((_root_.map_ne_zero _).2 hs₂)]
      exact (mul_comm _ _).trans (sub_eq_zero.mp ha).symm
    apply nx
    change IsAlgebraic k x
    rw [xe]
    exact isAlgebraic_algebraMap _
  have quadratic : a*w^2 + b*w + c = 0 := by
    dsimp only [a,b,c,x]
    linear_combination (X+X⁻¹)*hs - hp
  obtain ⟨F₁, h₁, wm, e₁⟩ := extend_pole start w (-b/a) (-c/a) (div_mem (neg_mem bm) am)
    (div_mem (neg_mem cm) am) (by field_simp; linear_combination quadratic)
  have ym : Y+Y⁻¹ ∈ F₁ := by
    rw [show Y+Y⁻¹ = algebraMap k K s₀ + algebraMap k K s₂ * w^2 - x by
      rw [← hs]; dsimp [x]; abel]
    exact sub_mem (add_mem (F₁.algebraMap_mem _) (mul_mem (F₁.algebraMap_mem _) (pow_mem wm _))) (h₁ xm)
  obtain ⟨F₂, h₂, Ym, e₂⟩ := extend_pole e₁ Y (Y+Y⁻¹) (-1) ym (neg_mem (one_mem _)) (by field_simp; ring)
  exact finish_pole e₂ (h₂ wm) (h₂ (h₁ Xm)) Ym gen

/-- The generated spectral field has two Laurent expansions with independent
order vectors. The first is centered at a pole of `w`; the other is centered
at a pole of whichever reciprocal argument has order zero at the first place.
All field extensions used after selecting the local coordinate are quadratic. -/
theorem exists_independent_spectral_expansions [CharZero E] [IsAlgClosed E]
    (s₀ s₂ p₀ p₁ p₂ : k) (w X Y : K) (hs₂ : s₂ ≠ 0) (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0)
    (hw : Transcendental k w) (nX : X ≠ 0) (nY : Y ≠ 0)
    (hs : (X + X⁻¹) + (Y + Y⁻¹) = algebraMap k K s₀ + algebraMap k K s₂ * w^2)
    (hp : (X + X⁻¹) * (Y + Y⁻¹) =
      algebraMap k K p₀ + algebraMap k K p₁ * w + algebraMap k K p₂ * w^2)
    (gen : IntermediateField.adjoin k {w, X, Y} = ⊤) :
    ∃ P Q : K →ₐ[k] E⟦ℤ⟧, (P X).order * (Q Y).order ≠ (P Y).order * (Q X).order := by
  have start (z : K) (hz : Transcendental k z) : HasPoleExpansion E k⟮z⟯ z := by
    obtain ⟨φ, hφ⟩ := exists_simple_pole_embedding (E := E) z hz
    exact ⟨mem_adjoin_simple_self _ _, φ, hφ.trans_lt (by decide)⟩
  have tx : Transcendental k (X+X⁻¹) := by
    apply spectralRoot_transcendental s₀ s₂ p₀ p₁ p₂ w _ hp₁ hw
    rw [← hs, ← hp]
    ring
  have ty : Transcendental k (Y+Y⁻¹) := by
    apply spectralRoot_transcendental s₀ s₂ p₀ p₁ p₂ w _ hp₁ hw
    rw [← hs, ← hp]
    ring
  obtain ⟨P, hP⟩ := pole_over_fiber s₀ s₂ p₀ p₁ p₂ w X Y nX nY hs hp gen (start w hw)
  rcases spectral_argument_orders_at_pole P s₀ s₂ p₀ p₁ p₂ w X Y hs₂ hp₂ nX nY hP hs hp with
      ⟨hx, hy⟩ | ⟨hy, hx⟩
  · obtain ⟨Q, hQ⟩ := pole_over_argument s₀ s₂ p₀ p₁ p₂ w Y X hs₂ ty nX
      ((add_comm _ _).trans hs) ((mul_comm _ _).trans hp) (by rwa [Set.pair_comm Y X])
      (start Y (reciprocalArgument_transcendental Y ty))
    exact ⟨P, Q, by simpa [hy] using mul_ne_zero hx hQ.ne⟩
  · obtain ⟨Q, hQ⟩ := pole_over_argument s₀ s₂ p₀ p₁ p₂ w X Y hs₂ tx nY hs hp gen
      (start X (reciprocalArgument_transcendental X tx))
    exact ⟨P, Q, by simpa [hx] using (mul_ne_zero hy hQ.ne).symm⟩

end
end GaussianEndpoint
