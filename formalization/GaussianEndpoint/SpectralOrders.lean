import GaussianEndpoint.SpectralField
import Mathlib.RingTheory.HahnSeries.Summable

/-! Pole orders of the reciprocal spectral arguments in local Laurent coordinates. -/

namespace GaussianEndpoint

open HahnSeries

variable {E k K : Type*} [Field E] [Field k] [Field K]

private theorem quadratic_pole_order (a b c : E) (w : E⟦ℤ⟧) (hc : c ≠ 0)
    (hw : w.order < 0) :
    (C a + C b * w + C c * w^2).orderTop = ((2 * w.order : ℤ) : WithTop ℤ) := by
  have w_ne : w ≠ 0 := by rintro rfl; simp at hw
  have w_ord := order_eq_orderTop_of_ne_zero w_ne
  have lower (r : E) : (0 : WithTop ℤ) ≤ (C r : E⟦ℤ⟧).orderTop := orderTop_single_le
  have lin : (w.order : WithTop ℤ) ≤ (C b * w).orderTop := by
    rw [orderTop_mul, ← w_ord]
    calc
      (w.order : WithTop ℤ) = 0 + (w.order : WithTop ℤ) := (zero_add _).symm
      _ ≤ (C b : E⟦ℤ⟧).orderTop + (w.order : WithTop ℤ) :=
        add_le_add_left (lower b) _
  have rest : (w.order : WithTop ℤ) ≤ (C a + C b * w).orderTop :=
    (le_min ((WithTop.coe_le_coe.2 hw.le).trans (lower a)) lin).trans min_orderTop_le_orderTop_add
  have lead : (C c * w^2).orderTop = ((2 * w.order : ℤ) : WithTop ℤ) := by
    rw [pow_two, orderTop_mul, orderTop_mul, ← w_ord, C_apply, orderTop_single hc, WithTop.coe_zero,
      zero_add, two_mul, WithTop.coe_add]
  rw [orderTop_add_eq_right, lead]
  exact lead.trans_lt ((WithTop.coe_lt_coe.2 (by omega)).trans_le rest)

/-- If the roots have a quadratic sum and product with nonzero leading
coefficients, a pole of `w` gives one root of order `2 ord(w)` and one of
order zero. This calculation allows ramification at infinity. -/
theorem spectral_root_orders_at_pole (s₀ s₂ p₀ p₁ p₂ : E) (w x y : E⟦ℤ⟧)
    (hs₂ : s₂ ≠ 0) (hp₂ : p₂ ≠ 0) (hw : w.order < 0)
    (hs : x + y = C s₀ + C s₂ * w^2)
    (hp : x * y = C p₀ + C p₁ * w + C p₂ * w^2) :
    (x.order = 2 * w.order ∧ y.order = 0) ∨ (y.order = 2 * w.order ∧ x.order = 0) := by
  have s : (x + y).orderTop = ((2 * w.order : ℤ) : WithTop ℤ) := by
    rw [hs]
    simpa using quadratic_pole_order s₀ 0 s₂ w hs₂ hw
  have p : (x * y).orderTop = ((2 * w.order : ℤ) : WithTop ℤ) :=
    hp ▸ quadratic_pole_order p₀ p₁ p₂ w hp₂ hw
  have prod_ne : x * y ≠ 0 := orderTop_ne_top.1 (p.trans_ne WithTop.coe_ne_top)
  obtain ⟨nx, ny⟩ := mul_ne_zero_iff.mp prod_ne
  have ox := order_eq_orderTop_of_ne_zero nx
  have oy := order_eq_orderTop_of_ne_zero ny
  rw [orderTop_mul, ← ox, ← oy, ← WithTop.coe_add, WithTop.coe_eq_coe] at p
  rcases lt_trichotomy x.order y.order with h | h | h
  · rw [orderTop_add_eq_left (by rw [← ox, ← oy]; exact WithTop.coe_lt_coe.2 h),
      ← ox, WithTop.coe_eq_coe] at s
    exact Or.inl ⟨s, by omega⟩
  · have bound := min_orderTop_le_orderTop_add (x := x) (y := y)
    rw [s, ← ox, ← oy, h, min_self, WithTop.coe_le_coe] at bound
    omega
  · rw [orderTop_add_eq_right (by rw [← ox, ← oy]; exact WithTop.coe_lt_coe.2 h),
      ← oy, WithTop.coe_eq_coe] at s
    exact Or.inr ⟨s, by omega⟩

/-- A reciprocal root `u + 1/u` has a pole precisely when `u` has nonzero
order. Its pole then has order `|ord(u)|`. -/
theorem reciprocal_order_at_pole (u : E⟦ℤ⟧) (hu : u ≠ 0) :
    ((u + u⁻¹).order < 0 ↔ u.order ≠ 0) ∧
      (u.order ≠ 0 → (u + u⁻¹).order = -|u.order|) := by
  have hi : u.order + u⁻¹.order = 0 := by
    rw [← order_mul hu (inv_ne_zero hu), mul_inv_cancel₀ hu, order_one]
  have ou := order_eq_orderTop_of_ne_zero hu
  have oi := order_eq_orderTop_of_ne_zero (inv_ne_zero hu)
  have eqn (h : u.order ≠ 0) : (u + u⁻¹).order = -|u.order| := by
    have ht : (u + u⁻¹).orderTop = ((-|u.order| : ℤ) : WithTop ℤ) := by
      rcases lt_or_gt_of_ne h with hn | hp
      · rw [orderTop_add_eq_left (by rw [← ou, ← oi]; exact WithTop.coe_lt_coe.2 (by omega)),
          ← ou, abs_of_neg hn, neg_neg]
      · rw [orderTop_add_eq_right (by rw [← ou, ← oi]; exact WithTop.coe_lt_coe.2 (by omega)),
          ← oi, abs_of_pos hp, WithTop.coe_eq_coe]
        omega
    rw [← WithTop.coe_eq_coe, order_eq_orderTop_of_ne_zero
      (orderTop_ne_top.1 (ht.trans_ne WithTop.coe_ne_top))]
    exact ht
  refine ⟨⟨?_, fun h => by rw [eqn h]; exact neg_neg_of_pos (abs_pos.mpr h)⟩, eqn⟩
  intro h hz
  have n : u + u⁻¹ ≠ 0 := by intro he; rw [he, order_zero] at h; omega
  have bound := min_order_le_order_add (x := u) (y := u⁻¹) n
  omega

variable [Algebra k K] [Algebra k E]

/-- The order vector of the two spectral arguments at a pole of the fiber
parameter has exactly one nonzero component. -/
theorem spectral_argument_orders_at_pole (P : K →ₐ[k] E⟦ℤ⟧)
    (s₀ s₂ p₀ p₁ p₂ : k) (w X Y : K) (hs₂ : s₂ ≠ 0) (hp₂ : p₂ ≠ 0)
    (hX : X ≠ 0) (hY : Y ≠ 0) (hw : (P w).order < 0)
    (hs : (X + X⁻¹) + (Y + Y⁻¹) = algebraMap k K s₀ + algebraMap k K s₂ * w^2)
    (hp : (X + X⁻¹) * (Y + Y⁻¹) =
      algebraMap k K p₀ + algebraMap k K p₁ * w + algebraMap k K p₂ * w^2) :
    ((P X).order ≠ 0 ∧ (P Y).order = 0) ∨ ((P Y).order ≠ 0 ∧ (P X).order = 0) := by
  have s := congrArg P hs
  have p := congrArg P hp
  simp only [map_add, map_inv₀, map_mul, map_pow, AlgHom.commutes, HahnSeries.algebraMap_apply] at s p
  have roots := spectral_root_orders_at_pole _ _ _ _ _ (P w) _ _
    ((map_ne_zero (algebraMap k E)).2 hs₂) ((map_ne_zero (algebraMap k E)).2 hp₂) hw s p
  have ix := (reciprocal_order_at_pole (P X) ((map_ne_zero P).2 hX)).1
  have iy := (reciprocal_order_at_pole (P Y) ((map_ne_zero P).2 hY)).1
  rcases roots with ⟨hx, hy⟩ | ⟨hy, hx⟩
  · exact Or.inl ⟨ix.1 (by omega), not_ne_iff.mp (fun h => by have := iy.2 h; omega)⟩
  · exact Or.inr ⟨iy.1 (by omega), not_ne_iff.mp (fun h => by have := ix.2 h; omega)⟩

/-- A root-exchanging embedding supplies the second expansion on a field that
contains the conjugates. Composing it with the first expansion interchanges
which reciprocal argument has nonzero order. -/
theorem independent_spectral_orders_of_swapped_roots
    (P : K →ₐ[k] E⟦ℤ⟧) (σ : K →ₐ[k] K) (s₀ s₂ p₀ p₁ p₂ : k) (w X Y : K)
    (hs₂ : s₂ ≠ 0) (hp₂ : p₂ ≠ 0) (hX : X ≠ 0) (hY : Y ≠ 0) (hw : (P w).order < 0)
    (hs : (X + X⁻¹) + (Y + Y⁻¹) = algebraMap k K s₀ + algebraMap k K s₂ * w^2)
    (hp : (X + X⁻¹) * (Y + Y⁻¹) =
      algebraMap k K p₀ + algebraMap k K p₁ * w + algebraMap k K p₂ * w^2)
    (swapX : σ (X + X⁻¹) = Y + Y⁻¹) (swapY : σ (Y + Y⁻¹) = X + X⁻¹) :
    let Q := P.comp σ
    (P X).order * (Q Y).order ≠ (P Y).order * (Q X).order := by
  let Q := P.comp σ
  have swap (a b : K) (na : a ≠ 0) (nb : b ≠ 0) (h : σ (a + a⁻¹) = b + b⁻¹) :
      (Q a).order ≠ 0 ↔ (P b).order ≠ 0 := by
    have roots : Q a + (Q a)⁻¹ = P b + (P b)⁻¹ := by
      simpa [Q] using congrArg P h
    rw [← (reciprocal_order_at_pole (Q a) ((map_ne_zero Q).2 na)).1, roots]
    exact (reciprocal_order_at_pole (P b) ((map_ne_zero P).2 nb)).1
  rcases spectral_argument_orders_at_pole P s₀ s₂ p₀ p₁ p₂ w X Y hs₂ hp₂ hX hY hw hs hp with
      ⟨nx, hy⟩ | ⟨ny, hx⟩
  · simpa [Q, hy] using mul_ne_zero nx ((swap Y X hY hX swapY).2 nx)
  · simpa [Q, hx] using (mul_ne_zero ny ((swap X Y hX hY swapX).2 ny)).symm

/-- On a curve for which every nonconstant function has a Laurent expansion at
a pole, the spectral sum and product force two independent order vectors. Only
this geometric existence statement is needed about the choice of places. -/
theorem independent_spectral_orders_of_pole_expansions (s₀ s₂ p₀ p₁ p₂ : k) (w X Y : K)
    (hs₂ : s₂ ≠ 0) (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0) (hw : Transcendental k w)
    (hX : X ≠ 0) (hY : Y ≠ 0)
    (hs : (X + X⁻¹) + (Y + Y⁻¹) = algebraMap k K s₀ + algebraMap k K s₂ * w^2)
    (hp : (X + X⁻¹) * (Y + Y⁻¹) =
      algebraMap k K p₀ + algebraMap k K p₁ * w + algebraMap k K p₂ * w^2)
    (pole : ∀ z : K, Transcendental k z → ∃ P : K →ₐ[k] E⟦ℤ⟧, (P z).order < 0) :
    ∃ P Q : K →ₐ[k] E⟦ℤ⟧, (P X).order * (Q Y).order ≠ (P Y).order * (Q X).order := by
  have tx : Transcendental k X := by
    apply reciprocalArgument_transcendental
    apply spectralRoot_transcendental s₀ s₂ p₀ p₁ p₂ w _ hp₁ hw
    rw [← hs, ← hp]
    ring
  have ty : Transcendental k Y := by
    apply reciprocalArgument_transcendental
    apply spectralRoot_transcendental s₀ s₂ p₀ p₁ p₂ w _ hp₁ hw
    rw [← hs, ← hp]
    ring
  obtain ⟨P, hP⟩ := pole w hw
  rcases spectral_argument_orders_at_pole P s₀ s₂ p₀ p₁ p₂ w X Y hs₂ hp₂ hX hY hP hs hp with
      ⟨nx, hy⟩ | ⟨ny, hx⟩
  · obtain ⟨Q, hQ⟩ := pole Y ty
    exact ⟨P, Q, by simpa [hy] using mul_ne_zero nx hQ.ne⟩
  · obtain ⟨Q, hQ⟩ := pole X tx
    exact ⟨P, Q, by simpa [hx] using (mul_ne_zero ny hQ.ne).symm⟩

end GaussianEndpoint
