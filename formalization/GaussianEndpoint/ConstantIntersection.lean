import GaussianEndpoint.CopyDescent

/-! Comparing the constant composita in a small differential field and
in a universal field. No universal field is needed for this descent. -/
namespace GaussianEndpoint.FieldCopies
open IntermediateField
open scoped Differential
noncomputable section

variable {B E U : Type*} [Field B] [Field E] [Field U]
  [Algebra B E] [Algebra E U] [Algebra B U] [IsScalarTower B E U]

/-- Compare coefficients at a basis element with nonzero denominator.
The common basis need only be linearly independent over the larger field. -/
private theorem quotient_in_base {ι : Type*} {v : ι → U}
    (hv : LinearIndependent E v)
    {r s : U} (hr : r ∈ Submodule.span B (Set.range v))
    (hs : s ∈ Submodule.span B (Set.range v)) (x : E) (eq : algebraMap E U x = r / s) :
    ∃ b, algebraMap B E b = x := by
  classical
  by_cases hz : s = 0
  · refine ⟨0, (algebraMap E U).injective ?_⟩
    rw [eq, hz, div_zero, map_zero, map_zero]
  obtain ⟨a,ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hr
  obtain ⟨b,hb⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hs
  let I := a.support ∪ b.support
  rw [a.sum_of_support_subset (show a.support ⊆ I from Finset.subset_union_left) _
    (by intros; simp)] at ha
  rw [b.sum_of_support_subset (show b.support ⊆ I from Finset.subset_union_right) _
    (by intros; simp)] at hb
  have rel : ∑ i ∈ I, (algebraMap B E (a i) - x * algebraMap B E (b i)) • v i = 0 := by
    simp only [sub_smul, mul_smul, algebraMap_smul, Finset.sum_sub_distrib,
      ← Finset.smul_sum, ha,hb]
    rw [Algebra.smul_def,(eq_div_iff hz).mp eq, sub_self]
  have nz : ∃ i ∈ I, b i ≠ 0 := by
    by_contra! no
    exact hz (hb.symm.trans (Finset.sum_eq_zero fun i hi ↦ by rw [no i hi,zero_smul]))
  obtain ⟨i,hi,ne⟩ := nz
  exact ⟨a i / b i, by rw [map_div₀, div_eq_iff ((_root_.map_ne_zero _).mpr ne)]
                       exact sub_eq_zero.mp (linearIndependent_iff'.mp hv I _ rel i hi)⟩

variable [Differential E] [Differential U] [DifferentialAlgebra E U]

/-- If the base contains the constants of E, extending constants in U
cannot bring a new element of E into that base. -/
theorem constants_intersection (hB : ∀ x : E, x′ = 0 → ∃ b, algebraMap B E b = x)
    (x : E) (hx : algebraMap E U x ∈ adjoin B {c : U | c′ = 0}) :
    ∃ b, algebraMap B E b = x := by
  classical
  let C := constantField E
  let : Differential.ContainConstants C E := ⟨fun {y} h ↦ ⟨⟨y,h⟩,rfl⟩⟩
  have hc (a : C) : algebraMap C U a ∈ constantField U := by
    change (algebraMap E U (a:E))′ = 0
    rw [deriv_algebraMap, show (a:E)′ = 0 from a.property, map_zero]
  let L := (constantField U).toIntermediateField hc
  let b := Module.Free.chooseBasis C L
  let v := L.val ∘ b
  have hv : LinearIndependent E v := independent_constants (C := C) (fun i ↦ (b i).property)
    (b.linearIndependent.map' L.val.toLinearMap (LinearMap.ker_eq_bot.mpr L.val.injective))
  have span : (Algebra.adjoin B {c : U | c′ = 0}).toSubmodule ≤
      Submodule.span B (Set.range v) := by
    apply (Algebra.adjoin_toSubmodule_le B).mpr
    intro u hu
    have mem : u ∈ L := (Submonoid.closure_le.mpr
      (show {c : U | c′ = 0} ⊆ L.toSubmonoid from fun _ h ↦ h)) hu
    have hz (z : L) : L.val z ∈ Submodule.span B (Set.range v) := by
      have hz' : z ∈ Submodule.span C (Set.range b) := by rw [b.span_eq]; exact Submodule.mem_top
      induction hz' using Submodule.span_induction with
      | mem y hy => obtain ⟨i,rfl⟩ := hy; exact Submodule.subset_span ⟨i,rfl⟩
      | zero => rw [map_zero]; exact zero_mem _
      | add y w _ _ hy hw => rw [map_add]; exact add_mem hy hw
      | smul a y _ hy =>
        obtain ⟨r,hr⟩ := hB a a.property
        rw [map_smul,Algebra.smul_def]
        change algebraMap E U (a:E) * L.val y ∈ _
        rw [← hr, ← IsScalarTower.algebraMap_apply, ← Algebra.smul_def]
        exact Submodule.smul_mem _ _ hy
    exact hz ⟨u,mem⟩
  obtain ⟨r,hr,s,hs,h⟩ := mem_adjoin_iff_div.mp hx
  exact quotient_in_base hv (span hr) (span hs) x h

end
end GaussianEndpoint.FieldCopies
