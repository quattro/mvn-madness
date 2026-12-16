import GaussianEndpoint.SpectralEnergy

/-! The intrinsic matrix-log energy of the normalized bivariate family. -/
namespace GaussianEndpoint.NormalizedWitness
open Filter Stationarity
open scoped Topology
noncomputable section

/-- Any open neighborhood of the zero-mean base contains points with
positive product of the means, obtained by varying both means together. -/
theorem positive_region {V : Set Params} (op : IsOpen V) (mem : base ∈ V) :
    IsOpen (V ∩ {p | positiveMeans p}) ∧ (V ∩ {p | positiveMeans p}).Nonempty := by
  refine ⟨op.inter (isOpen_lt continuous_const
    (show Continuous (fun p : Params => p.2.2.1*p.2.2.2) by fun_prop)),?_⟩
  have ct : ContinuousAt (fun t : ℝ => ((8,2,t,t) : Params)) 0 := by fun_prop
  have near := ct.tendsto.eventually (op.mem_nhds mem)
  have pos := (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioi 0)
  obtain ⟨t,v,gt⟩ := ((near.filter_mono nhdsWithin_le_nhds).and pos).exists
  exact ⟨(8,2,t,t),v,mul_pos gt gt⟩

theorem logEnergy_eq {p : Params} {w : ℝ} (ha : 0 < p.1) (hb : 0 < p.2.1)
    (hy : 2 < low p w) (hxy : low p w < high p w) :
    SpectralEnergy.logEnergy (diagonalLift p.1 p.2.1 p.2.2.1 p.2.2.2 w) = E p w := by
  obtain ⟨sum, product⟩ := roots hxy
  exact SpectralEnergy.lift_energy_of_roots ha hb hy hxy sum product

/-- The conclusions persist on a nonempty open subset of the full normalized
four-parameter endpoint chart. They apply to the intrinsic matrix-log energy
on every fiber, with an analytic minimizing coordinate and varying log ratio. -/
theorem open_normalized_minimizer :
    ∃ (U : Set Params) (g : Params → ℝ), IsOpen U ∧ U.Nonempty ∧
      ∀ p ∈ U, AnalyticAt ℝ g p ∧ positiveMeans p ∧ 0 < p.2.1 ∧ p.2.1 < p.1 ∧
        (∀ w, 2 < low p w ∧ low p w < 3 ∧ 3 < high p w) ∧
        (let M := fun w => SpectralEnergy.logEnergy (diagonalLift p.1 p.2.1 p.2.2.1 p.2.2.2 w)
         (∀ w, M (g p) ≤ M w) ∧ (∀ w, M w=M (g p) ↔ w=g p)) ∧
        0 < deriv (deriv (E p)) (g p) ∧ deriv (fun t => ratio g (t,p.2)) p.1 ≠ 0 := by
  obtain ⟨g,hg,h0,hm⟩ := analytic_minimizer
  have H := hm.and ((varying_ratio hg h0).and (hg.eventually_analyticAt.and (regular.and (second_variance_pos.and variance_order))))
  obtain ⟨V,inc,vo,vb⟩ := mem_nhds_iff.mp H
  obtain ⟨op,ne⟩ := positive_region vo vb
  refine ⟨V ∩ {p | positiveMeans p},g,op,ne,?_⟩
  intro p ⟨v,uv⟩
  obtain ⟨h,dr,analytic,reg,b,ab⟩ := inc v
  obtain ⟨_,least,unique,hess⟩ := h uv
  have eq (w : ℝ) := logEnergy_eq (b.trans ab) b (reg w).1 ((reg w).2.1.trans (reg w).2.2)
  exact ⟨analytic,uv,b,ab,reg,⟨fun w => by dsimp only; rw [eq,eq]; exact least w,
    fun w => by dsimp only; rw [eq,eq]; exact unique w⟩,hess,dr⟩

end
end GaussianEndpoint.NormalizedWitness
