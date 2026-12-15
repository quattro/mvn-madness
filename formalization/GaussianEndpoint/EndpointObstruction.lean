import GaussianEndpoint.WitnessCurve
import GaussianEndpoint.GermJet
import GaussianEndpoint.RatioIdentity
import GaussianEndpoint.BranchRatio
import GaussianEndpoint.TowerBaseChange
import GaussianEndpoint.Midpoint
import GaussianEndpoint.SpectralEnergy

/-! The rank-one tower obstruction for the actual minimizing coordinate of
the bivariate Gaussian endpoint family. -/
namespace GaussianEndpoint
open Filter IntermediateField MeromorphicGerm BranchGerms
open scoped Topology IntermediateField Differential Matrix.Norms.Frobenius
noncomputable section

private theorem branch_spectral_data {g a e} (d : Data g a e) (ha : 0 < a)
    (regular : ∀ᶠ t in 𝓝 a, 2 < Stationarity.lowRoot t e (g (t,e)) ∧
      Stationarity.lowRoot t e (g (t,e)) < Stationarity.highRoot t e (g (t,e)))
    (curve : d.HasSpectralCurve) (x : d.X ≠ 0) (y : d.Y ≠ 0) (m : d.M ≠ 0)
    (lx : d.L′ = d.X′ / d.X) (ly : d.M′ = d.Y′ / d.Y)
    (stationary : d.L = d.R*d.M) (varying : d.R′ ≠ 0) :
    ∃ W : SpectralLogData (Coefficients a) (At a),
      W.w = d.w ∧ W.R = d.R ∧ W.lX = d.L ∧ W.lY = d.M ∧
      Transcendental (Coefficients a) W.w := by
  obtain ⟨s₀,s₂,p₀,p₁,p₂,ns,np,n₂,hs,hp⟩ := curve
  let B := Coefficients a
  let S := B⟮d.w⟯
  letI : Algebra ℂ S := ((algebraMap B S).comp (algebraMap ℂ B)).toAlgebra
  letI : IsScalarTower ℂ S (At a) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let A := (algebraicClosure S (At a)).restrictScalars ℂ
  obtain ⟨ax, ay⟩ := spectral_arguments_algebraic_over_parameter s₀ s₂ p₀ p₁ p₂ d.w d.X d.Y x y hs hp
  have inc : B ≤ A := by
    intro z hz
    exact (algebraicClosure S (At a)).algebraMap_mem (algebraMap B S ⟨z,hz⟩)
  have hw : d.w ∈ A := (algebraicClosure S (At a)).algebraMap_mem (AdjoinSimple.gen B d.w)
  have ar : IsAlgebraic S d.R := mem_algebraicClosure_iff.mp (d.ratio_mem A
    ((coordinate_mem_coefficients a).mono inc) ((sqrt_coordinate_mem_coefficients ha).mono inc)
    hw (mem_algebraicClosure_iff.mpr ax) (mem_algebraicClosure_iff.mpr ay) regular)
  let W : SpectralLogData B (At a) :=
    ⟨s₀,s₂,p₀,p₁,p₂,d.w,d.X,d.Y,d.R,d.L,d.M,ns,np,n₂,x,y,hs,hp,ar,varying,stationary,lx,ly⟩
  exact ⟨W,rfl,rfl,rfl,rfl,base_obstruction W m⟩

/-- Keep the two logarithms tied to the actual minimum energy, so that the
spectral field also controls the Fisher distance. -/
theorem minimizing_spectral_energy :
    ∃ g : (ℝ × ℝ) → ℝ, AnalyticAt ℝ g (8,0) ∧ g (8,0) = 0 ∧
      ∀ᶠ p : ℝ × ℝ in 𝓝 (8,0), p.2 ≠ 0 →
        (let E := fun w => ‖cfc Real.log (diagonalLift p.1 2 p.2 p.2 w)‖^2 / 2
         (∀ w, E (g p) ≤ E w) ∧ (∀ w, E w = E (g p) ↔ w = g p)) ∧
        ∃ h : AnalyticAt ℝ (fun t => g (t,p.2)) p.1,
          ∃ W : SpectralLogData (Coefficients p.1) (At p.1),
          W.w = ofReal _ h ∧ Transcendental (Coefficients p.1) W.w ∧
            IsAlgebraic (Coefficients p.1)⟮W.R⟯ W.w ∧
            GermJet.Rep (W.lX^2 + W.lY^2) (fun t => Stationarity.energy t p.2 (g (t,p.2)) / 2) := by
  obtain ⟨g, hg, hg0, hm⟩ := minimizing_germs
  obtain ⟨g', _, _, hmin⟩ := Stationarity.analytic_minimizer
  refine ⟨g,hg,hg0,?_⟩
  have ht : ∀ᶠ p : ℝ × ℝ in 𝓝 (8,0), 2 < p.1 :=
    continuousAt_const.eventually_lt continuous_fst.continuousAt (by norm_num)
  filter_upwards [hm.eventually_nhds, hmin, ht.eventually_nhds, RatioRecovery.nearby_ratio_separation.eventually_nhds, eventually_spectral_curve, Stationarity.eventually_regular.eventually_nhds,
    SpectralEnergy.eventually_witness_energy] with p hmn hmin htn htrial hcurve hreg henergy he
  obtain ⟨hglob, d, hx, hy, hn, hL, hM, hs, hv⟩ := hmn.self_of_nhds he
  have unique := (hmin he).2.2.1
  have heq : g p = g' p := (unique _).1 (le_antisymm (hglob _) ((hmin he).2.1 _))
  have hF (w : ℝ) : ‖cfc Real.log (diagonalLift p.1 2 p.2 p.2 w)‖ ^ 2 / 2 =
      Stationarity.energy p.1 p.2 w :=
    (SpectralEnergy.logEnergy_eq_frobenius _).symm.trans (henergy w)
  refine ⟨⟨fun w => by dsimp only; rw [hF, hF]; exact hglob w,
    fun w => by dsimp only; rw [hF, hF, heq]; exact unique w⟩, d.gauge, ?_⟩
  have ht : 0 < p.1 := lt_trans (by norm_num) htn.self_of_nhds
  have hpath : ContinuousAt (fun t : ℝ => (t,p.2)) p.1 := by fun_prop
  have regular : ∀ᶠ t in 𝓝 p.1, 2 < Stationarity.lowRoot t p.2 (g (t,p.2)) ∧
      Stationarity.lowRoot t p.2 (g (t,p.2)) < Stationarity.highRoot t p.2 (g (t,p.2)) := by
    filter_upwards [hpath.tendsto.eventually hreg] with t h
    obtain ⟨h₁,h₂,h₃⟩ := h (g (t,p.2))
    exact ⟨h₁,h₂.trans h₃⟩
  obtain ⟨W, w_eq, r_eq, lx_eq, ly_eq, w_trans⟩ := branch_spectral_data d ht regular (hcurve g d he)
    hx hy hn hL hM hs hv
  have hlogs : GermJet.Rep (W.lX^2 + W.lY^2)
      (fun t => Stationarity.energy t p.2 (g (t,p.2)) / 2) := by
    rw [lx_eq, ly_eq]
    have rx : GermJet.Rep d.L (Real.log ∘ Stationarity.branchX g p.2) := rfl
    have ry : GermJet.Rep d.M (Real.log ∘ Stationarity.branchY g p.2) := rfl
    simp only [Stationarity.energy, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact GermJet.rep_add (GermJet.rep_pow rx 2) (GermJet.rep_pow ry 2)
  refine ⟨W,w_eq,w_trans,?_,hlogs⟩
  rw [w_eq,r_eq]
  apply GermJet.ratio_recovers_germ ht d.gauge d.ratio ((hpath.tendsto.eventually htrial).mono (fun _ hh => hh he)) _
    (mem_adjoin_simple_self (Coefficients p.1) d.R)
  filter_upwards [regular, hpath.tendsto.eventually htn, hpath.tendsto.eventually hmn] with t reg ht' hm'
  have min : IsLocalMin (Stationarity.energy t p.2) (g (t,p.2)) := Eventually.of_forall (hm' he).1
  exact RatioRecovery.ratio_identity_at_critical ht' he reg.1 reg.2 min.deriv_eq_zero

/-- The minimizing coordinate of the actual matrix energy supplies spectral
logarithm data. It is transcendental over the algebraic endpoint germs, and
algebraic over the field obtained by adjoining the stationary log ratio. -/
theorem minimizing_spectral_data :
    ∃ g : (ℝ × ℝ) → ℝ, AnalyticAt ℝ g (8,0) ∧ g (8,0) = 0 ∧
      ∀ᶠ p : ℝ × ℝ in 𝓝 (8,0), p.2 ≠ 0 →
        (let E := fun w => ‖cfc Real.log (diagonalLift p.1 2 p.2 p.2 w)‖^2 / 2
         (∀ w, E (g p) ≤ E w) ∧ (∀ w, E w = E (g p) ↔ w = g p)) ∧
        ∃ h : AnalyticAt ℝ (fun t => g (t,p.2)) p.1,
          ∃ W : SpectralLogData (Coefficients p.1) (At p.1),
          W.w = ofReal _ h ∧ Transcendental (Coefficients p.1) W.w ∧
            IsAlgebraic (Coefficients p.1)⟮W.R⟯ W.w := by
  obtain ⟨g,hg,h₀,hs⟩ := minimizing_spectral_energy
  refine ⟨g,hg,h₀,?_⟩
  filter_upwards [hs] with p hp he
  obtain ⟨hm,h,W,hw,ht,hr,_⟩ := hp he
  exact ⟨hm,h,W,hw,ht,hr⟩

/-- For the concrete family near (8,0), every finite tower of differential
extensions of ordinary transcendence degree at most one misses the germ of
the unique minimizing fiber coordinate even after algebraic extension.
The coefficient field already contains every algebraic germ over ℂ(t). -/
theorem rank_one_obstruction_over_algebraic_germs :
    ∃ g : (ℝ × ℝ) → ℝ, AnalyticAt ℝ g (8,0) ∧ g (8,0) = 0 ∧
      ∀ᶠ p : ℝ × ℝ in 𝓝 (8,0), p.2 ≠ 0 →
        (let E := fun w => ‖cfc Real.log (diagonalLift p.1 2 p.2 p.2 w)‖^2 / 2
         (∀ w, E (g p) ≤ E w) ∧ (∀ w, E w = E (g p) ↔ w = g p)) ∧
        ∃ h : AnalyticAt ℝ (fun t => g (t,p.2)) p.1,
          ∀ F : IntermediateField (Coefficients p.1) (At p.1), RankOneTower F →
            Transcendental F (ofReal (fun t => g (t,p.2)) h) := by
  obtain ⟨g,ha,hg,hn⟩ := minimizing_spectral_data
  refine ⟨g,ha,hg,?_⟩
  filter_upwards [hn] with p hp he
  obtain ⟨hm,h,W,hw,base,_⟩ := hp he
  exact ⟨hm,h,fun _ tower => hw ▸ transcendental_over_rank_one_tower W base tower⟩

/-- No finite tower starting at the rational endpoint parameter, whose differential
steps each have ordinary transcendence degree at most one, contains the minimizing
germ even after an algebraic extension. The minimization is over the full real
fiber of the explicit diagonal-covariance Gaussian witness. -/
theorem rank_one_endpoint_obstruction :
    ∃ g : (ℝ × ℝ) → ℝ, AnalyticAt ℝ g (8,0) ∧ g (8,0) = 0 ∧
      ∀ᶠ p : ℝ × ℝ in 𝓝 (8,0), p.2 ≠ 0 →
        (let E := fun w => ‖cfc Real.log (diagonalLift p.1 2 p.2 p.2 w)‖^2 / 2
         (∀ w, E (g p) ≤ E w) ∧ (∀ w, E w = E (g p) ↔ w = g p)) ∧
        ∃ h : AnalyticAt ℝ (fun t => g (t,p.2)) p.1,
          ∀ F : IntermediateField (RationalParameter p.1) (At p.1), RankOneTower F →
            Transcendental F (ofReal (fun t => g (t,p.2)) h) := by
  obtain ⟨g, ha, hg, hnear⟩ := rank_one_obstruction_over_algebraic_germs
  refine ⟨g,ha,hg,?_⟩
  filter_upwards [hnear] with p hp he
  obtain ⟨hm, h, ht⟩ := hp he
  exact ⟨hm, h, fun F tower => transcendental_of_closedStage
    (ht (closedStage F) tower.closedStage)⟩

end
end GaussianEndpoint
