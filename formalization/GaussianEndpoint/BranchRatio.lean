import GaussianEndpoint.BranchGerms
import GaussianEndpoint.GermArithmetic
import GaussianEndpoint.SpectralEnergy

/-! The stationary ratio is rational in the fiber parameter, reciprocal
spectral arguments and base functions after replacing each square-root gap by
twice the corresponding reciprocal argument minus its spectral root. -/
namespace GaussianEndpoint.BranchGerms
open MeromorphicGerm Stationarity SpectralEnergy Filter
open scoped Topology
noncomputable section

theorem Data.ratio_mem {g a e} (d : Data g a e) (F : IntermediateField ℂ (At a))
    (time : RepresentsIn F id) (scale : RepresentsIn F (fun t => Real.sqrt (2*t)))
    (hw : d.w ∈ F) (hX : d.X ∈ F) (hY : d.Y ∈ F)
    (regular : ∀ᶠ t in 𝓝 a, 2 < lowRoot t e (g (t,e)) ∧
      lowRoot t e (g (t,e)) < highRoot t e (g (t,e))) : d.R ∈ F := by
  let w := fun t : ℝ => g (t,e)
  let x := fun t => highRoot t e (w t)
  let y := fun t => lowRoot t e (w t)
  let U := branchX g e
  let V := branchY g e
  have u : RepresentsIn F U := RepresentsIn.of_mem hX
  have v : RepresentsIn F V := RepresentsIn.of_mem hY
  have rx : RepresentsIn F x := (u.add u.inv).congr (regular.mono fun t h =>
    (spectralArgument_reciprocal (h.1.trans h.2)).2)
  have ry : RepresentsIn F y := (v.add v.inv).congr (regular.mono fun t h =>
    (spectralArgument_reciprocal h.1).2)
  have gap (r : ℝ) : 2 * spectralArgument r - r = Real.sqrt (r^2-4) := by
    unfold spectralArgument
    ring
  have gx : RepresentsIn F (fun t => Real.sqrt ((x t)^2-4)) :=
    (((RepresentsIn.const F 2).mul u).sub rx).congr (Eventually.of_forall fun t => gap (x t))
  have gy : RepresentsIn F (fun t => Real.sqrt ((y t)^2-4)) :=
    (((RepresentsIn.const F 2).mul v).sub ry).congr (Eventually.of_forall fun t => gap (y t))
  have rw' : RepresentsIn F w := RepresentsIn.of_mem hw
  have s : RepresentsIn F (fun t => sumSlope t (w t)) :=
    ((RepresentsIn.const F 2).mul rw').div scale
  have a₁ := (RepresentsIn.const F 1).div time
  have c := RepresentsIn.const F (1/2)
  have p : RepresentsIn F (fun t => productSlope t e (w t)) :=
    ((a₁.sub c).mul (RepresentsIn.const F (e^2))).add
      (((RepresentsIn.const F 2).mul (a₁.add c)).mul rw')
  have dx := (((rx.mul s).sub p).div (rx.sub ry)).div gx
  have dy := ((p.sub (ry.mul s)).div (rx.sub ry)).div gy
  apply RepresentsIn.mem (f := branchR g e) _ d.ratio
  apply (((RepresentsIn.const F 0).sub dy).div dx).congr
  exact Eventually.of_forall (fun t => by simp [branchR, algebraicRatio, w, x, y])

end
end GaussianEndpoint.BranchGerms
