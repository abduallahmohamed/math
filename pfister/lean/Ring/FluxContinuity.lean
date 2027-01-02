import Ring.FluxModel

noncomputable section
namespace Dust.Spectral

private abbrev JetPair := fluxCoeff × fluxData

@[fun_prop] private theorem d_cont (a b : Index) :
    Continuous (fun p : JetPair => jetD p.2 a b) := by
  refine Fin.cases continuous_const (fun i => ?_) a
  exact (PiLp.continuous_apply 2 (fun _ : Index => ℝ) b).comp
    ((continuous_apply i).comp continuous_snd.snd)

@[fun_prop] private theorem cov_cont (a b : Index) :
    Continuous (fun p : JetPair => jetCov p.1 p.2 a b) := by
  unfold jetCov
  fun_prop

@[fun_prop] private theorem sym_cont (a b : Index) :
    Continuous (fun p : JetPair => jetSym p.1 p.2 a b) := by
  simp only [jetSym, Matrix.of_apply]
  fun_prop

@[fun_prop] private theorem lift_cont (a b : Index) :
    Continuous (fun p : JetPair => jetLift p.1 p.2 a b) := by
  unfold jetLift matContract
  fun_prop

@[fun_prop] private theorem flux_cont (i : Fin 3) :
    Continuous (fun p : JetPair => jetFlux p.1 p.2 i) := by
  unfold jetFlux
  apply (PiLp.continuous_toLp 2 (fun _ : Index => ℝ)).comp
  apply continuous_pi
  intro b
  split <;> fun_prop

@[fun_prop] private theorem source_cont :
    Continuous (fun p : JetPair => jetSource p.1 p.2) := by
  unfold jetSource
  apply (PiLp.continuous_toLp 2 (fun _ : Index => ℝ)).comp
  apply continuous_pi
  intro b
  fun_prop

theorem jetError_cont : Continuous (fun p : fluxCoeff × fluxData => jetError p.1 p.2) := by
  unfold jetError
  fun_prop

theorem jetEnergy_cont : Continuous jetEnergy := by
  unfold jetEnergy
  fun_prop

end Dust.Spectral
