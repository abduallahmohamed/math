# Independent review of the dust torus target

**Verdict.** An unconditional proof of `Dust.StationaryDustTorus` suffices mathematically for the [opening existence theorem](../ring-proof/ring.tex#L28) with noncircular flow. The statement uses global Cartesian coordinates and expresses positive mass through an asymptotic coefficient. The [ADM flux lemma](Ring/AdmFlux.lean) now supplies the surface formulation. The target alone does not certify every later claim in the manuscript.

**Closing review.** [Existence](Ring/Existence.lean) supplies FreeForceStep and applies the certificate. Independent Lean checks confirmed the exact proposition with no parameters and dependencies limited to propext, Classical.choice and Quot.sound. [Audit](Audit.lean) repeats the type and dependency checks.


## What the witness guarantees

| Paper requirement | Evidence and interpretation |
|---|---|
| Stationary smooth spacetime and Einstein dust | [Field.lean](Ring/Field.lean) uses four components indexed from time zero, with fields defined on all of spatial ℝ³. The time derivative vanishes by construction. The formulas for the connection, Ricci tensor, acceleration and divergence agree with the paper. Smooth symmetric metric, inverse, timelike time direction and positive spatial block give Lorentzian signature. The trace-reversed equation and conservation hold everywhere. Free fall holds on the closed support and weighted free fall follows from nonnegative density. |
| Symmetry and regular axis | [Star](Ring/Target.lean#L47) imposes the usual rotations on the whole spatial chart for the metric and density and on the support for velocity. The axis belongs to the smooth chart. Its transverse metric is isotropic by [axis_isotropic](Ring/AxisIsolation.lean) and positive by spacelikeness. Thus the angular norm squared divided by the squared coordinate radius times the radial metric component tends to one. [Star.axis_flatness](Ring/StarAxis.lean) proves this directly from Star using positivity of the radial basis norm. |
| Genuine matter and nested paths | [Tube](Ring/Target.lean#L27) embeds the closed label disk off the axis by a smooth injective map of full rank. Compactness gives a homeomorphism onto the image. Revolving it gives a solid torus. Density is globally smooth, positive exactly on the open disk swept around the axis, and zero elsewhere. Label circles bound nested subdisks. [Motion](Ring/Motion.lean) gives occupancy and the unique projected zero. [Laps](Ring/Laps.lean) gives positive periods and the correct coordinate-time projected velocity. |
| Angular momentum, smooth extension and completeness | Star imposes a single strictly positive axial momentum per particle, smooth velocity across the boundary, future unit normalization on the support, and a trajectory defined for every real proper time through each occupied or boundary point. [CompleteFlow](Ring/CompleteFlow.lean) supplies the construction. Stationarity allows arbitrary initial time. |

## Differences by severity

**Resolved for the ADM flux.** [Fields.Isolated](Ring/Target.lean#L40) requires uniform first-order asymptotics in the radial filter and positive spatial trace divided by six. The normalization is correct. Write \(A\) for the spatial block of the coefficient of the full metric, \(n=x/r\). The differentiated expansion gives

\[
r^2(\partial_j g_{ij}-\partial_i g_{jj})n^i
=\operatorname{tr}A-n^\mathsf{T}A n+o(1)
\]

uniformly on the unit sphere. Its second moments are \(4\pi\delta_{ij}/3\), so division of the limiting integral by \(16\pi\) gives \(\operatorname{tr}A/6>0\). The paper's factor \(\delta^2\) is already absorbed in this \(A\). The theorem `Dust.Star.adm_positive` proves positivity of this limit. There is no sign or factor mismatch.

**High if advertised beyond the opening theorem.** [The later sections](../ring-proof/ring.tex#L292) discuss a small-parameter family, the mass asymptotic, total Komar charge, completeness of arbitrary spacetime geodesics, a Newtonian virial calculation and a prime-rotation diagnostic. The existential target gives one witness and makes none of these additional assertions explicitly. In particular, positive specific axial momentum differs from a surface-charge calculation. The [paper's scope](../ring-proof/ring.tex#L356) permits toroidal topology and meridional circulation. The target cannot establish existence in the restricted circular class.

**Low for the opening theorem.** The auxiliary velocity in vacuum is globally smooth but its normalization and rotational covariance are required only on the closed support. This suffices for the stated smooth extension. A claim of a globally unit, axisymmetric vacuum extension would require a separate argument. The auxiliary scalar rate is positive on the disk, with no explicit smoothness requirement. The physical velocity itself is smooth and the projected lap identity only uses the constant rate along each circle.
