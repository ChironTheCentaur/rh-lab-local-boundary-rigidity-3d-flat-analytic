# Unconditional 3D Local Boundary Rigidity: Flat Cube & Real-Analytic Strictly Convex Boundary (Lean 4.36.0)

Standalone, axiom-clean Lean 4.36.0 + Mathlib formalization uniting two unconditional 3D local Riemannian boundary rigidity landmarks (with zero auxiliary named hypotheses):

1. **`local_boundary_rigidity_flat_cube_final`** — **Burago–Ivanov (2010, *Ann. of Math.* 171)** flat-cube local boundary rigidity: for `0 < r < ρ < L/2` and `6L ≤ R`, there exists `δ > 0` such that any smooth metric `g = G⁻¹` equal to `I` outside `closedBall 0 r` with `‖D^k(G - I)‖ ≤ δ` (`k ≤ 18`) and equal `C¹`-curve boundary distances on `∂Q_L` to the Euclidean metric satisfies `pullbackMetric Φ g = 1` for a smooth diffeomorphism `Φ : ℝ³ ≃ₜ ℝ³` fixing `ℝ³ \ closedBall 0 r`.
2. **`local_boundary_rigidity_flat_cube_final_nonvacuous`** — Non-trivial shear witness (`∃ x, g x ≠ 1`) discharging every hypothesis of `local_boundary_rigidity_flat_cube_final` with the theorem's own `δ > 0`.
3. **`local_boundary_rigidity_real_analytic_3d`** — **Lassas–Sharafutdinov–Uhlmann (2003, *Math. Ann.* 325) / Stefanov–Uhlmann–Vasy (2021, *Ann. of Math.* 194, Thm 1.1(i))**: equal local `C¹`-curve boundary distances near a strictly convex boundary point `(0, y)` (with strict convexity of `g` near `y` and of `gh` at `y`, no chord-minimizing hypothesis assumed) and real-analyticity of both boundary-normal tangential blocks force the boundary-normal metric pullbacks to agree on a neighborhood of `(y, 0)`.
4. **`local_boundary_rigidity_real_analytic_consistency_witness`** — Discharges all hypotheses of `local_boundary_rigidity_real_analytic_3d` on the concrete real-analytic metric `wg = dx₀² + (2 - x₀/(1+x₀²))(dx₁² + dx₂²)`.

## Verification

```bash
python3 check.py
lake build Palomar.Challenge
```
