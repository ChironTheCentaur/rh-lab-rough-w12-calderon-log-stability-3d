# Unconditional Quantitative Logarithmic Stability for Rough `W^{1,2}` 3D Calderón Conductivities (Lean 4.36.0)

Standalone, axiom-clean Lean 4.36.0 + Mathlib formalization of **unconditional quantitative logarithmic stability for rough `W^{1,2}` conductivities in the 3D Calderón problem**:

1. **`rough_w12_calderon_log_stability_3d`**: For every `0 < s ≤ 1`, bounds `c, C, R, Ā, M`, and cube side `L ≥ 2(R + 2)`, there exist uniform constants `C₀, δ₀ > 0` such that any two rough `W^{1,2}` conductivities `γ₁, γ₂ ∈ [c, C]` equal to `1` off `B_R` with `‖a_j‖₂² ≤ Ā` (`a_j = ∇ log √γ_j`), `L²` translation modulus `‖a_j(· - z) - a_j‖₂ ≤ M ‖z‖^s`, and `δ`-close measurable weak `H¹(Q_L)` DtN pairings (`0 < δ ≤ δ₀`) satisfy
   `exp(-K) ∫ ‖a₁ - a₂‖² ≤ C₀ (log (1 / δ))^{-(s^3 / 576)}`.
2. **`rough_w12_calderon_log_stability_nonlipschitz_betaW_3d`**: Explicit application to `(1, β_W)` where `β_W(x) = 1 + ψ_W(x) ‖x‖^{1/2} / 4` is **not Lipschitz** (Hölder-`1/2`, `s = 1/2`, rate `(log (1 / δ))^{-1/4608}`), with strictly positive `L²` log-gradient separation and non-closeness of weak DtN data for small `δ > 0`.

## Verification

```bash
python3 check.py
lake build Palomar.Challenge
```
