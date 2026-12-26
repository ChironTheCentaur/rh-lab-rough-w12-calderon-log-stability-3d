# Explicit-Exponent Logarithmic Stability for `W^{1,2}` 3D Calderón Conductivities with an Order-`s` Translation Modulus (Lean 4.36.0)

Standalone, axiom-clean Lean 4.36.0 + Mathlib formalization of **explicit-exponent logarithmic stability for `W^{1,2}` conductivities with an order-`s` `L²` log-gradient translation modulus in the 3D Calderón problem**:

1. **`rough_w12_calderon_log_stability_3d`**: For every `0 < s ≤ 1`, bounds `c, C, R, Ā, M`, and cube side `L ≥ 2(R + 2)`, there exist uniform existential constants `C₀, δ₀` (`0 < δ₀`, independent of `γ₁, γ₂`) such that any two `W^{1,2}` conductivities `γ₁, γ₂ ∈ [c, C]` equal to `1` off `B_R` with `‖a_j‖₂² ≤ Ā` (`a_j = ∇ log √γ_j`), `L²` translation modulus `‖a_j(· - z) - a_j‖₂ ≤ M ‖z‖^s`, and `δ`-close measurable weak `H¹(Q_L)` DtN pairings (`0 < δ ≤ δ₀`) satisfy
   `exp(-K) ∫ ‖a₁ - a₂‖² ≤ C₀ (log (1 / δ))^{-(s^3 / 576)}`.
2. **`rough_w12_calderon_log_stability_nonlipschitz_betaW_3d`**: Explicit application to `(1, β_W)` where `β_W(x) = 1 + ψ_W(x) ‖x‖^{1/2} / 4` is **not Lipschitz** (Hölder-`1/2`, `s = 1/2`, rate `(log (1 / δ))^{-1/4608}`), with strictly positive `L²` log-gradient separation and non-closeness of weak DtN data for small `δ > 0`.

> **Scope notes:** (1) **Regularity class (not bare `W^{1,2}`):** Requires the global `L²` translation modulus `‖a_j(· - z) - a_j‖₂ ≤ M ‖z‖^s` (`0 < s ≤ 1`) on `a_j = ∇ log √γ_j` (Nikolskii–Besov `log γ_j ∈ B^{1+s}_{2,∞}(ℝ³)` for `0 < s < 1`, and `W^{2,2}` for `s = 1`). By 3D Besov embedding (`B^s_{2,∞}(ℝ³) ↪ L³(ℝ³)` for `s > 1/2`), for `s ∈ (1/2, 1]` this class embeds into Haberman's `W^{1,3}(ℝ³)` class; only `0 < s ≤ 1/2` extends outside `W^{1,3}(ℝ³)`. (2) **Witness regularity:** `β_W` (`s = 1/2`) satisfies `β_W ∉ W^{1,∞}(ℝ³)` and `β_W ∉ W^{2,2}(ℝ³)`, while `‖∇β_W(x)‖ ~ ‖x‖^{-1/2} ∈ L^p(B_{1/2})` for all `p < 6` (so `β_W ∈ W^{1,3}(ℝ³)`; no witness outside `W^{1,3}` is constructed here). (3) **Constants, norm & domain:** The rate exponent `s³ / 576` is explicit while `C₀, δ₀` are existential; the bound controls `‖∇ log √γ₁ - ∇ log √γ₂‖₂²` (`= ¼ ‖∇(log γ₁ - log γ₂)‖₂²`), not `‖γ₁ - γ₂‖₂`, from weak `H¹(Q_L)` DtN data on a cube with collar `L ≥ 2(R + 2)` around `supp(γ_j - 1) ⊆ B̄_R`.

## Verification

```bash
python3 check.py
lake build Palomar.Challenge
```
