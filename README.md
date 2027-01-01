# Explicit-Exponent Logarithmic Stability for 3D Calderón Conductivities with `γ − 1 ∈ W^{1,2}(ℝ³)` and an Order-`s` Translation Modulus on `∇ log √γ` (Lean 4.36.0)

Standalone, axiom-clean Lean 4.36.0 + Mathlib formalization of **explicit-exponent logarithmic stability in the 3D Calderón problem for bounded conductivities `γ` with `γ − 1 ∈ W^{1,2}(ℝ³)`, `γ = 1` outside a ball, and an order-`s` `L²` first-difference modulus on the log-gradient `a = ∇ log √γ = ∇γ / (2γ)`**.

Throughout, `a_j = ∇ log √γ_j = dγ_j / (2γ_j)` (Lean: `habA γ_j dγ_j`), where `dγ_j` is the weak gradient of `γ_j`. This single normalization is used in the energy bound, the translation modulus, and the conclusion.

**Admissible conductivities** (Lean: `IsHabConductivityW12 γ dγ c C R`): `γ : ℝ³ → ℝ` and `dγ : ℝ³ → ℝ³` measurable, `0 < c ≤ γ ≤ C`, `γ(x) = 1` and `dγ(x) = 0` for `‖x‖ > R`, `dγ ∈ L²(ℝ³)`, and `dγ` is the weak (distributional) gradient of `γ`. Since `γ − 1` is bounded and supported in `B̄_R`, these conditions say exactly that `γ − 1 ∈ W^{1,2}(ℝ³)` (equivalently, `γ ∈ W^{1,2}_loc(ℝ³)` with `γ = 1` outside `B_R`); `γ` itself is not in `L²(ℝ³)`.

1. **`rough_w12_calderon_log_stability_3d`**: For every `0 < s ≤ 1`, `M ≥ 0`, `Ā ≥ 0`, constants `c, C, R`, and cube side `L > 0` with `L ≥ 2(R + 2)`, there exist constants `C₀, δ₀` with `δ₀ > 0` (independent of `γ₁, γ₂`, and `δ`) such that for any two admissible conductivities `γ₁, γ₂` satisfying
   - the energy bound `∫ ‖a_j‖² ≤ Ā`,
   - the explicit first-difference translation modulus `∫ ‖a_j(x − z) − a_j(x)‖² dx ≤ (M ‖z‖^s)²` for all `z ∈ ℝ³`,
   - and `δ`-closeness of their measurable weak `H¹(Q_L)` Dirichlet-to-Neumann pairings (`HasWeakH1MeasDtNDistLe L (γ₁ I) (γ₂ I) δ`, i.e. `|B_{γ₁}(U₁, H) − B_{γ₂}(U₂, H)| ≤ δ ‖G‖ ‖H‖` for all `G, H ∈ H¹(Q_L)` and weak solutions `U_j` with `U_j − G ∈ H¹₀(Q_L)`), where `0 < δ ≤ δ₀`,

   we have
   `exp(−K) ∫ ‖a₁ − a₂‖² ≤ C₀ (log (1 / δ))^{−(s³ / 576)}`, with `K = energyK c C c C = 2(|log c| + |log C|)`.
2. **`rough_w12_calderon_log_stability_nonlipschitz_betaW_3d`**: For the pair `(γ₁, γ₂) = (1, β_W)`, `β_W(x) = 1 + ψ_W(x) ‖x‖^{1/2} / 4` (with `ψ_W` a smooth bump equal to `1` on `B_{1/2}` and `0` outside `B_1`, and weak gradient `dφ_W`), the theorem asserts exactly these four conclusions:
   1. **non-Lipschitzness:** for every `K` there are `x, y` with `K ‖x − y‖ < |β_W(x) − β_W(y)|`;
   2. **positive log-gradient separation:** `0 < ∫ ‖∇ log √1 − ∇ log √β_W‖² = ∫ ‖a_{β_W}‖²`;
   3. **stability estimate:** there exist `C₀, δ₀ > 0` such that for all `0 < δ ≤ δ₀`, `δ`-closeness of the weak `H¹(Q_6)` DtN pairings implies `exp(−energyK 1 (5/4) 1 (5/4)) ∫ ‖a₁ − a_{β_W}‖² ≤ C₀ (log (1 / δ))^{−1/4608}` (`s = 1/2`, `s³/576 = 1/4608`);
   4. **small-error DtN separation:** there exists `δ₁ > 0` such that for all `0 < δ ≤ δ₁` the weak `H¹(Q_6)` DtN pairings of `1` and `β_W` are **not** `δ`-close.

> **Supporting results (not part of the comparator statements):** The facts that `1` and `β_W` are admissible with `c = 1`, `C = 5/4`, `R = 1` and that `∇ log √β_W` satisfies the order-`1/2` translation modulus are proved as separate library lemmas (`betaW_habConductivityW12`, `one_habConductivityW12'`, `habA_betaW_modulus` in `MathlibExt/Analysis/Scattering/`) and are used inside the proof of conclusion 3. Hölder-`1/2` continuity of `β_W` is informal context only and is not asserted by any selected theorem.

> **Scope notes:** (1) **Regularity class.** The admissible class is described by the explicit first-difference condition `‖a_j(· − z) − a_j‖₂ ≤ M ‖z‖^s` on `a_j = ∇ log √γ_j`, for the full range `0 < s ≤ 1`; this is stronger than bare `γ_j − 1 ∈ W^{1,2}`. For `0 < s < 1` it is equivalent (given `a_j ∈ L²`) to `a_j ∈ B^s_{2,∞}(ℝ³)`. At the endpoint `s = 1` it is an order-one bound on *first* differences, which is equivalent to `a_j ∈ W^{1,2}(ℝ³)` and is strictly stronger than `a_j ∈ B^1_{2,∞}(ℝ³)` (whose standard definition uses second differences); the Besov shorthand should not be read as the admissible class at `s = 1`. By 3D Besov embedding (`B^s_{2,∞}(ℝ³) ↪ L³(ℝ³)` for `s > 1/2`), for `s ∈ (1/2, 1]` the class lies in Haberman's `W^{1,3}` setting; only `0 < s ≤ 1/2` can leave it. (2) **Witness regularity (informal context).** `β_W ∉ W^{1,∞}(ℝ³)` (conclusion 1) and `β_W ∉ W^{2,2}(ℝ³)`, while `‖∇β_W(x)‖ ~ ‖x‖^{−1/2}` lies in `L^p(B_{1/2})` for all `p < 6`, so `β_W ∈ W^{1,3}_loc`; no witness outside `W^{1,3}` is constructed here. (3) **Constants, norm & domain.** The exponent `s³ / 576` is explicit while `C₀, δ₀` are only shown to exist; the bound controls `‖∇ log √γ₁ − ∇ log √γ₂‖₂²` (`= ¼ ‖∇(log γ₁ − log γ₂)‖₂²`), not `‖γ₁ − γ₂‖₂`, from weak `H¹(Q_L)` DtN data on a cube with collar `L ≥ 2(R + 2)` around `supp(γ_j − 1) ⊆ B̄_R`.

## Verification

```bash
python3 check.py
lake build Palomar.Challenge
```
