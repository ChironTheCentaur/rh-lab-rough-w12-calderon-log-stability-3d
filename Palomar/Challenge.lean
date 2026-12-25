/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import Mathlib

/-!
# Challenge: Unconditional Quantitative Logarithmic Stability for Rough `W^{1,2}` 3D Calderón Conductivities
-/

set_option autoImplicit false
@[expose] public section

noncomputable section
namespace RoughW12CalderonLogStability3DChallenge
open MeasureTheory Metric Set Matrix Real
open scoped BigOperators RealInnerProductSpace

abbrev Rd (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev R3 := EuclideanSpace ℝ (Fin 3)
abbrev b3 : OrthonormalBasis (Fin 3) ℝ R3 := EuclideanSpace.basisFun (Fin 3) ℝ
abbrev AnisoMatR (d : ℕ) := Rd d → Matrix (Fin d) (Fin d) ℝ

def boxCoordEquiv {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) : (Fin d → ℝ) ≃ᵐ Rd d :=
  (MeasurableEquiv.toLp 2 (Fin d → ℝ)).trans b.repr.symm.toHomeomorph.toMeasurableEquiv
def boxCube (d : ℕ) (L : ℝ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun _ : Fin d => Set.Ioc (-L / 2) (L / 2)
def boxPoint {m : ℕ} (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1))) (j : Fin (m + 1))
    (t : ℝ) (y : Fin m → ℝ) : Rd (m + 1) :=
  boxCoordEquiv b (j.insertNth t y)
def boxSetND {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (L : ℝ) : Set (Rd d) :=
  {x : Rd d | ∀ j : Fin d, ⟪b j, x⟫ ∈ Set.Ioc (-L / 2) (L / 2)}
noncomputable def gradVec {d : ℕ} (u : Rd d → ℝ) (x : Rd d) : Fin d → ℝ :=
  fun i => fderiv ℝ u x (EuclideanSpace.single i 1)
def VanishesBoxBdryR (L : ℝ) (e : R3 → ℝ) : Prop :=
  ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
    e (boxPoint b3 j (L / 2) y) = 0 ∧ e (boxPoint b3 j (-L / 2) y) = 0

noncomputable abbrev μBox3 (L : ℝ) : Measure R3 := volume.restrict (boxSetND b3 L)
noncomputable abbrev H1Ambient (L : ℝ) := Lp (EuclideanSpace ℝ (Fin 4)) 2 (μBox3 L)

noncomputable def jet4 (u : R3 → ℝ) (x : R3) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (fun k : Fin 4 => Fin.cases (u x) (fun j : Fin 3 => gradVec u x j) k)
def IsH1Jet (L : ℝ) (u : R3 → ℝ) (U : H1Ambient L) : Prop :=
  (U : R3 → EuclideanSpace ℝ (Fin 4)) =ᵐ[μBox3 L] jet4 u

def H1Box3 (L : ℝ) : Set (H1Ambient L) :=
  { U : H1Ambient L |
    ∀ (φ : R3 → ℝ), ContDiff ℝ 2 φ → VanishesBoxBdryR L φ → ∀ j : Fin 3,
      ∫ x, ((U x : EuclideanSpace ℝ (Fin 4)) 0 * gradVec φ x j +
            (U x : EuclideanSpace ℝ (Fin 4)) j.succ * φ x) ∂(μBox3 L) = 0 }

def H10Box3 (L : ℝ) : Set (H1Ambient L) :=
  closure { U : H1Ambient L |
    ∃ (e : R3 → ℝ), ContDiff ℝ 2 e ∧ VanishesBoxBdryR L e ∧ IsH1Jet L e U }

noncomputable def h1AnisoBilin (L : ℝ) (A : AnisoMatR 3) (U V : H1Ambient L) : ℝ :=
  ∫ x, dotProduct (fun i : Fin 3 => (U x : EuclideanSpace ℝ (Fin 4)) i.succ)
    ((A x).mulVec (fun j : Fin 3 => (V x : EuclideanSpace ℝ (Fin 4)) j.succ)) ∂(μBox3 L)

def IsWeakH1AnisoHarmonic (L : ℝ) (A : AnisoMatR 3) (U : H1Ambient L) : Prop :=
  U ∈ H1Box3 L ∧ ∀ E ∈ H10Box3 L, h1AnisoBilin L A U E = 0

noncomputable def isoMat3 (γ : R3 → ℝ) : AnisoMatR 3 :=
  fun x => γ x • (1 : Matrix (Fin 3) (Fin 3) ℝ)

def HasWeakH1MeasDtNDistLe (L : ℝ) (A₁ A₂ : AnisoMatR 3) (δ : ℝ) : Prop :=
  ∀ G H U₁ U₂ : H1Ambient L,
    G ∈ H1Box3 L → H ∈ H1Box3 L →
    IsWeakH1AnisoHarmonic L A₁ U₁ → U₁ - G ∈ H10Box3 L →
    IsWeakH1AnisoHarmonic L A₂ U₂ → U₂ - G ∈ H10Box3 L →
    |h1AnisoBilin L A₁ U₁ H - h1AnisoBilin L A₂ U₂ H| ≤ δ * ‖G‖ * ‖H‖

def HasWeakGrad (f : R3 → ℝ) (a : R3 → R3) : Prop :=
  ∀ g : R3 → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g → HasCompactSupport g → ∀ v : R3,
    ∫ x, f x * fderiv ℝ g x v = -∫ x, ⟪a x, v⟫ * g x

def IsHabConductivityW12 (γ : R3 → ℝ) (dγ : R3 → R3) (c C R : ℝ) : Prop :=
  Measurable γ ∧ Measurable dγ ∧ 0 < c ∧ (∀ x, c ≤ γ x) ∧ (∀ x, γ x ≤ C) ∧
    (∀ x, R < ‖x‖ → γ x = 1) ∧ (∀ x, R < ‖x‖ → dγ x = 0) ∧
    MemLp dγ 2 volume ∧ HasWeakGrad γ dγ

noncomputable def habA (γ : R3 → ℝ) (dγ : R3 → R3) (x : R3) : R3 := (2 * γ x)⁻¹ • dγ x
noncomputable def dA (γ₁ : R3 → ℝ) (dγ₁ : R3 → R3) (γ₂ : R3 → ℝ) (dγ₂ : R3 → R3) (x : R3) : R3 :=
  habA γ₁ dγ₁ x - habA γ₂ dγ₂ x
noncomputable def energyK (c₁ C₁ c₂ C₂ : ℝ) : ℝ :=
  (|Real.log c₁| + |Real.log C₁|) + (|Real.log c₂| + |Real.log C₂|)
def rateTheta (s : ℝ) : ℝ := s ^ 3 / 576

noncomputable def psiW : ContDiffBump (0 : R3) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
noncomputable def betaW (x : R3) : ℝ := 1 + psiW x * ‖x‖ ^ (1 / 2 : ℝ) / 4
noncomputable def dphiW (x : R3) : R3 :=
  (1 / 4 : ℝ) • (‖x‖ ^ (1 / 2 : ℝ) • gradient psiW x +
    (psiW x * (1 / 2) * ‖x‖ ^ (-3 / 2 : ℝ)) • x)

/-- **Unconditional Quantitative Logarithmic Stability for Rough `W^{1,2}` 3D Calderón Conductivities:**
Fix `c, C, R`, cube side `L ≥ 2(R + 2)`, `Ā ≥ 0`, `M ≥ 0`, and Besov smoothness `0 < s ≤ 1`.
There exist uniform constants `C₀, δ₀ > 0` (independent of the conductivities) such that for every
pair of rough `W^{1,2}` conductivities `(γ₁, dγ₁), (γ₂, dγ₂)` with `c ≤ γ_j ≤ C`, `γ_j = 1` outside
`B_R`, `‖a_j‖₂² ≤ Ā` (`a_j = ∇ log √γ_j`), and `L²` translation modulus `‖a_j(· - z) - a_j‖₂ ≤ M ‖z‖^s`
whose measurable weak `H¹(Q_L)` DtN pairings are `δ`-close (`0 < δ ≤ δ₀`):
`exp(-energyK c C c C) * ∫ ‖a₁ - a₂‖² ≤ C₀ * (log (1 / δ))^{-(s^3 / 576)}`. -/
theorem rough_w12_calderon_log_stability_3d {c C R M s Abar L : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hM : 0 ≤ M) (hAbar : 0 ≤ Abar) (hL : 0 < L) (hLR : 2 * (R + 2) ≤ L) :
    ∃ C₀ δ₀ : ℝ, 0 < δ₀ ∧ ∀ (γ₁ γ₂ : R3 → ℝ) (dγ₁ dγ₂ : R3 → R3),
      IsHabConductivityW12 γ₁ dγ₁ c C R → IsHabConductivityW12 γ₂ dγ₂ c C R →
      (∫ y, ‖habA γ₁ dγ₁ y‖ ^ 2) ≤ Abar → (∫ y, ‖habA γ₂ dγ₂ y‖ ^ 2) ≤ Abar →
      (∀ z : R3, ∫⁻ x, ENNReal.ofReal (‖habA γ₁ dγ₁ (x - z) - habA γ₁ dγ₁ x‖ ^ 2) ≤
        ENNReal.ofReal ((M * ‖z‖ ^ s) ^ 2)) →
      (∀ z : R3, ∫⁻ x, ENNReal.ofReal (‖habA γ₂ dγ₂ (x - z) - habA γ₂ dγ₂ x‖ ^ 2) ≤
        ENNReal.ofReal ((M * ‖z‖ ^ s) ^ 2)) →
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      HasWeakH1MeasDtNDistLe L (isoMat3 γ₁) (isoMat3 γ₂) δ →
      Real.exp (-energyK c C c C) * ∫ x, ‖dA γ₁ dγ₁ γ₂ dγ₂ x‖ ^ 2 ≤
        C₀ * Real.log (1 / δ) ^ (-rateTheta s) := by
  sorry

/-- **Application to a Concrete Non-Lipschitz Hölder-`1/2` Pair `(1, β_W)` (`s = 1/2`):**
`β_W(x) = 1 + ψ_W(x) ‖x‖^{1/2} / 4` is not Lipschitz for any `K`, satisfies `W^{1,2}` with `s = 1/2`
(`rateTheta (1/2) = 1/4608`), has strictly positive `L²` log-gradient separation `∫ ‖a₁ - a₂‖² > 0`,
satisfies the explicit logarithmic stability estimate on `Q_6`, and therefore its weak `H¹(Q_6)` DtN
map cannot be `δ`-close to that of `γ = 1` for sufficiently small `δ > 0`. -/
theorem rough_w12_calderon_log_stability_nonlipschitz_betaW_3d :
    (∀ K : ℝ, ∃ x y : R3, K * dist x y < |betaW x - betaW y|) ∧
    (0 < ∫ x, ‖dA (fun _ => (1 : ℝ)) (fun _ => (0 : R3)) betaW dphiW x‖ ^ 2) ∧
    (∃ C₀ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      HasWeakH1MeasDtNDistLe 6 (isoMat3 fun _ => (1 : ℝ)) (isoMat3 betaW) δ →
      Real.exp (-energyK 1 (5 / 4) 1 (5 / 4)) *
        ∫ x, ‖dA (fun _ => (1 : ℝ)) (fun _ => (0 : R3)) betaW dphiW x‖ ^ 2 ≤
          C₀ * Real.log (1 / δ) ^ (-rateTheta (1 / 2))) ∧
    (∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₁ →
      ¬ HasWeakH1MeasDtNDistLe 6 (isoMat3 fun _ => (1 : ℝ)) (isoMat3 betaW) δ) := by
  sorry

end RoughW12CalderonLogStability3DChallenge
end
