/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import Mathlib
import MathlibExt.Analysis.Scattering.W12StabLogRate3D
import MathlibExt.Analysis.Scattering.W12StabLogRateExample3D
import MathlibExt.Analysis.Scattering.W12StabCutExplicit3D
import MathlibExt.Analysis.Scattering.W12StabDataError3D
import MathlibExt.Analysis.Scattering.W12StabExample3D
import MathlibExt.Analysis.Scattering.W12LogRatioTest3D
import MathlibExt.Analysis.Scattering.W12RotationRecover3D
import MathlibExt.Analysis.Scattering.HabermanLogRatioTest3D
import MathlibExt.Analysis.Scattering.RoughJumpWitness3D
import MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
import MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D
import MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
import MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering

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

section H1Bridge

private lemma inner_vec_ibpTestVec (v : EuclideanSpace ℝ (Fin 4))
    (φ : MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.R3 → ℝ) (j : Fin 3)
    (x : MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.R3) :
    ⟪v, MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.ibpTestVec φ j x⟫ =
      v 0 * MathlibExt.Analysis.Scattering.AnisotropicCalderon3D.gradVec φ x j +
      v j.succ * φ x := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  have h1 : (1 : Fin 4) = Fin.succ 0 := rfl
  have h2 : (2 : Fin 4) = Fin.succ 1 := rfl
  have h3 : (3 : Fin 4) = Fin.succ 2 := rfl
  simp only [star_trivial, dotProduct, Fin.sum_univ_four,
    MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.ibpTestVec, WithLp.ofLp_toLp, h1, h2, h3]
  fin_cases j <;> simp [Fin.succ] <;> ring

private lemma inner_ibpTestLp_eq (L : ℝ)
    (U : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L)
    (φ : MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.R3 → ℝ)
    (hφ : ContDiff ℝ 2 φ) (j : Fin 3) :
    ⟪U, MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.ibpTestLp L φ
          (hφ.of_le (by norm_num)) j⟫ =
      ∫ x, ((U x : EuclideanSpace ℝ (Fin 4)) 0 *
            MathlibExt.Analysis.Scattering.AnisotropicCalderon3D.gradVec φ x j +
            (U x : EuclideanSpace ℝ (Fin 4)) j.succ * φ x)
        ∂(MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.μBox3 L) := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.memLp_two_μBox3_of_continuous L
    (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.continuous_ibpTestVec
      (hφ.of_le (by norm_num)) j)).coeFn_toLp] with x hx
  dsimp only [MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.ibpTestLp]
  rw [hx, inner_vec_ibpTestVec]

private lemma mem_H1Box3_iff (L : ℝ) (U : H1Ambient L) :
    U ∈ H1Box3 L ↔ U ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L := by
  let U' : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L := U
  constructor
  · intro hU φ hφ hb j; exact (inner_ibpTestLp_eq L U' φ hφ j).trans (hU φ hφ hb j)
  · intro hU φ hφ hb j; exact (inner_ibpTestLp_eq L U' φ hφ j).symm.trans (hU φ hφ hb j)

private lemma isH1Jet_embH1 {L : ℝ} (hL : 0 < L) {u : R3 → ℝ} (hu : ContDiff ℝ 1 u) :
    IsH1Jet L u (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL u hu).1 :=
  (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.memLp_two_μBox3_of_continuous L
    (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.continuous_jet4 hu)).coeFn_toLp

private lemma eq_embH1_of_isH1Jet {L : ℝ} (hL : 0 < L) {u : R3 → ℝ} (hu : ContDiff ℝ 1 u)
    {U : H1Ambient L} (hU : IsH1Jet L u U) :
    U = (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL u hu).1 :=
  Lp.ext (hU.trans (isH1Jet_embH1 hL hu).symm)

private lemma mem_closure_ext_h10Pre_iff {L : ℝ} (hL : 0 < L)
    (U : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L) :
    U ∈ closure (Subtype.val '' (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
        Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L))) ↔
      ∃ hU : U ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L,
        (⟨U, hU⟩ : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L) ∈
          MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H10Box3 L hL := by
  have hcl : closure (Subtype.val '' (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
        Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L))) =
      Subtype.val '' closure (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
        Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L)) := by
    apply Set.Subset.antisymm
    · have hclosed_img : IsClosed (Subtype.val '' closure
          (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
            Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L))) := by
        obtain ⟨t, ht_closed, ht_eq⟩ := isClosed_induced_iff.mp
          (isClosed_closure (s := (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
            Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L))))
        have himg_eq : Subtype.val '' closure
            (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
              Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L)) =
            t ∩ (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L :
              Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L)) := by
          rw [← ht_eq]; ext x; constructor
          · rintro ⟨⟨y, hy⟩, hyt, rfl⟩; exact ⟨hyt, hy⟩
          · rintro ⟨hxt, hx⟩; exact ⟨⟨x, hx⟩, hxt, rfl⟩
        rw [himg_eq]
        exact ht_closed.inter (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.isClosed_H1Box3 L)
      exact hclosed_img.closure_subset_iff.mpr (Set.image_mono subset_closure)
    · exact image_closure_subset_closure_image continuous_subtype_val
  rw [hcl]; constructor
  · rintro ⟨⟨V, hV⟩, hmem, rfl⟩; exact ⟨hV, hmem⟩
  · rintro ⟨hU, hmem⟩; exact ⟨⟨U, hU⟩, hmem, rfl⟩

private lemma mem_H10Box3_iff {L : ℝ} (hL : 0 < L) (U : H1Ambient L) :
    U ∈ H10Box3 L ↔
      ∃ hU : U ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L,
        (⟨U, hU⟩ : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L) ∈
          MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H10Box3 L hL := by
  let U' : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L := U
  have hset : ({ V : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L |
        ∃ (e : R3 → ℝ), ContDiff ℝ 2 e ∧ VanishesBoxBdryR L e ∧ IsH1Jet L e V }) =
      Subtype.val '' (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
        Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L)) := by
    ext V; constructor
    · rintro ⟨e, he, hb, hjet⟩
      refine ⟨MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL e (he.of_le (by norm_num)),
        ⟨e, he, hb, rfl⟩, (eq_embH1_of_isH1Jet hL (he.of_le (by norm_num)) hjet).symm⟩
    · rintro ⟨W, ⟨e, he, hb, rfl⟩, rfl⟩
      exact ⟨e, he, hb, isH1Jet_embH1 hL (he.of_le (by norm_num))⟩
  have hcl_eq : closure ({ V : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L |
        ∃ (e : R3 → ℝ), ContDiff ℝ 2 e ∧ VanishesBoxBdryR L e ∧ IsH1Jet L e V }) =
      closure (Subtype.val '' (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
        Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L))) :=
    congrArg closure hset
  have hiff : U' ∈ closure ({ V : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L |
        ∃ (e : R3 → ℝ), ContDiff ℝ 2 e ∧ VanishesBoxBdryR L e ∧ IsH1Jet L e V }) ↔
      ∃ hU : U' ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L,
        (⟨U', hU⟩ : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L) ∈
          MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H10Box3 L hL := by
    rw [hcl_eq]; exact mem_closure_ext_h10Pre_iff hL U'
  exact hiff

private lemma isWeakH1AnisoHarmonic_iff {L : ℝ} (hL : 0 < L) (A : AnisoMatR 3) (U : H1Ambient L) :
    IsWeakH1AnisoHarmonic L A U ↔
      ∃ hU : U ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L,
        ∀ e ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H10Box3 L hL,
          MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1AnisoBilin L A ⟨U, hU⟩ e = 0 := by
  constructor
  · rintro ⟨hU, hharm⟩
    refine ⟨(mem_H1Box3_iff L U).mp hU, fun e he => hharm e.1 ((mem_H10Box3_iff hL e.1).mpr ⟨e.2, he⟩)⟩
  · rintro ⟨hU, hharm⟩
    refine ⟨(mem_H1Box3_iff L U).mpr hU, fun E hE => ?_⟩
    obtain ⟨hE1, hE0⟩ := (mem_H10Box3_iff hL E).mp hE
    exact hharm ⟨E, hE1⟩ hE0

private lemma toExtHabW12 {γ : R3 → ℝ} {dγ : R3 → R3} {c C R : ℝ}
    (h : IsHabConductivityW12 γ dγ c C R) :
    MathlibExt.Analysis.Scattering.W12LogRatioTest3D.HabConductivityW12 γ dγ c C R :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩

private lemma weakDtNDistLe_iff {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {A₁ A₂ : AnisoMatR 3}
    (hE₁ : MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D.IsMeasurableAnisoElliptic L c_min C_max A₁)
    (hE₂ : MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D.IsMeasurableAnisoElliptic L c_min C_max A₂)
    (δ : ℝ) :
    HasWeakH1MeasDtNDistLe L A₁ A₂ δ ↔
      MathlibExt.Analysis.Scattering.W12StabDataError3D.HasWeakDtNDistLe hL hc_min hE₁ hE₂ δ := by
  constructor
  · intro hdist g h
    let U₁ := MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D.weakAnisoDirichletLiftMeas hL hc_min hE₁ g
    let U₂ := MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D.weakAnisoDirichletLiftMeas hL hc_min hE₂ g
    exact hdist g.1 h.1 U₁.1 U₂.1
      ((mem_H1Box3_iff L g.1).mpr g.2) ((mem_H1Box3_iff L h.1).mpr h.2)
      ((isWeakH1AnisoHarmonic_iff hL A₁ U₁.1).mpr ⟨U₁.2,
        MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D.weakAnisoDirichletLiftMeas_harmonic hL hc_min hE₁ g⟩)
      ((mem_H10Box3_iff hL (U₁.1 - g.1)).mpr ⟨(U₁ - g).2,
        MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D.weakAnisoDirichletLiftMeas_sub_mem hL hc_min hE₁ g⟩)
      ((isWeakH1AnisoHarmonic_iff hL A₂ U₂.1).mpr ⟨U₂.2,
        MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D.weakAnisoDirichletLiftMeas_harmonic hL hc_min hE₂ g⟩)
      ((mem_H10Box3_iff hL (U₂.1 - g.1)).mpr ⟨(U₂ - g).2,
        MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D.weakAnisoDirichletLiftMeas_sub_mem hL hc_min hE₂ g⟩)
  · intro hdist G H U₁ U₂ hG hH hU₁ hsub₁ hU₂ hsub₂
    let g : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L := ⟨G, (mem_H1Box3_iff L G).mp hG⟩
    let h : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L := ⟨H, (mem_H1Box3_iff L H).mp hH⟩
    obtain ⟨hU1m, hU1h⟩ := (isWeakH1AnisoHarmonic_iff hL A₁ U₁).mp hU₁
    obtain ⟨hU2m, hU2h⟩ := (isWeakH1AnisoHarmonic_iff hL A₂ U₂).mp hU₂
    obtain ⟨_, hsub1m⟩ := (mem_H10Box3_iff hL (U₁ - G)).mp hsub₁
    obtain ⟨_, hsub2m⟩ := (mem_H10Box3_iff hL (U₂ - G)).mp hsub₂
    have hU1eq : (⟨U₁, hU1m⟩ : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L) =
        MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D.weakAnisoDirichletLiftMeas hL hc_min hE₁ g :=
      (MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D.exists_unique_weakAnisoDirichletLiftMeas
        hL hc_min hE₁ g).choose_spec.2 ⟨U₁, hU1m⟩ ⟨hsub1m, hU1h⟩
    have hU2eq : (⟨U₂, hU2m⟩ : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L) =
        MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D.weakAnisoDirichletLiftMeas hL hc_min hE₂ g :=
      (MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D.exists_unique_weakAnisoDirichletLiftMeas
        hL hc_min hE₂ g).choose_spec.2 ⟨U₂, hU2m⟩ ⟨hsub2m, hU2h⟩
    have h1v : U₁ = (MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D.weakAnisoDirichletLiftMeas hL hc_min hE₁ g).1 :=
      congrArg Subtype.val hU1eq
    have h2v : U₂ = (MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D.weakAnisoDirichletLiftMeas hL hc_min hE₂ g).1 :=
      congrArg Subtype.val hU2eq
    rw [h1v, h2v]
    exact hdist g h

end H1Bridge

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
  obtain ⟨C₀, δ₀, hδ₀, hmain⟩ :=
    MathlibExt.Analysis.Scattering.W12StabLogRate3D.stability_w12_log_rate hs hs1 hM hAbar hL hLR
  refine ⟨C₀, δ₀, hδ₀, fun γ₁ γ₂ dγ₁ dγ₂ h₁ h₂ hA₁ hA₂ hω₁ hω₂ δ hδ hδ₀' hdist => ?_⟩
  let hγ₁ := toExtHabW12 h₁
  let hγ₂ := toExtHabW12 h₂
  have heq1 : MathlibExt.Analysis.Scattering.W12RotationRecover3D.expW
      (MathlibExt.Analysis.Scattering.HabermanLogRatioTest3D.habF γ₁) = γ₁ :=
    MathlibExt.Analysis.Scattering.W12StabCutExplicit3D.expW_habF_eq hγ₁
  have heq2 : MathlibExt.Analysis.Scattering.W12RotationRecover3D.expW
      (MathlibExt.Analysis.Scattering.HabermanLogRatioTest3D.habF γ₂) = γ₂ :=
    MathlibExt.Analysis.Scattering.W12StabCutExplicit3D.expW_habF_eq hγ₂
  have hdist' : HasWeakH1MeasDtNDistLe L
      (isoMat3 (MathlibExt.Analysis.Scattering.W12RotationRecover3D.expW
        (MathlibExt.Analysis.Scattering.HabermanLogRatioTest3D.habF γ₁)))
      (isoMat3 (MathlibExt.Analysis.Scattering.W12RotationRecover3D.expW
        (MathlibExt.Analysis.Scattering.HabermanLogRatioTest3D.habF γ₂))) δ := by
    rw [heq1, heq2]; exact hdist
  exact hmain γ₁ γ₂ dγ₁ dγ₂ hγ₁ hγ₂ hA₁ hA₂ hω₁ hω₂ δ hδ hδ₀'
    ((weakDtNDistLe_iff hL (lt_min hγ₁.pos hγ₂.pos)
      (MathlibExt.Analysis.Scattering.W12StabCutExplicit3D.isMeasurableAnisoElliptic_habW12 hγ₁ L (min_le_left c c) (le_max_left C C))
      (MathlibExt.Analysis.Scattering.W12StabCutExplicit3D.isMeasurableAnisoElliptic_habW12 hγ₂ L (min_le_right c c) (le_max_right C C))
      δ).mp hdist')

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
  have heq1 := MathlibExt.Analysis.Scattering.W12StabCutExplicit3D.expW_habF_eq
    MathlibExt.Analysis.Scattering.W12StabLogRateExample3D.one_habConductivityW12'
  have heq2 := MathlibExt.Analysis.Scattering.W12StabCutExplicit3D.expW_habF_eq
    MathlibExt.Analysis.Scattering.W12StabExample3D.betaW_habConductivityW12
  refine ⟨fun K => MathlibExt.Analysis.Scattering.RoughJumpWitness3D.not_lipschitz_betaW K,
    MathlibExt.Analysis.Scattering.W12StabLogRateExample3D.integral_dA_betaW_pos, ?_, ?_⟩
  · obtain ⟨C₀, δ₀, hδ₀, H⟩ :=
      MathlibExt.Analysis.Scattering.W12StabLogRateExample3D.stability_w12_log_rate_betaW
    refine ⟨C₀, δ₀, hδ₀, fun δ hδ hδ₀' hdist => ?_⟩
    have hdist' : HasWeakH1MeasDtNDistLe 6
        (isoMat3 (MathlibExt.Analysis.Scattering.W12RotationRecover3D.expW
          (MathlibExt.Analysis.Scattering.HabermanLogRatioTest3D.habF fun _ => (1 : ℝ))))
        (isoMat3 (MathlibExt.Analysis.Scattering.W12RotationRecover3D.expW
          (MathlibExt.Analysis.Scattering.HabermanLogRatioTest3D.habF
            MathlibExt.Analysis.Scattering.RoughJumpWitness3D.betaW))) δ := by
      rw [heq1, heq2]; exact hdist
    exact H δ hδ hδ₀' ((weakDtNDistLe_iff (by norm_num : (0 : ℝ) < 6)
      (lt_min MathlibExt.Analysis.Scattering.W12StabLogRateExample3D.one_habConductivityW12'.pos
        MathlibExt.Analysis.Scattering.W12StabExample3D.betaW_habConductivityW12.pos)
      (MathlibExt.Analysis.Scattering.W12StabCutExplicit3D.isMeasurableAnisoElliptic_habW12
        MathlibExt.Analysis.Scattering.W12StabLogRateExample3D.one_habConductivityW12' 6
        (min_le_left 1 1) (le_max_left (5 / 4) (5 / 4)))
      (MathlibExt.Analysis.Scattering.W12StabCutExplicit3D.isMeasurableAnisoElliptic_habW12
        MathlibExt.Analysis.Scattering.W12StabExample3D.betaW_habConductivityW12 6
        (min_le_right 1 1) (le_max_right (5 / 4) (5 / 4)))
      δ).mp hdist')
  · obtain ⟨δ₁, hδ₁, H⟩ :=
      MathlibExt.Analysis.Scattering.W12StabLogRateExample3D.not_hasWeakDtNDistLe_betaW
    refine ⟨δ₁, hδ₁, fun δ hδ hδ₁' hdist => ?_⟩
    have hdist' : HasWeakH1MeasDtNDistLe 6
        (isoMat3 (MathlibExt.Analysis.Scattering.W12RotationRecover3D.expW
          (MathlibExt.Analysis.Scattering.HabermanLogRatioTest3D.habF fun _ => (1 : ℝ))))
        (isoMat3 (MathlibExt.Analysis.Scattering.W12RotationRecover3D.expW
          (MathlibExt.Analysis.Scattering.HabermanLogRatioTest3D.habF
            MathlibExt.Analysis.Scattering.RoughJumpWitness3D.betaW))) δ := by
      rw [heq1, heq2]; exact hdist
    exact H δ hδ hδ₁' ((weakDtNDistLe_iff (by norm_num : (0 : ℝ) < 6)
      (lt_min MathlibExt.Analysis.Scattering.W12StabLogRateExample3D.one_habConductivityW12'.pos
        MathlibExt.Analysis.Scattering.W12StabExample3D.betaW_habConductivityW12.pos)
      (MathlibExt.Analysis.Scattering.W12StabCutExplicit3D.isMeasurableAnisoElliptic_habW12
        MathlibExt.Analysis.Scattering.W12StabLogRateExample3D.one_habConductivityW12' 6
        (min_le_left 1 1) (le_max_left (5 / 4) (5 / 4)))
      (MathlibExt.Analysis.Scattering.W12StabCutExplicit3D.isMeasurableAnisoElliptic_habW12
        MathlibExt.Analysis.Scattering.W12StabExample3D.betaW_habConductivityW12 6
        (min_le_right 1 1) (le_max_right (5 / 4) (5 / 4)))
      δ).mp hdist')

end RoughW12CalderonLogStability3DChallenge
end
