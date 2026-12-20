module

public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.Global.HasseNorm.Quadratic
public import TauCeti.NumberTheory.NumberField.Units.Signature.Integer
public import TauCeti.NumberTheory.QuadraticForm.Global.AnisotropicPlaces
public import TauCeti.NumberTheory.QuadraticForm.Global.HigherRank
public import TauCeti.NumberTheory.QuadraticForm.Global.Quaternary
public import TauCeti.NumberTheory.QuadraticForm.Global.SignPrescription
public import TauCeti.NumberTheory.QuadraticForm.Global.Signature

import TauCeti.NumberTheory.LocalField.QuadraticForm.AnisotropicQuaternary
import TauCeti.NumberTheory.LocalField.QuadraticForm.Isotropy

/-!
# Hasse–Minkowski in ranks three through five
Adapted from PaperLib, Copyright (c) 2026 The PaperLib contributors, Apache-2.0.
Retains the Hasse–Minkowski proofs used by the four-square theorem.
The separate Pfister and real-place positivity criteria and their extra imports are omitted.
-/

public section

open IsDedekindDomain NumberField NumberField.InfinitePlace TauCeti

namespace PaperLib.Shlapentokh

/-! ### 1. Unconditional Hasse–Minkowski in Ranks 3, 4, and 5 -/

private lemma exists_sq_sub_mul_sq_of_not_anisotropic_ternary {F : Type*} [Field F]
    (w : Fin 3 → Fˣ) (hiso : ¬ (QuadraticMap.weightedSumSquares F fun i => (w i : F)).Anisotropic)
    (hnsq : ¬ IsSquare (-(w 1 : F) / (w 0 : F))) :
    ∃ x y : F, -(w 2 : F) / (w 0 : F) = x ^ 2 - (-(w 1 : F) / (w 0 : F)) * y ^ 2 := by
  rw [QuadraticMap.not_anisotropic_iff_exists] at hiso
  obtain ⟨v, hv_ne, hv_zero⟩ := hiso
  have hsum : (w 0 : F) * (v 0) ^ 2 + (w 1 : F) * (v 1) ^ 2 + (w 2 : F) * (v 2) ^ 2 = 0 := by
    simpa [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_three, sq, mul_assoc] using hv_zero
  have hv2 : v 2 ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero, mul_zero, add_zero] at hsum
    have hv1 : v 1 ≠ 0 := by
      intro h1
      rw [h1, zero_pow two_ne_zero, mul_zero, add_zero] at hsum
      have h00 : v 0 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hsum).resolve_left (w 0).ne_zero)
      apply hv_ne
      ext i
      fin_cases i <;> simp [h00, h1, h0]
    apply hnsq
    refine ⟨v 0 / v 1, ?_⟩
    have hw0 : (w 0 : F) ≠ 0 := (w 0).ne_zero
    field_simp [hw0, hv1]
    linear_combination -hsum
  refine ⟨v 0 / v 2, v 1 / v 2, ?_⟩
  have hw0 : (w 0 : F) ≠ 0 := (w 0).ne_zero
  field_simp [hw0, hv2]
  linear_combination -hsum

private lemma not_anisotropic_ternary_of_exists_sq_sub_mul_sq {F : Type*} [Field F]
    (w : Fin 3 → Fˣ) {x y : F}
    (h : -(w 2 : F) / (w 0 : F) = x ^ 2 - (-(w 1 : F) / (w 0 : F)) * y ^ 2) :
    ¬ (QuadraticMap.weightedSumSquares F fun i => (w i : F)).Anisotropic := by
  rw [QuadraticMap.not_anisotropic_iff_exists]
  refine ⟨![x, y, 1], fun h0 => one_ne_zero (congrFun h0 2), ?_⟩
  simp only [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_three, smul_eq_mul]
  change (w 0 : F) * (x * x) + (w 1 : F) * (y * y) + (w 2 : F) * (1 * 1) = 0
  have hw0 : (w 0 : F) ≠ 0 := (w 0).ne_zero
  have h' : -(w 2 : F) = (w 0 : F) * x ^ 2 + (w 1 : F) * y ^ 2 := by
    have hmul := congrArg ((w 0 : F) * ·) h
    field_simp [hw0] at hmul
    linear_combination hmul
  linear_combination -h'

/-- **Ternary Hasse–Minkowski theorem for diagonal forms** over any number field `K`: if a regular
diagonal ternary form is isotropic at every finite and real place, then it is isotropic over `K`. -/
theorem hasseMinkowski_ternary_presentedForm {K : Type*} [Field K] [NumberField K]
    (p : RegularFormPresentation K) (hp : p.1 = 3)
    (hloc : (presentedForm p).IsLocallyIsotropic) :
    ¬ (presentedForm p).Anisotropic := by
  obtain ⟨n, w⟩ := p
  dsimp only at hp
  subst hp
  rw [presentedForm_eq_weightedSumSquares_coe] at hloc ⊢
  rw [QuadraticForm.isLocallyIsotropic_iff] at hloc
  set d : K := -(w 1 : K) / (w 0 : K)
  set a : K := -(w 2 : K) / (w 0 : K)
  by_cases hsq : IsSquare d
  · obtain ⟨r, hr⟩ := hsq
    rw [QuadraticMap.not_anisotropic_iff_exists]
    refine ⟨![r, 1, 0], fun h0 => one_ne_zero (congrFun h0 1), ?_⟩
    simp only [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_three, smul_eq_mul]
    change (w 0 : K) * (r * r) + (w 1 : K) * (1 * 1) + (w 2 : K) * (0 * 0) = 0
    have hw0 : (w 0 : K) ≠ 0 := (w 0).ne_zero
    have hr' : (w 0 : K) * (r * r) = -(w 1 : K) := by
      have hmul := congrArg ((w 0 : K) * ·) hr.symm
      dsimp only [d] at hmul
      field_simp [hw0] at hmul
      linear_combination hmul
    linear_combination hr'
  · have ha_ne : a ≠ 0 := div_ne_zero (neg_ne_zero.mpr (w 2).ne_zero) (w 0).ne_zero
    have hglob : ∃ x y : K, (Units.mk0 a ha_ne : K) = x ^ 2 - d * y ^ 2 := by
      rw [TauCeti.ClassFieldTheory.exists_sq_sub_mul_sq_iff_forall_completion hsq]
      refine ⟨fun v => ?_, fun iw => ?_⟩
      · by_cases hsqv : IsSquare (algebraMap K (v.adicCompletion K) d)
        · obtain ⟨r, hr⟩ := hsqv
          have h2 : (2 : v.adicCompletion K) ≠ 0 := two_ne_zero
          have hr_ne : r ≠ 0 := by
            intro h0
            rw [h0, mul_zero] at hr
            have hd_ne : d ≠ 0 := div_ne_zero (neg_ne_zero.mpr (w 1).ne_zero) (w 0).ne_zero
            exact hd_ne ((algebraMap K (v.adicCompletion K)).injective (by simpa using hr))
          let av := algebraMap K (v.adicCompletion K) a
          refine ⟨(av + 1) / 2, (av - 1) / (2 * r), ?_⟩
          have hr2 : algebraMap K (v.adicCompletion K) d = r ^ 2 := by simpa [sq] using hr
          rw [hr2]
          change av = ((av + 1) / 2) ^ 2 - r ^ 2 * ((av - 1) / (2 * r)) ^ 2
          field_simp [h2, hr_ne]
          ring
        · have hv := hloc.1 v
          rw [QuadraticMap.Equivalent.anisotropic_iff
            ⟨QuadraticForm.atFinitePlaceWeightedSumSquares v (fun i => (w i : K))⟩] at hv
          let wv : Fin 3 → (v.adicCompletion K)ˣ := fun i => v.unitAtFinitePlace (w i)
          have hwv_eq : (fun i => algebraMap K (v.adicCompletion K) (w i : K)) =
              (fun i => (wv i : v.adicCompletion K)) := funext fun i => by simp [wv]
          rw [hwv_eq] at hv
          have hd_eq : -(wv 1 : v.adicCompletion K) / (wv 0 : v.adicCompletion K) =
              algebraMap K (v.adicCompletion K) d := by
            simp [wv, d]
          have ha_eq : -(wv 2 : v.adicCompletion K) / (wv 0 : v.adicCompletion K) =
              algebraMap K (v.adicCompletion K) a := by
            simp [wv, a]
          have hnsqv : ¬ IsSquare (-(wv 1 : v.adicCompletion K) / (wv 0 : v.adicCompletion K)) := by
            rwa [hd_eq]
          obtain ⟨x, y, hxy⟩ := exists_sq_sub_mul_sq_of_not_anisotropic_ternary wv hv hnsqv
          exact ⟨x, y, by simpa [ha_eq, hd_eq] using hxy⟩
      · rcases iw.isReal_or_isComplex with hreal | hcomp
        · let e := NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal hreal
          have hcomp_eq : ∀ z : K, e (algebraMap K iw.Completion z) = embedding_of_isReal hreal z :=
            fun z => by simp [e, NumberField.InfinitePlace.Completion.algebraMap_apply_eq_coe]
          suffices hR : ∃ x y : ℝ, embedding_of_isReal hreal a =
              x ^ 2 - embedding_of_isReal hreal d * y ^ 2 by
            obtain ⟨x, y, hxy⟩ := hR
            refine ⟨e.symm x, e.symm y, e.injective ?_⟩
            simpa [map_sub, map_mul, map_pow, hcomp_eq] using hxy
          by_cases hsqR : IsSquare (embedding_of_isReal hreal d)
          · obtain ⟨r, hr⟩ := hsqR
            have hr_ne : r ≠ 0 := by
              intro h0
              rw [h0, mul_zero] at hr
              have hd_ne : d ≠ 0 := div_ne_zero (neg_ne_zero.mpr (w 1).ne_zero) (w 0).ne_zero
              exact hd_ne ((embedding_of_isReal hreal).injective (by simpa using hr))
            refine ⟨(embedding_of_isReal hreal a + 1) / 2,
              (embedding_of_isReal hreal a - 1) / (2 * r), ?_⟩
            have hr2 : embedding_of_isReal hreal d = r ^ 2 := by simpa [sq] using hr
            rw [hr2]
            field_simp [hr_ne]
            ring
          · have hrw := hloc.2 ⟨iw, hreal⟩
            rw [QuadraticMap.Equivalent.anisotropic_iff
              ⟨QuadraticForm.atRealPlaceWeightedSumSquares ⟨iw, hreal⟩ (fun i => (w i : K))⟩] at hrw
            let wR : Fin 3 → ℝˣ := fun i => unitAtRealPlace ⟨iw, hreal⟩ (w i)
            have hwR_eq : (fun i => embedding_of_isReal hreal (w i : K)) =
                (fun i => (wR i : ℝ)) := funext fun i => by simp [wR]
            rw [hwR_eq] at hrw
            have hd_eq : -(wR 1 : ℝ) / (wR 0 : ℝ) = embedding_of_isReal hreal d := by
              simp [wR, d]
            have ha_eq : -(wR 2 : ℝ) / (wR 0 : ℝ) = embedding_of_isReal hreal a := by
              simp [wR, a]
            have hnsqR : ¬ IsSquare (-(wR 1 : ℝ) / (wR 0 : ℝ)) := by rwa [hd_eq]
            obtain ⟨x, y, hxy⟩ := exists_sq_sub_mul_sq_of_not_anisotropic_ternary wR hrw hnsqR
            exact ⟨x, y, by simpa [ha_eq, hd_eq] using hxy⟩
        · let e := NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex hcomp
          obtain ⟨r, hr⟩ := IsAlgClosed.isSquare (e (algebraMap K iw.Completion a))
          refine ⟨e.symm r, 0, e.injective ?_⟩
          simp [sq, hr]
    obtain ⟨x, y, hxy⟩ := hglob
    exact not_anisotropic_ternary_of_exists_sq_sub_mul_sq w hxy

/-- **Quaternary Hasse–Minkowski theorem** over any number field `K`. -/
theorem hasseMinkowski_quaternary {K : Type*} [Field K] [NumberField K]
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {Q : _root_.QuadraticForm K V} (hQ : Q.Nondegenerate) (hrank : Module.finrank K V = 4)
    (hloc : Q.IsLocallyIsotropic) :
    ¬ Q.Anisotropic :=
  QuadraticForm.not_anisotropic_of_isLocallyIsotropic_quaternary hQ hrank hloc
    fun _ _ _ p hp hploc => hasseMinkowski_ternary_presentedForm p hp hploc

/-- **Rank-five Hasse–Minkowski theorem** over any number field `K`. -/
theorem hasseMinkowski_rank_five {K : Type*} [Field K] [NumberField K]
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {Q : _root_.QuadraticForm K V} (hQ : Q.Nondegenerate) (hrank : Module.finrank K V = 5)
    (hloc : Q.IsLocallyIsotropic) :
    ¬ Q.Anisotropic :=
  QuadraticForm.not_anisotropic_of_isLocallyIsotropic_of_five_le_finrank hQ (by omega) hloc
    fun p hp hploc =>
      hasseMinkowski_quaternary (nondegenerate_presentedForm p)
        (by rw [Module.finrank_fin_fun]; omega) hploc

end PaperLib.Shlapentokh
