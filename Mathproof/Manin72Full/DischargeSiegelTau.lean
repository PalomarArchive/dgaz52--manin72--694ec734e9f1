module

public import Mathproof.Manin72Full.TotallyRealPositivity
public import PaperLib.Shlapentokh.HasseMinkowski
import all PaperLib.Shlapentokh.HasseMinkowski
public import TauCeti.LinearAlgebra.QuadraticForm.RegularFormClass.Basic
import all TauCeti.LinearAlgebra.QuadraticForm.RegularFormClass.Basic
public import TauCeti.NumberTheory.QuadraticForm.Global.Predicates
import all TauCeti.NumberTheory.QuadraticForm.Global.Predicates
public import TauCeti.NumberTheory.QuadraticForm.Global.AnisotropicPlaces
import all TauCeti.NumberTheory.QuadraticForm.Global.AnisotropicPlaces
public import TauCeti.NumberTheory.QuadraticForm.Global.Signature
import all TauCeti.NumberTheory.QuadraticForm.Global.Signature

@[expose] public section

section

/-!
# Siegel four squares bridge (lane P2)

`Manin72Full.SiegelFourSquares` from diagonal rank-five Hasse–Minkowski (`DiagonalRankFiveHasse`),
applied to `⟨1,1,1,1,-x⟩`.
-/

namespace ManinKP.DischargeSiegel

open NumberField InfinitePlace

/-- **Hasse–Minkowski for diagonal forms of rank five** (TauCeti/PaperLib
`hasseMinkowski_rank_five` + local `not_anisotropic_of_five_le_finrank`: every rank-five form is
isotropic at every finite place, so only the real places matter). -/
def DiagonalRankFiveHasse : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (c : Fin 5 → K), (∀ i, c i ≠ 0) →
    (∀ (w : InfinitePlace K) (hw : w.IsReal), ∃ y : Fin 5 → ℝ, y ≠ 0 ∧
        ∑ i, embedding_of_isReal hw (c i) * y i ^ 2 = 0) →
      ∃ y : Fin 5 → K, y ≠ 0 ∧ ∑ i, c i * y i ^ 2 = 0

theorem four_sq_of_null {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (x p q r s : K) (hp : p ≠ 0)
    (h : p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 = 0) :
    ∃ a b c d : K, x = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
  refine ⟨(x + 1) / 2, q / p * ((x - 1) / 2), r / p * ((x - 1) / 2), s / p * ((x - 1) / 2), ?_⟩
  have hq : q ^ 2 + r ^ 2 + s ^ 2 = - p ^ 2 := by linear_combination h
  field_simp
  linear_combination -(x - 1) ^ 2 * h

/-- Siegel's four-square theorem from diagonal rank-five Hasse–Minkowski. -/
theorem siegelFourSquares_of_rankFiveHasse (H : DiagonalRankFiveHasse) :
    Manin72Full.SiegelFourSquares := by
  intro K _ _ x hx
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  by_cases hx0 : x = 0
  · exact ⟨0, 0, 0, 0, by simp [hx0]⟩
  obtain ⟨y, hy, hsum⟩ := H K ![1, 1, 1, 1, -x]
    (fun i => by fin_cases i <;> simp [hx0]) (fun w hw => by
      refine ⟨![Real.sqrt (embedding_of_isReal hw x), 0, 0, 0, 1], ?_, ?_⟩
      · intro h0
        have := congrFun h0 4
        simp at this
      · have hpos := hx w hw
        simp [Fin.sum_univ_five, Real.sq_sqrt hpos.le])
  have hsum2 : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 - x * y 4 ^ 2 = 0 := by
    have h := hsum
    simp [Fin.sum_univ_five] at h
    linear_combination h
  clear hsum
  have hsum := hsum2
  by_cases h4 : y 4 = 0
  · rw [h4] at hsum
    have hs : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 = 0 := by linear_combination hsum
    by_cases h0 : y 0 = 0
    · by_cases h1 : y 1 = 0
      · by_cases h2' : y 2 = 0
        · have h3 : y 3 ≠ 0 := by
            intro h3
            apply hy
            ext i
            fin_cases i <;> simp [h0, h1, h2', h3, h4]
          exact four_sq_of_null h2 x (y 3) (y 0) (y 1) (y 2) h3 (by linear_combination hs)
        · exact four_sq_of_null h2 x (y 2) (y 0) (y 1) (y 3) h2' (by linear_combination hs)
      · exact four_sq_of_null h2 x (y 1) (y 0) (y 2) (y 3) h1 (by linear_combination hs)
    · exact four_sq_of_null h2 x (y 0) (y 1) (y 2) (y 3) h0 hs
  · refine ⟨y 0 / y 4, y 1 / y 4, y 2 / y 4, y 3 / y 4, ?_⟩
    field_simp
    linear_combination -hsum

end ManinKP.DischargeSiegel

end

section

/-!
# Siegel's four-square theorem, discharged (lane P2-UP, Lean v4.36, native TauCeti)

Rank-five Hasse–Minkowski over any number field is `PaperLib.Shlapentokh.hasseMinkowski_rank_five`
(google-deepmind/formal-papers @642cfe6, `PaperLib/Shlapentokh/HasseMinkowski.lean`, excerpted for the rank-five theorem
and built on TauCeti @d91980b, which is the same rev formal-papers pins; credit to its authors).
Local isotropy at finite places comes from TauCeti's
`QuadraticForm.not_anisotropic_atFinitePlace_of_five_le_finrank`, and the real-place signature from
`QuadraticForm.anisotropic_atRealPlace_weightedSumSquares_iff`.
-/

namespace ManinKP.DischargeSiegel

open IsDedekindDomain NumberField NumberField.InfinitePlace TauCeti

/-- **Diagonal rank-five Hasse–Minkowski**, from PaperLib's `hasseMinkowski_rank_five` and
TauCeti's local isotropy of rank-five forms at every finite place. -/
theorem diagonalRankFiveHasse_proved : DiagonalRankFiveHasse := by
  intro K _ _ c hc hreal
  let wu : Fin 5 → Kˣ := fun i => Units.mk0 (c i) (hc i)
  let Q : _root_.QuadraticForm K (Fin 5 → K) := QuadraticMap.weightedSumSquares K c
  have hcoeff : c = fun i => (wu i : K) := by
    ext i; simp [wu]
  have hQ_nondeg : Q.Nondegenerate := by
    rw [show Q = presentedForm ⟨5, wu⟩ by
      rw [presentedForm_eq_weightedSumSquares_coe]; simp [Q, hcoeff]]
    let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
    exact nondegenerate_presentedForm ⟨5, wu⟩
  have hloc : Q.IsLocallyIsotropic := by
    rw [QuadraticForm.isLocallyIsotropic_iff]
    refine ⟨fun v => QuadraticForm.not_anisotropic_atFinitePlace_of_five_le_finrank Q
      (by rw [Module.finrank_fin_fun]) v, fun w' hani => ?_⟩
    rw [QuadraticForm.anisotropic_atRealPlace_weightedSumSquares_iff] at hani
    obtain ⟨y, hy0, hy⟩ := hreal w'.1 w'.2
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hy0
    have hyj : 0 < y j ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hj))
    rcases hani with hpos | hneg
    · have : 0 < ∑ i, embedding_of_isReal w'.2 (c i) * y i ^ 2 :=
        Finset.sum_pos' (fun i _ => mul_nonneg (hpos i).le (sq_nonneg _))
          ⟨j, Finset.mem_univ _, mul_pos (hpos j) hyj⟩
      linarith
    · have : ∑ i, embedding_of_isReal w'.2 (c i) * y i ^ 2 < 0 :=
        Finset.sum_neg' (fun i _ => mul_nonpos_of_nonpos_of_nonneg (hneg i).le (sq_nonneg _))
          ⟨j, Finset.mem_univ _, mul_neg_of_neg_of_pos (hneg j) hyj⟩
      linarith
  have hiso := PaperLib.Shlapentokh.hasseMinkowski_rank_five hQ_nondeg
    (by rw [Module.finrank_fin_fun]) hloc
  rw [QuadraticMap.not_anisotropic_iff_exists] at hiso
  obtain ⟨v, hv_ne, hv_zero⟩ := hiso
  refine ⟨v, hv_ne, ?_⟩
  simpa [Q, QuadraticMap.weightedSumSquares_apply, smul_eq_mul, sq] using hv_zero

/-- **Siegel's four-square theorem** (Siegel 1921), proved: every totally positive element of a
number field is a sum of four squares. -/
theorem siegelFourSquares_proved : Manin72Full.SiegelFourSquares :=
  siegelFourSquares_of_rankFiveHasse diagonalRankFiveHasse_proved

end ManinKP.DischargeSiegel

end
