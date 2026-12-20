module

public import Mathproof.Manin72Full.DischargePrimeAP3SieveMain
public import Mathproof.Manin72Full.DischargePrimeAP3T4Glue
public import Mathproof.Manin72Full.DischargePrimeAP3Package
public import Mathproof.Manin72Full.Kai.GrossenPNTZeta
public import Mathproof.Manin72Full.Kai.GrossenPNTMain
public import Mathproof.Manin72Full.Kai.Assembly
public import Mathproof.Manin72Full.Kai.MinorAssembly
public import Mathproof.Manin72Full.Kai.TypeIIFinalMain
public import Mathproof.Manin72Full.Kai.CramerMinorArcHalf
public import Mathlib
public import Mathproof.Manin72Full.Kai.BoxAssemblyMain
public import Mathproof.Manin72Full.Kai.BoxCellBridge
public import Mathproof.Manin72Full.Kai.GrossenCardsSiegel
public import Mathproof.Manin72Full.Kai.Siegel
public import Mathproof.Manin72Full.Kai.ZetaCardMain
public import Mathproof.Manin72Full.RayClassTauCore
public import Mathproof.Manin72Full.ZywinaCountRay
public import Mathproof.Manin72Full.QuadSplit
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.Contraction
import all TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.Contraction
public import Mathproof.Manin72Full.DischargeReciprocity
public import TauCeti.NumberTheory.HilbertSymbol.Basic
import all TauCeti.NumberTheory.HilbertSymbol.Basic
public import TauCeti.NumberTheory.QuadraticForm.Global.Localization
import all TauCeti.NumberTheory.QuadraticForm.Global.Localization
public import TauCeti.NumberTheory.QuadraticForm.Global.CohomologicalSymbol
import all TauCeti.NumberTheory.QuadraticForm.Global.CohomologicalSymbol
public import TauCeti.NumberTheory.QuadraticForm.Global.HilbertSymbol
import all TauCeti.NumberTheory.QuadraticForm.Global.HilbertSymbol
public import TauCeti.NumberTheory.ClassFieldTheory.Global.Hilbert.Reciprocity
import all TauCeti.NumberTheory.ClassFieldTheory.Global.Hilbert.Reciprocity
public import Mathproof.Manin72Full.DischargeCasselsSizeTau
public import Mathproof.Manin72Full.ZywinaRegionsDyadicGlobal
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.Analysis.AbsoluteValue.Equivalence
public import Mathproof.Manin72Full.ZywinaRegionPhi
public import Mathproof.Manin72Full.DischargeDyadic
public import Mathproof.Manin72Full.DischargeSiegelTau
public import Mathproof.Manin72Full.Kai.HeckeBridgeCoeff

@[expose] public section

section

/-! # Lane P6: composition check — `SieveTripleLower` feeds P4f's `cramerTripleLower_of_count`.

The only gap between the two statements is that the glue inlines `SieveAdm` (and elaborates the
filter's `Decidable` instance separately); `congr` closes it (instances by subsingletons, predicates by `rfl`). -/

namespace ManinKP.PrimeAP3

/-- `CramerTripleLower` (T4), from P6's sieve count and P4f-2's glue. -/
theorem cramerTripleLower_proved : CramerTripleLower :=
  cramerTripleLower_of_count fun K _ _ _ _ _ b D 𝔪 k I 𝔪c c hD h𝔪 hI h𝔪c hc hcls u v δ hδ => by
    obtain ⟨c₀, C, N₀, h0, h⟩ :=
      sieveTripleLower K b D 𝔪 k I 𝔪c c hD h𝔪 hI h𝔪c hc hcls u v δ hδ
    refine ⟨c₀, C, N₀, h0, fun N hN Q hQ2 hQ => (h N hN Q hQ2 hQ).trans_eq ?_⟩
    congr 3

end ManinKP.PrimeAP3

end

section

/-!
# PrimeAP3NumberField from Kai's Cor. 9.2 alone

Composition of the PrimeAP3 discharge.
* `cramerTripleLower_proved` (P6): the Cramér 3-pattern lower bound (T4), via the Brun pure sieve.
* `circleMethodCoreStrong_of_kai` (P4f): the strong circle-method core from Kai's Cor. 9.2 and T4.
* `primeAP3NumberField_of_strongCore` (P7): the packaging into `PrimeAP3NumberField`.

The single remaining hypothesis is `KaiCor92U2`.
-/

namespace ManinKP.PrimeAP3

theorem primeAP3NumberField_of_kai (hK : KaiCor92U2) : PrimeAP3NumberField :=
  primeAP3NumberField_of_strongCore (circleMethodCoreStrong_of_kai hK cramerTripleLower_proved)

end ManinKP.PrimeAP3

end

section

/-!
# F14 / F19: `GrossenCards → GrossenPNT`

Composition of `weightPNT` (analytic half) with `grossenPNT_of_cards` (bridge half).

* `grossenPNT_of_grossenCards` (F14) still takes `DedekindPsi`.
* `dedekindPsi_of_grossenCards` (F19): `DedekindPsi` follows from the `ZetaCard` that
  `GrossenCards` already contains (`GrossenPNTZeta.dedekindPsi_of_zetaCards`).
* `grossenPNT_of_cards'` (F19): `GrossenCards → GrossenPNT`, no other hypothesis.
-/

namespace ManinKP.Kai

/-- **`GrossenPNT` from the Grössencharacter cards and the prime ideal theorem.** -/
theorem grossenPNT_of_grossenCards (hC : GrossenCards) (hZ : DedekindPsi) : GrossenPNT :=
  grossenPNT_of_cards weightPNT hC hZ

/-- The prime ideal theorem `DedekindPsi` follows from the zeta card inside `GrossenCards`. -/
theorem dedekindPsi_of_grossenCards (hC : GrossenCards) : DedekindPsi :=
  dedekindPsi_of_zetaCards fun K _ _ ↦ by
    obtain ⟨D, w₀, d₀, _, _, _, hZ, _⟩ := hC K
    exact ⟨D, w₀, d₀, hZ⟩

/-- **`GrossenPNT` from the Grössencharacter cards alone.** -/
theorem grossenPNT_of_cards' (hC : GrossenCards) : GrossenPNT :=
  grossenPNT_of_cards weightPNT hC (dedekindPsi_of_grossenCards hC)

end ManinKP.Kai

end

section

/-! # Kai's Corollary 9.2 (U²) from the box PNT error alone

Three of the four arcs of `kaiCor92U2_of_arcs` are proved: `cramerBoxCount`, `cramerMinorArc`
and `MinorArcPrimeBound` (from `TypeII.typeIIFinal`). The only remaining input is
`BoxPNTError`. -/

namespace ManinKP.Kai

/-- The minor-arc prime bound, unconditionally. -/
theorem minorArcPrimeBound_proved : MinorArcPrimeBound :=
  minorArcPrimeBound_of_typeII TypeII.typeIIFinal

/-- **Kai's Corollary 9.2 (U² form)** from the prime number theorem in boxes. -/
theorem kaiCor92U2_of_boxPNTError (hP : BoxPNTError) : PrimeAP3.KaiCor92U2 :=
  kaiCor92U2_of_arcs hP cramerBoxCount minorArcPrimeBound_proved cramerMinorArc

end ManinKP.Kai

end

section

/-! # `BoxPNTError` from `HeckePrimeSumError`

Step A (F17, `cellSumError_of_hecke`) composed with Step B (F18, `boxPNTError_of_cellSum`).
-/

namespace ManinKP.Kai

open ManinKP.PrimeAP3

/-- **The box prime number theorem from the Hecke prime sum estimate.** -/
theorem boxPNTError_of_hecke (hH : HeckePrimeSumError) : BoxPNTError :=
  boxPNTError_of_cellSum (cellSumError_of_hecke hH)

end ManinKP.Kai

end

section

/-!
# Lane F20, final: `GrossenCards`, unconditionally

`grossenCards : GrossenCards` from F21's `zetaCard_exists` and K2's `siegel_zero_free`.
-/

namespace ManinKP.Kai

theorem rayClassSiegel : RayClassSiegel := fun K _ _ _ hε => siegel_zero_free K hε

/-- **`GrossenCards` holds.** -/
theorem grossenCards : GrossenCards :=
  grossenCards_of_zetaCard rayClassSiegel zetaCard_exists

end ManinKP.Kai

end

section

namespace ManinKP.DischargeRayClassTau

/-- Reuse the prime progression theorem needed for Zywina's construction. -/
theorem rayClassPrimes_proved (hAP : ManinKP.PrimeAP3NumberField) :
    ManinKP.ZywinaCount.RayClassPrimes :=
  ManinKP.RayClassTauCore.rayClassPrimes_core hAP

end ManinKP.DischargeRayClassTau

end

section

/-!
# Discharge of `MultiquadraticFrobenius` (lane P1, 2026-12-07)

`ManinKP.multiquadraticFrobenius_proved : ManinKP.ZywinaSelmer.MultiquadraticFrobenius`.

The algebra (quadratic splitting, Hensel bridge to `IsLocSq`, Fourier over `(ℤ/2)^m`) is in
`Mathproof.Manin72Full.QuadSplit`. The analytic inputs come from the mechanical port of the
TauCeti Dirichlet-density library (Apache-2.0, `Mathproof.TauCetiPort.*`):
`TauCeti.summable_absNorm_rpow_primes_of_one_lt`, `NumberField.Set.hasDirichletDensity_univ`,
`NumberField.Set.hasDirichletDensity_of_finite` and
`NumberField.Set.hasDirichletDensity_contraction`.
-/

open IsDedekindDomain NumberField

namespace ManinKP

theorem contractionStmt_proved (K : Type) [Field K] [NumberField K] :
    QuadSplit.ContractionStmt K := by
  intro F _ _ _ T S Z c hZ hmaps hc hfiber δ
  exact NumberField.Set.hasDirichletDensity_contraction hZ hmaps hc hfiber

theorem densityInputs_proved (K : Type) [Field K] [NumberField K] :
    MultiquadDensity.DensityInputs K :=
  ⟨fun _ hs => TauCeti.summable_absNorm_rpow_primes_of_one_lt hs,
   NumberField.Set.hasDirichletDensity_univ,
   fun _ hS => NumberField.Set.hasDirichletDensity_of_finite hS,
   fun x hx hns => QuadSplit.hasDirichletDensity_residue_square (contractionStmt_proved K)
     (fun _ _ _ => NumberField.Set.hasDirichletDensity_univ)
     (fun _ hS => NumberField.Set.hasDirichletDensity_of_finite hS) x hx hns⟩

/-- **Zywina's multiquadratic Chebotarev input, proved.** -/
theorem multiquadraticFrobenius_proved : ZywinaSelmer.MultiquadraticFrobenius :=
  MultiquadDensity.multiquadraticFrobenius_of_densityInputs densityInputs_proved

end ManinKP

end

section

/-!
# Hilbert reciprocity for number fields, discharged (lane P2-UP, Lean v4.36, native TauCeti)

TauCeti @d91980b (Apache-2.0) is imported natively; nothing here is ported.
* `TauCeti.ClassFieldTheory.hilbertProductFormula` proves Hilbert's product formula cohomologically:
  the local invariants of the Kummer cup class sum to zero.
* `TauCeti.finprod_hilbertSymbol_mul_prod_hilbertSymbol_eq_hilbertSign` identifies those local
  invariants with the norm-equation symbols at the completions `v.adicCompletion K` and at the real
  places.
* `TauCeti.hasFiniteMulSupport_hilbertSymbol_unitAtFinitePlace` gives finite support.

Together these are `NormSymbolProductFormula`, hence `ZywinaSelmer.QuadraticReciprocityK`.
-/

namespace ManinKP.DischargeReciprocity

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField TauCeti

theorem hilbertSymbol_eq_normSym {F : Type*} [Field F] (a b : Fˣ) :
    TauCeti.hilbertSymbol a b = normSym (a : F) (b : F) := by
  classical
  by_cases h : ∃ x y : F, (b : F) = x ^ 2 - a * y ^ 2
  · rw [(TauCeti.hilbertSymbol_eq_one_iff a b).mpr h, (normSym_eq_one_iff _ _).mpr h]
  · rw [(TauCeti.hilbertSymbol_eq_neg_one_iff a b).mpr h,
      normSym_ne_one (fun h1 => h ((normSym_eq_one_iff _ _).mp h1))]

open scoped Classical in
theorem normSymbolProductFormula_proved : NormSymbolProductFormula := by
  intro K _ _ a b ha hb
  let a' : Kˣ := Units.mk0 a ha
  let b' : Kˣ := Units.mk0 b hb
  have hfin := TauCeti.hasFiniteMulSupport_hilbertSymbol_unitAtFinitePlace a' b'
  have hprod : (∏ᶠ v : HeightOneSpectrum (𝓞 K),
        hilbertSymbol (v.unitAtFinitePlace a') (v.unitAtFinitePlace b')) *
      ∏ w : {w : InfinitePlace K // w.IsReal},
        hilbertSymbol (unitAtRealPlace w a') (unitAtRealPlace w b') = 1 := by
    rw [finprod_hilbertSymbol_mul_prod_hilbertSymbol_eq_hilbertSign,
      ClassFieldTheory.hilbertProductFormula a' b', hilbertSign_zero]
  have hf : (fun v : HeightOneSpectrum (𝓞 K) =>
      hilbertSymbol (v.unitAtFinitePlace a') (v.unitAtFinitePlace b')) =
      fun v => normSym (algebraMap K (v.adicCompletion K) a)
        (algebraMap K (v.adicCompletion K) b) := by
    funext v
    rw [hilbertSymbol_eq_normSym, unitAtFinitePlace_apply, unitAtFinitePlace_apply]
    simp [a', b']
  have hr : ∀ w : {w : InfinitePlace K // w.IsReal},
      hilbertSymbol (unitAtRealPlace w a') (unitAtRealPlace w b') =
      normSym (InfinitePlace.embedding_of_isReal w.2 a)
        (InfinitePlace.embedding_of_isReal w.2 b) := by
    intro w
    rw [hilbertSymbol_eq_normSym, unitAtRealPlace_apply, unitAtRealPlace_apply]
    simp [a', b']
  refine ⟨?_, ?_⟩
  · rw [← hf]; exact hfin
  · rw [← hf, ← Fintype.prod_congr _ _ hr]
    convert hprod

/-- **Hilbert reciprocity for number fields** (`ZywinaSelmer.QuadraticReciprocityK`), proved. -/
theorem quadraticReciprocityK_proved : ZywinaSelmer.QuadraticReciprocityK :=
  quadraticReciprocityK_of_productFormula normSymbolProductFormula_proved

end ManinKP.DischargeReciprocity

end

section

/-! # Lane P3c (v4.36 only): `CasselsSelmerRatio` unconditionally

`QuadraticReciprocityK` from P2-UP (`DischargeReciprocityTau`, native TauCeti Hilbert reciprocity),
`MultiquadraticFrobenius` from P1 (`DischargeFrobenius`, native TauCeti Dirichlet density), the local
package from P3c (`DischargeCasselsDyadicTau`, `DischargeCasselsSizeTau`). -/

namespace ManinKP.DischargeCasselsTau

/-- **Cassels' Selmer-ratio formula (Cassels 1965, Thm 1.1), PROVED.** -/
theorem casselsSelmerRatio_proved : ZywinaPhiHat.CasselsSelmerRatio :=
  casselsSelmerRatio_of_QR_MF DischargeReciprocity.quadraticReciprocityK_proved
    multiquadraticFrobenius_proved

end ManinKP.DischargeCasselsTau

end

section

/-! # Lane P3: `WeakApproxSquareClasses` proved

Mathlib's abstract weak approximation (`AbsoluteValue.denseRange_algebraMap_pi`) for the family
`{|.|_p : p in T} + {infinite places}` (pairwise inequivalent, nontrivial), plus local constancy of square
classes (lane 15's dyadic Hensel `sqClass_eq_of_close`) and the sign criterion at real places.
-/

namespace ManinKP.DischargeWeakApprox

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Topology Filter
open ManinKP.ZywinaPhiHat ManinKP.ZywinaRegions ManinKP.ZywinaDyadic
open scoped NNReal

variable {K : Type} [Field K] [NumberField K]

lemma hb2 : (1 : ℝ≥0) < 2 := by norm_num

/-- The `p`-adic absolute value with base `2`. -/
noncomputable abbrev pAbv (p : HeightOneSpectrum (𝓞 K)) : AbsoluteValue K ℝ := p.adicAbv hb2

lemma pAbv_lt_iff (p : HeightOneSpectrum (𝓞 K)) {x y : K} :
    pAbv p x < pAbv p y ↔ p.valuation K x < p.valuation K y := by
  show ((WithZeroMulInt.toNNReal (ne_zero_of_lt hb2) (p.valuation K x) : ℝ≥0) : ℝ) <
    ((WithZeroMulInt.toNNReal (ne_zero_of_lt hb2) (p.valuation K y) : ℝ≥0) : ℝ) ↔ _
  rw [NNReal.coe_lt_coe]
  exact (WithZeroMulInt.toNNReal_strictMono hb2).lt_iff_lt

lemma pAbv_nontrivial (p : HeightOneSpectrum (𝓞 K)) : (pAbv p).IsNontrivial := by
  obtain ⟨π, hπ⟩ := p.intValuation_exists_uniformizer
  refine ⟨algebraMap (𝓞 K) K π, ?_, ?_⟩
  · intro h
    rw [(IsFractionRing.injective (𝓞 K) K).eq_iff' (map_zero _)] at h
    rw [h, map_zero] at hπ
    exact WithZero.zero_ne_coe hπ
  · intro h
    have h1 : pAbv p (algebraMap (𝓞 K) K π) < 1 := by
      rw [adicAbv_coe_lt_one_iff]
      rw [← intValuation_lt_one_iff_mem, hπ]
      exact WithZero.coe_lt_one.2 (by decide)
    rw [h] at h1; exact lt_irrefl _ h1

lemma not_isEquiv_pp {p q : HeightOneSpectrum (𝓞 K)} (hpq : p ≠ q) :
    ¬ (pAbv p).IsEquiv (pAbv q) := by
  intro h
  have : ¬ p.asIdeal ≤ q.asIdeal := by
    intro hle
    exact hpq (HeightOneSpectrum.ext (p.isMaximal.eq_of_le q.isPrime.ne_top hle))
  obtain ⟨x, hxp, hxq⟩ := Set.not_subset.1 this
  have h1 : pAbv p (algebraMap (𝓞 K) K x) < 1 := (adicAbv_coe_lt_one_iff _ _ _).2 hxp
  have h2 : pAbv q (algebraMap (𝓞 K) K x) = 1 := (adicAbv_coe_eq_one_iff _ _ _).2 hxq
  rw [h.lt_one_iff] at h1
  rw [h2] at h1; exact lt_irrefl _ h1

lemma infPlace_two (w : InfinitePlace K) : w (2 : K) = 2 := by
  rw [← InfinitePlace.norm_embedding_eq, map_ofNat]; simp

lemma not_isEquiv_pw (p : HeightOneSpectrum (𝓞 K)) (w : InfinitePlace K) :
    ¬ (pAbv p).IsEquiv w.1 := by
  intro h
  have h1 : pAbv p (2 : K) ≤ 1 := by
    have := adicAbv_coe_le_one (K := K) p hb2 (2 : 𝓞 K)
    rwa [map_ofNat] at this
  rw [h.le_one_iff] at h1
  have : w.1 (2 : K) = 2 := infPlace_two w
  rw [this] at h1; norm_num at h1

/-- The family of absolute values `T ⊕ S∞`. -/
noncomputable def abvFam (T : Finset (HeightOneSpectrum (𝓞 K))) :
    (T ⊕ InfinitePlace K) → AbsoluteValue K ℝ
  | .inl p => pAbv p.1
  | .inr w => w.1

lemma abvFam_nontrivial (T : Finset (HeightOneSpectrum (𝓞 K))) (i : T ⊕ InfinitePlace K) :
    (abvFam T i).IsNontrivial := by
  rcases i with p | w
  · exact pAbv_nontrivial p.1
  · exact w.isNontrivial

lemma abvFam_pairwise (T : Finset (HeightOneSpectrum (𝓞 K))) :
    Pairwise fun i j => ¬ (abvFam T i).IsEquiv (abvFam T j) := by
  rintro (p | w) (q | u) hne
  · exact not_isEquiv_pp (fun h => hne (congrArg Sum.inl (Subtype.ext h)))
  · exact not_isEquiv_pw p.1 u
  · exact fun h => not_isEquiv_pw q.1 w h.symm
  · exact fun h => hne (congrArg Sum.inr ((InfinitePlace.eq_iff_isEquiv).2 h))

/-- **Weak approximation** in the form used: for targets `k i ∈ K` and radii `ε i > 0`, some
`x ∈ K` is `ε i`-close to `k i` in every absolute value of the family. -/
theorem exists_close (T : Finset (HeightOneSpectrum (𝓞 K))) (k : T ⊕ InfinitePlace K → K)
    (ε : T ⊕ InfinitePlace K → ℝ) (hε : ∀ i, 0 < ε i) :
    ∃ x : K, ∀ i, abvFam T i (x - k i) < ε i := by
  have hd := AbsoluteValue.denseRange_algebraMap_pi (abvFam_nontrivial T) (abvFam_pairwise T)
  set U : Set ((i : T ⊕ InfinitePlace K) → WithAbs (abvFam T i)) :=
    ⋂ i, (fun f => f i) ⁻¹' Metric.ball (WithAbs.toAbs (abvFam T i) (k i)) (ε i)
  have hU : IsOpen U := isOpen_iInter_of_finite fun i =>
    Metric.isOpen_ball.preimage (continuous_apply i)
  have hne : (U).Nonempty := ⟨fun i => WithAbs.toAbs (abvFam T i) (k i), by
    simp only [U, Set.mem_iInter, Set.mem_preimage]
    intro i; exact Metric.mem_ball_self (hε i)⟩
  obtain ⟨x, hx⟩ := hd.exists_mem_open hU hne
  refine ⟨x, fun i => ?_⟩
  have := Set.mem_iInter.1 hx i
  simp only [Set.mem_preimage, Metric.mem_ball] at this
  rw [dist_eq_norm] at this
  exact this

end ManinKP.DischargeWeakApprox
namespace ManinKP.DischargeWeakApprox

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Topology Filter
open ManinKP.ZywinaPhiHat ManinKP.ZywinaRegions ManinKP.ZywinaDyadic
open scoped NNReal

variable {K : Type} [Field K] [NumberField K]

lemma ringEquivReal_algebraMap (w : InfinitePlace K) (hw : w.IsReal) (x : K) :
    InfinitePlace.Completion.ringEquivRealOfIsReal hw (algebraMap K w.Completion x) =
      InfinitePlace.embedding_of_isReal hw x := by
  rw [InfinitePlace.Completion.ringEquivRealOfIsReal_apply, InfinitePlace.Completion.algebraMap_apply]
  exact InfinitePlace.Completion.extensionEmbeddingOfIsReal_coe hw _

lemma isSquare_real_iff (w : InfinitePlace K) (hw : w.IsReal) (u : w.Completion) :
    IsSquare u ↔ 0 ≤ InfinitePlace.Completion.ringEquivRealOfIsReal hw u := by
  set e := InfinitePlace.Completion.ringEquivRealOfIsReal hw
  constructor
  · rintro ⟨r, rfl⟩; rw [map_mul]; exact mul_self_nonneg _
  · intro hu
    refine ⟨e.symm (Real.sqrt (e u)), ?_⟩
    apply e.injective
    rw [map_mul, RingEquiv.apply_symm_apply, Real.mul_self_sqrt hu]

lemma isSquare_complex (w : InfinitePlace K) (hw : w.IsComplex) (u : w.Completion) :
    IsSquare u := by
  set e := InfinitePlace.Completion.ringEquivComplexOfIsComplex hw
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (e u) (by norm_num : 0 < 2)
  refine ⟨e.symm r, ?_⟩
  apply e.injective
  rw [map_mul, RingEquiv.apply_symm_apply, ← sq, hr]

lemma isSquare_mul_inv_of {F : Type*} [Field F] {y t : F} (h : IsSquare (y * t)) :
    IsSquare (y * t⁻¹) := by
  obtain ⟨r, hr⟩ := h
  by_cases ht : t = 0
  · subst ht; simp
  · refine ⟨r * t⁻¹, ?_⟩
    calc y * t⁻¹ = (y * t) * t⁻¹ * t⁻¹ := by field_simp
      _ = _ := by rw [hr]; ring

open Classical in
/-- **Weak approximation for square classes** (lane 9's `WeakApproxSquareClasses`), proved. -/
theorem weakApproxSquareClasses_proved : ZywinaSelmer.WeakApproxSquareClasses := by
  intro K _ _ T t s
  -- finite-place targets in `K`
  have hfin : ∀ p : HeightOneSpectrum (𝓞 K), ∃ k : K, k ≠ 0 ∧
      Valued.v (algebraMap K (p.adicCompletion K) k - (t p : p.adicCompletion K)) <
        Valued.v (4 : p.adicCompletion K) * Valued.v ((t p : p.adicCompletion K)) := by
    intro p
    have ht0 : (t p : p.adicCompletion K) ≠ 0 := (t p).ne_zero
    have hcl : (t p : p.adicCompletion K) ∈
        closure (Set.range (algebraMap K (p.adicCompletion K))) := by
      rw [(denseRange_algebraMap K p).closure_range]; trivial
    obtain ⟨_, hk, ⟨k, rfl⟩⟩ := mem_closure_iff_nhds.1 hcl _
      (ball_mem_nhds (t p : p.adicCompletion K) (4 * (t p : p.adicCompletion K))
        (mul_ne_zero (four_ne_zero_adic p) ht0))
    simp only [Set.mem_setOf_eq, map_mul] at hk
    exact ⟨k, fun hk0 => ne_zero_of_close ht0 hk (by rw [hk0, map_zero]), hk⟩
  choose kf hkf0 hkf using hfin
  let kw : InfinitePlace K → K := fun w => if IsSquare (s w : w.Completion) then 1 else -1
  let k : T ⊕ InfinitePlace K → K := fun i => match i with
    | .inl p => kf p.1
    | .inr w => kw w
  let ε : T ⊕ InfinitePlace K → ℝ := fun i => match i with
    | .inl p => pAbv p.1 (4 * kf p.1)
    | .inr _ => 1
  have hε : ∀ i, 0 < ε i := by
    rintro (p | w)
    · exact (pAbv p.1).pos (mul_ne_zero (by norm_num) (hkf0 p.1))
    · exact one_pos
  obtain ⟨x, hx⟩ := exists_close T k ε hε
  have hxw : ∀ w : InfinitePlace K, w (x - kw w) < 1 := fun w => hx (.inr w)
  have hx0 : x ≠ 0 := by
    intro h0
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
    have := hxw w
    rw [h0, zero_sub, ← InfinitePlace.norm_embedding_eq] at this
    simp only [kw] at this
    split_ifs at this <;> simp at this
  refine ⟨x, hx0, fun p hp => ?_, fun w => ?_⟩
  · -- finite places
    have h1 : pAbv p (x - kf p) < pAbv p (4 * kf p) := hx (.inl ⟨p, hp⟩)
    rw [pAbv_lt_iff] at h1
    set F := p.adicCompletion K
    have hk0 : algebraMap K F (kf p) ≠ 0 := (map_ne_zero _).2 (hkf0 p)
    have hclose : Valued.v (algebraMap K F x - algebraMap K F (kf p)) <
        Valued.v (4 : F) * Valued.v (algebraMap K F (kf p)) := by
      have e4 : (4 : F) * algebraMap K F (kf p) = algebraMap K F (4 * kf p) := by
        rw [map_mul, map_ofNat]
      rw [← map_mul, e4, ← map_sub]
      exact (val_algebraMap p (x - kf p)).trans_lt (h1.trans_eq (val_algebraMap p _).symm)
    have hy0 : algebraMap K F x ≠ 0 := (map_ne_zero _).2 hx0
    have ht0 : (t p : F) ≠ 0 := (t p).ne_zero
    have e1 := sqClass_eq_of_close (henselFour_adic p) hk0 hclose
    have e2 := sqClass_eq_of_close (henselFour_adic p) ht0 (hkf p)
    exact isSquare_mul_inv_of ((sqClass_eq_iff hy0 ht0).1 (e1.trans e2))
  · -- infinite places
    rcases w.isReal_or_isComplex with hw | hw
    · set e := InfinitePlace.Completion.ringEquivRealOfIsReal hw
      have hs0 : (s w : w.Completion) ≠ 0 := (s w).ne_zero
      have hd := hxw w
      rw [← InfinitePlace.norm_embedding_of_isReal hw, map_sub, Real.norm_eq_abs, abs_lt] at hd
      rw [isSquare_real_iff w hw, map_mul, map_inv₀, ringEquivReal_algebraMap]
      by_cases hs : IsSquare (s w : w.Completion)
      · have hpos := (isSquare_real_iff w hw _).1 hs
        simp only [kw, hs, if_true, map_one] at hd
        exact mul_nonneg (by linarith) (inv_nonneg.2 hpos)
      · have hneg : e (s w : w.Completion) < 0 := by
          by_contra hc; exact hs ((isSquare_real_iff w hw _).2 (not_lt.1 hc))
        simp only [kw, hs, if_false, map_neg, map_one] at hd
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (inv_nonpos.2 hneg.le)
    · exact isSquare_complex w hw _

end ManinKP.DischargeWeakApprox

end

section

/-!
# Manin's Conjecture 7.2 with six of the seven classical hypotheses discharged (v4.36)

`manin72_zywina_classical` proved 7.2 from seven named classical hypotheses. The theorem below
uses `PrimeAP3NumberField` both directly and to construct primes in prescribed square classes:

* `CasselsSelmerRatio`       — `DischargeCasselsTau.casselsSelmerRatio_proved`
* `RayClassPrimes`           — `DischargeRayClassTau.rayClassPrimes_proved`
* `QuadraticReciprocityK`    — `DischargeReciprocity.quadraticReciprocityK_proved`
* `DyadicSquareClassCount`   — `DischargeDyadic.dyadicSquareClassCount_proved`
* `WeakApproxSquareClasses`  — `DischargeWeakApprox.weakApproxSquareClasses_proved`
* `MultiquadraticFrobenius`  — `multiquadraticFrobenius_proved`

Siegel's four-squares theorem is also proved (`DischargeSiegel.siegelFourSquares_proved`).
`PrimeAP3NumberField` is reduced to Kai's Cor. 9.2 (`KaiCor92U2`) by
`ManinKP.PrimeAP3.primeAP3NumberField_of_kai`.
-/

namespace ManinKP.Manin72Discharged

open ManinKP.ZywinaRegion

theorem manin72_of_primeAP3 (hAP : PrimeAP3NumberField) :
    ∀ {m n p : ℕ} (B : (Fin m → ℤ) →ₗ[ℤ] (Fin n → ℤ) →ₗ[ℤ] (Fin p → ℤ)), B ≠ 0 →
      ¬ ComputablePred (ManinBilinear.rawSat B) :=
  manin72_zywina_classical hAP DischargeCasselsTau.casselsSelmerRatio_proved
    (DischargeRayClassTau.rayClassPrimes_proved hAP) DischargeReciprocity.quadraticReciprocityK_proved
    DischargeDyadic.dyadicSquareClassCount_proved DischargeWeakApprox.weakApproxSquareClasses_proved
    multiquadraticFrobenius_proved

end ManinKP.Manin72Discharged

end

section

/-!
# Manin 7.2 from the box prime number theorem with error term

Composition, on v4.36, of
* `ManinKP.Kai.kaiCor92U2_of_boxPNTError : BoxPNTError → KaiCor92U2`,
* `ManinKP.PrimeAP3.primeAP3NumberField_of_kai : KaiCor92U2 → PrimeAP3NumberField`,
* `ManinKP.Manin72Discharged.manin72_of_primeAP3`.

The single remaining hypothesis is `ManinKP.Kai.BoxPNTError`.
-/

namespace ManinKP.Manin72FromBox

theorem manin72_of_boxPNTError (hP : ManinKP.Kai.BoxPNTError) :
    ∀ {m n p : ℕ} (B : (Fin m → ℤ) →ₗ[ℤ] (Fin n → ℤ) →ₗ[ℤ] (Fin p → ℤ)), B ≠ 0 →
      ¬ ComputablePred (ManinBilinear.rawSat B) :=
  ManinKP.Manin72Discharged.manin72_of_primeAP3
    (ManinKP.PrimeAP3.primeAP3NumberField_of_kai (ManinKP.Kai.kaiCor92U2_of_boxPNTError hP))

end ManinKP.Manin72FromBox

end

section

/-! # Manin 7.2 from the L-function cards of Grössencharacters

Chain: `GrossenCards → GrossenPNT → HeckePrimeSumError → BoxPNTError → KaiCor92U2 →
PrimeAP3NumberField → 7.2`. -/

namespace ManinKP.Manin72FromCards

/-- **Manin's Conjecture 7.2** from the analytic cards (ζ_K and every unitary Grössencharacter). -/
theorem manin72_of_grossenCards (hC : ManinKP.Kai.GrossenCards) :
    ∀ {m n p : ℕ} (B : (Fin m → ℤ) →ₗ[ℤ] (Fin n → ℤ) →ₗ[ℤ] (Fin p → ℤ)), B ≠ 0 →
      ¬ ComputablePred (ManinBilinear.rawSat B) :=
  ManinKP.Manin72FromBox.manin72_of_boxPNTError
    (ManinKP.Kai.boxPNTError_of_hecke
      (ManinKP.Kai.heckePrimeSumError_of_grossenPNT' (ManinKP.Kai.grossenPNT_of_cards' hC)))

end ManinKP.Manin72FromCards

end

section

/-! # Manin 7.2, unconditional

`Manin72FromCards.manin72_of_grossenCards` applied to the proved cards `Kai.grossenCards`. -/

namespace ManinKP.Manin72Unconditional

/-- **Manin's Conjecture 7.2.** -/
theorem manin72_proved : ∀ {m n p : ℕ} (B : (Fin m → ℤ) →ₗ[ℤ] (Fin n → ℤ) →ₗ[ℤ] (Fin p → ℤ)), B ≠ 0 →
    ¬ ComputablePred (ManinBilinear.rawSat B) :=
  ManinKP.Manin72FromCards.manin72_of_grossenCards ManinKP.Kai.grossenCards

end ManinKP.Manin72Unconditional

end

section

/-!
# Manin's Conjecture 7.2: the proved theorem

The statement is the one in `Challenge.lean`, with the same name and the same type. The
definitions `ManinBilinear.RawTerm`, `RawEquation`, `RawSystem`, `rhsVector`, `evalTerms` and
`rawSat` used in it come from `Mathproof.ManinBilinearInput`, where they are declared exactly as in
`Challenge.lean`. The proof is `ManinKP.Manin72Unconditional.manin72_proved`.
-/

/-- **Manin's Conjecture 7.2** [Man23, Conjecture 7.2]. For every nonzero `ℤ`-bilinear map
`B : ℤ^m × ℤ^n → ℤ^p`, the problem `Q-BLIN(B)` is undecidable. -/
theorem ManinKP.Manin72Unconditional.manin72 :
    ∀ {m n p : ℕ} (B : (Fin m → ℤ) →ₗ[ℤ] (Fin n → ℤ) →ₗ[ℤ] (Fin p → ℤ)), B ≠ 0 →
      ¬ ComputablePred (ManinBilinear.rawSat B) :=
  ManinKP.Manin72Unconditional.manin72_proved

end
