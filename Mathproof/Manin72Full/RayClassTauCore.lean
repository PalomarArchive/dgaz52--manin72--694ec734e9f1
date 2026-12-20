module

public import TauCeti.NumberTheory.NumberField.Global.Approximation.SquareClass
import all TauCeti.NumberTheory.NumberField.Global.Approximation.SquareClass
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Basic
import all TauCeti.NumberTheory.NumberField.Global.RayClass.Basic
public import TauCeti.NumberTheory.LocalField.PowerSubgroup.Open
import all TauCeti.NumberTheory.LocalField.PowerSubgroup.Open
public import TauCeti.NumberTheory.LocalField.UnitFiltration.Pow.Basic
import all TauCeti.NumberTheory.LocalField.UnitFiltration.Pow.Basic
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import all TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
public import TauCeti.Topology.Algebra.GroupWithZero.Squares
import all TauCeti.Topology.Algebra.GroupWithZero.Squares
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import all TauCeti.NumberTheory.NumberField.Global.RayClass.Modulus
public import Mathproof.Manin72Full.ZywinaAssembly
@[expose] public section

/-! # Principal primes with prescribed local square classes from prime progressions

`ManinKP.RayClassTauCore.RayClassPrimesStmt` is verbatim the body of `ManinKP.ZywinaCount.RayClassPrimes`
(`Mathproof/Manin72Full/ZywinaCountRay.lean`). Proof (Zywina §3.2 / Hecke 1917):
* `exists_N_isSquare`: `1 + q^N O_q ⊆ K_q^{×2}` for some `N` (squares are open, TauCeti);
* `β₀` with prescribed square classes at `A` and at the real places
  (`TauCeti.GlobalNumberFields.exists_fieldUnit_isSquare_div_at_places`), corrected by a square
  `y²` to be a unit on `A` (`exists_fieldUnit_valuation_eq_and_signHom_eq`);
* the prime is taken from the project's own `PrimeAP3NumberField` (Kai, proved from the
  Grössencharacter cards `ManinKP.Kai.grossenCards`), which is already in the closure of the main
  theorem: with `S = A ∪ F ∪ supp β` and targets `1` on `A`, `β⁻¹` on `S \ A`, it gives a prime
  `a` of `O_{K,S}` with `a ≡ 1` deep at `A`, `v(βa) = 1` on `S`, and `a > 0` at every real place;
  `π := βa` is then a prime element of `O_K` (`π ∣ x ↔ a ∣ x` for `x ∈ O_K`).
  This replaces PaperLib's `infinite_rayClassPrimeSet` (Chebotarev), which was reached only here.
-/

namespace ManinKP.RayClassTauCore

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField NumberField.InfinitePlace
open TauCeti TauCeti.GlobalNumberFields
open scoped Topology WithZero nonZeroDivisors

/-- Verbatim body of `ManinKP.ZywinaCount.RayClassPrimes`. -/
def RayClassPrimesStmt : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (A : Finset (HeightOneSpectrum (𝓞 K)))
    (t : ∀ q : HeightOneSpectrum (𝓞 K), (q.adicCompletion K)ˣ)
    (s : ∀ w : InfinitePlace K, (w.Completion)ˣ),
    (∀ q ∈ A, Valued.v (t q : q.adicCompletion K) = 1) →
    ∀ F : Finset (HeightOneSpectrum (𝓞 K)),
      ∃ (π : 𝓞 K) (p : HeightOneSpectrum (𝓞 K)), p ∉ F ∧ p.asIdeal = Ideal.span {π} ∧
        (∀ q ∈ A, IsSquare (algebraMap K (q.adicCompletion K) (π : K) *
          ((t q : q.adicCompletion K))⁻¹)) ∧
        ∀ w : InfinitePlace K, IsSquare (algebraMap K w.Completion (π : K) * ((s w : w.Completion))⁻¹)

variable {K : Type} [Field K] [NumberField K]

theorem valued_algebraMap' (q : HeightOneSpectrum (𝓞 K)) (k : K) :
    Valued.v (algebraMap K (q.adicCompletion K) k) = q.valuation K k := by
  first
  | exact adicCompletion.valued_coe (K := K) (v := q) k
  | (rw [← adicCompletion.valued_coe]; rfl)
  | (rw [algebraMap_adicCompletion, Function.comp_apply, Algebra.algebraMap_self,
      RingHom.id_apply]; exact adicCompletion.valued_coe (K := K) (v := q) k)
  | (rw [← adicCompletion.valued_coe]; congr 1; simp [algebraMap_adicCompletion])

/-- `1 + q^N O_q ⊆ K_q^{×2}` for some `N`. -/
theorem exists_N_isSquare (q : HeightOneSpectrum (𝓞 K)) :
    ∃ N : ℕ, ∀ x : K, q.valuation K (x - 1) ≤ WithZero.exp (-(N : ℤ)) →
      IsSquare (algebraMap K (q.adicCompletion K) x) := by
  let _ : Finite (𝓞 K ⧸ q.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient q.ne_bot
  have : CharZero (q.adicCompletion K) :=
    charZero_of_injective_algebraMap (algebraMap K (q.adicCompletion K)).injective
  have hn : ((2 : ℕ) : q.adicCompletion K) ≠ 0 := Nat.cast_ne_zero.mpr two_ne_zero
  have hle := unitFiltration_le_range_powMonoidHom hn
    (i := natCastValuation (q.adicCompletion K) 2 hn + 1) fun p hp hpK hpn =>
      natCastValuation_lt_sub_one_mul_of_lt_of_dvd hn (Nat.lt_succ_self _) hp hpK hpn
  refine ⟨natCastValuation (q.adicCompletion K) 2 hn + 1 +
    natCastValuation (q.adicCompletion K) 2 hn, fun x hx => ?_⟩
  have hx' : Valued.v (algebraMap K (q.adicCompletion K) x - 1) ≤
      WithZero.exp (-((natCastValuation (q.adicCompletion K) 2 hn + 1 +
        natCastValuation (q.adicCompletion K) 2 hn : ℕ) : ℤ)) := by
    rw [← map_one (algebraMap K (q.adicCompletion K)), ← map_sub, valued_algebraMap']
    exact hx
  have hlt1 : Valued.v (algebraMap K (q.adicCompletion K) x - 1) <
      Valued.v (1 : q.adicCompletion K) := by
    rw [map_one]
    refine lt_of_le_of_lt hx' ?_
    rw [← WithZero.exp_zero]
    exact WithZero.exp_lt_exp.mpr (by omega)
  have hv1 : Valued.v (algebraMap K (q.adicCompletion K) x) = 1 := by
    rw [Valuation.map_eq_of_sub_lt Valued.v hlt1, map_one]
  have hx0 : algebraMap K (q.adicCompletion K) x ≠ 0 := fun h => by
    rw [h, map_zero] at hv1
    exact zero_ne_one hv1
  have hu : Units.mk0 _ hx0 ∈ unitFiltration (q.adicCompletion K)
      (natCastValuation (q.adicCompletion K) 2 hn + 1 +
        natCastValuation (q.adicCompletion K) 2 hn) :=
    (mem_unitFiltration_adicCompletion_iff (v := q)).mpr ⟨hv1, hx'⟩
  obtain ⟨r, hr⟩ := hle hu
  have h := congrArg Units.val hr
  refine ⟨(r : q.adicCompletion K), ?_⟩
  simpa [pow_two] using h.symm

theorem extEmb_algebraMap (w : InfinitePlace K) (hw : w.IsReal) (k : K) :
    NumberField.InfinitePlace.Completion.extensionEmbeddingOfIsReal hw
      (algebraMap K w.Completion k) = embedding_of_isReal hw k := by
  first
  | simp
  | (rw [NumberField.InfinitePlace.Completion.algebraMap_apply_eq_coe]
     exact (NumberField.InfinitePlace.Completion.extensionEmbeddingOfIsReal_coe hw
       (WithAbs.toAbs _ k)).trans (by simp))
  | (rw [NumberField.InfinitePlace.Completion.algebraMap_apply_eq_coe]; simp)

theorem isSquare_of_ringHom_bijective {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
    (hφ : Function.Bijective φ) {y : R} (h : IsSquare (φ y)) : IsSquare y := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨z, rfl⟩ := hφ.2 r
  exact ⟨z, hφ.1 (by rw [hr, map_mul])⟩

theorem isSquare_complexPlace (w : InfinitePlace K) (hw : w.IsComplex) (y : w.Completion) :
    IsSquare y := by
  let φ := NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex hw
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_eq_mul_self (φ y)
  exact ⟨φ.symm c, φ.injective (by rw [hc, map_mul, RingEquiv.apply_symm_apply])⟩

/-- A nonzero element of `K` is a unit at all but finitely many finite places. -/
theorem exists_valuation_eq_one_off (k : K) (hk : k ≠ 0) :
    ∃ D : Finset (HeightOneSpectrum (𝓞 K)), ∀ v ∉ D, v.valuation K k = 1 := by
  classical
  obtain ⟨n, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) k
  have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hk (by simp)
  have hI : Ideal.span {n * d} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact mul_ne_zero hn0 hd0
  refine ⟨(Ideal.finite_factors hI).toFinset, fun v hv => ?_⟩
  rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq] at hv
  have h1 : ∀ r : 𝓞 K, r ∣ n * d → v.intValuation r = 1 := fun r hr =>
    le_antisymm (v.intValuation_le_one r) (not_lt.mp fun h =>
      hv (((v.intValuation_lt_one_iff_dvd r).mp h).trans
        (Ideal.dvd_iff_le.mpr (Ideal.span_singleton_le_span_singleton.mpr hr))))
  rw [map_div₀, v.valuation_of_algebraMap, v.valuation_of_algebraMap,
    h1 n (dvd_mul_right n d), h1 d (dvd_mul_left d n), div_one]

theorem rayClassPrimes_core (hAP : ManinKP.PrimeAP3NumberField) : RayClassPrimesStmt := by
  intro K _ _ A t s ht F
  classical
  -- real targets read in `ℝ`
  let T : Finset {w : InfinitePlace K // w.IsReal} := Finset.univ
  have hb0 : ∀ w : {w : InfinitePlace K // w.IsReal},
      NumberField.InfinitePlace.Completion.extensionEmbeddingOfIsReal w.2
        (s w.1 : w.1.Completion) ≠ 0 := fun w =>
    (map_ne_zero _).mpr (s w.1).ne_zero
  let b : T → ℝˣ := fun w => Units.mk0 _ (hb0 w.1)
  obtain ⟨β0, hβ0f, hβ0r⟩ := exists_fieldUnit_isSquare_div_at_places A T (fun v => t v.1) b
  -- `β₀` has even valuation on `A`
  have hm : ∀ q : HeightOneSpectrum (𝓞 K), ∃ m : ℤ,
      q ∈ A → q.valuation K (β0 : K) = WithZero.exp (2 * m) := by
    intro q
    by_cases hq : q ∈ A
    · obtain ⟨r, hr⟩ := hβ0f ⟨q, hq⟩
      have h1 : Valued.v (algebraMap K (q.adicCompletion K) (β0 : K)) =
          Valued.v r * Valued.v r := by
        have := congrArg Valued.v hr
        rwa [map_div₀, ht q hq, div_one, map_mul] at this
      have hne : Valued.v (algebraMap K (q.adicCompletion K) (β0 : K)) ≠ 0 := by
        rw [Valuation.ne_zero_iff, map_ne_zero_iff _ (algebraMap K _).injective]
        exact β0.ne_zero
      have hr0 : Valued.v r ≠ 0 := fun h => hne (by rw [h1, h, zero_mul])
      refine ⟨WithZero.log (Valued.v r), fun _ => ?_⟩
      rw [← valued_algebraMap', h1, two_mul, WithZero.exp_add, WithZero.exp_log hr0]
    · exact ⟨0, fun h => absurd h hq⟩
  choose m hm using hm
  obtain ⟨y, hy, -⟩ := exists_fieldUnit_valuation_eq_and_signHom_eq A (fun q => -m q) (fun _ => 1)
  let β : Kˣ := β0 * y * y
  have hβval : ∀ q ∈ A, q.valuation K (β : K) = 1 := by
    intro q hq
    simp only [β, Units.val_mul, map_mul, hm q hq, hy q hq]
    rw [← WithZero.exp_add, ← WithZero.exp_add, show 2 * m q + -m q + -m q = 0 by ring,
      WithZero.exp_zero]
  -- `β` is a unit outside a finite set `D`
  obtain ⟨D, hD⟩ := exists_valuation_eq_one_off (β : K) β.ne_zero
  have hβv0 : ∀ q : HeightOneSpectrum (𝓞 K), q.valuation K (β : K) ≠ 0 := fun q => by
    rw [Ne, map_eq_zero]
    exact β.ne_zero
  -- the local exponents and the precision
  choose N hN using fun q : HeightOneSpectrum (𝓞 K) => exists_N_isSquare q
  let S : Finset (HeightOneSpectrum (𝓞 K)) := A ∪ F ∪ D
  let L : HeightOneSpectrum (𝓞 K) → ℤ := fun q => WithZero.log (q.valuation K (β : K))
  let M : ℕ := S.sup fun q => N q + (L q).natAbs + 1
  have hM : ∀ q ∈ S, N q + (L q).natAbs + 1 ≤ M := fun q hq =>
    Finset.le_sup (f := fun q => N q + (L q).natAbs + 1) hq
  let a₀ : HeightOneSpectrum (𝓞 K) → K := fun q => if q ∈ A then 1 else (β : K)⁻¹
  obtain ⟨a, b', ha0, -, hball, hreal, hpa, -⟩ :=
    hAP K S a₀ a₀ M (1 / 2) (by norm_num)
  have haK0 : (a : K) ≠ 0 := fun h => ha0 (Subtype.ext h)
  have hSA : ∀ q ∈ A, q ∈ S := fun q hq =>
    Finset.mem_union_left _ (Finset.mem_union_left _ hq)
  have hSF : ∀ q ∈ F, q ∈ S := fun q hq =>
    Finset.mem_union_left _ (Finset.mem_union_right _ hq)
  have hSD : ∀ q ∉ S, q ∉ D := fun q hq h => hq (Finset.mem_union_right _ h)
  -- `a ≡ 1` deep at `A`
  have hballA : ∀ q ∈ A, q.valuation K ((a : K) - 1) ≤ WithZero.exp (-(M : ℤ)) := by
    intro q hq
    have h := (hball q (hSA q hq)).1
    simp only [InAdicBall, a₀, if_pos hq] at h
    exact h
  -- `v(βa) = 1` on `S`
  have hvS : ∀ q ∈ S, q.valuation K ((β : K) * (a : K)) = 1 := by
    intro q hqS
    have hMq := hM q hqS
    by_cases hqA : q ∈ A
    · have hlt : q.valuation K ((a : K) - 1) < q.valuation K (1 : K) := by
        rw [map_one]
        refine lt_of_le_of_lt (hballA q hqA) ?_
        rw [← WithZero.exp_zero]
        exact WithZero.exp_lt_exp.mpr (by omega)
      rw [map_mul, hβval q hqA, Valuation.map_eq_of_sub_lt _ hlt, map_one, one_mul]
    · have h := (hball q hqS).1
      simp only [InAdicBall, a₀, if_neg hqA] at h
      have hexp : q.valuation K (β : K) = WithZero.exp (L q) := (WithZero.exp_log (hβv0 q)).symm
      have hinv : q.valuation K ((β : K)⁻¹) = WithZero.exp (-L q) := by
        rw [map_inv₀, hexp, WithZero.exp_neg]
      have hlt : q.valuation K ((a : K) - (β : K)⁻¹) < q.valuation K ((β : K)⁻¹) := by
        rw [hinv]
        refine lt_of_le_of_lt h (WithZero.exp_lt_exp.mpr ?_)
        have := Int.le_natAbs (a := L q)
        omega
      rw [map_mul, Valuation.map_eq_of_sub_lt _ hlt, ← map_mul, mul_inv_cancel₀ β.ne_zero, map_one]
  -- `π := βa` is integral
  have hint : ∀ v : HeightOneSpectrum (𝓞 K), v.valuation K ((β : K) * (a : K)) ≤ 1 := by
    intro v
    by_cases hv : v ∈ S
    · exact (hvS v hv).le
    · rw [map_mul, hD v (hSD v hv), one_mul]
      exact a.2 v (by simpa using hv)
  obtain ⟨π, hπ⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K _ hint
  have hπK : (π : K) = (β : K) * (a : K) := hπ
  have hπ0 : π ≠ 0 := by
    rintro rfl
    have : ((0 : 𝓞 K) : K) = (β : K) * (a : K) := hπK
    have h0 : ((0 : 𝓞 K) : K) = 0 := by simp
    rw [h0] at this
    exact mul_ne_zero β.ne_zero haK0 this.symm
  have hinj : Function.Injective (algebraMap (𝓞 K) K) := IsFractionRing.injective (𝓞 K) K
  -- divisibility by `π` in `O_K` is divisibility by `a` in `O_{K,S}`
  let ι : 𝓞 K → (S : Set (HeightOneSpectrum (𝓞 K))).integer K := fun x =>
    ⟨algebraMap (𝓞 K) K x, fun v _ => v.valuation_le_one x⟩
  have hdiv : ∀ x : 𝓞 K, a ∣ ι x → π ∣ x := by
    rintro x ⟨c, hc⟩
    have hc' : algebraMap (𝓞 K) K x = (a : K) * (c : K) := congrArg Subtype.val hc
    have hz : ∀ v : HeightOneSpectrum (𝓞 K),
        v.valuation K (algebraMap (𝓞 K) K x / (π : K)) ≤ 1 := by
      intro v
      by_cases hv : v ∈ S
      · rw [map_div₀, show ((π : 𝓞 K) : K) = algebraMap (𝓞 K) K π from rfl, hπ, hvS v hv,
          div_one]
        exact v.valuation_le_one x
      · have e : algebraMap (𝓞 K) K x / (π : K) = (c : K) / (β : K) := by
          rw [hc', hπK]
          field_simp
        rw [e, map_div₀, hD v (hSD v hv), div_one]
        exact c.2 v (by simpa using hv)
    obtain ⟨w, hw⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K _ hz
    refine ⟨w, hinj ?_⟩
    have hπK0 : (π : K) ≠ 0 := by rw [hπK]; exact mul_ne_zero β.ne_zero haK0
    rw [map_mul, hw, show algebraMap (𝓞 K) K π = (π : K) from rfl]
    field_simp
  have hmul : ∀ x : 𝓞 K, π ∣ x → a ∣ ι x := by
    rintro x ⟨d, rfl⟩
    refine ⟨⟨(β : K) * algebraMap (𝓞 K) K d, fun v hv => ?_⟩, Subtype.ext ?_⟩
    · rw [map_mul, hD v (hSD v (by simpa using hv)), one_mul]
      exact v.valuation_le_one d
    · show algebraMap (𝓞 K) K (π * d) = (a : K) * ((β : K) * algebraMap (𝓞 K) K d)
      rw [map_mul, show algebraMap (𝓞 K) K π = (π : K) from rfl, hπK]
      ring
  have hιmul : ∀ x y : 𝓞 K, ι (x * y) = ι x * ι y := fun x y => Subtype.ext (map_mul _ x y)
  have hπprime : Prime π := by
    refine ⟨hπ0, fun hu => hpa.not_unit ?_, fun x y hxy => ?_⟩
    · obtain ⟨u, hu⟩ := isUnit_iff_dvd_one.mp hu
      refine IsUnit.of_mul_eq_one (a := a) ⟨(β : K) * algebraMap (𝓞 K) K u, fun v hv => ?_⟩ ?_
      · rw [map_mul, hD v (hSD v (by simpa using hv)), one_mul]
        exact v.valuation_le_one u
      · apply Subtype.ext
        have h1 := congrArg (algebraMap (𝓞 K) K) hu
        rw [map_one, map_mul, show algebraMap (𝓞 K) K π = (π : K) from rfl, hπK] at h1
        show (a : K) * ((β : K) * algebraMap (𝓞 K) K u) = 1
        linear_combination -h1
    · have h := hmul _ hxy
      rw [hιmul] at h
      rcases hpa.2.2 _ _ h with h' | h'
      · exact Or.inl (hdiv x h')
      · exact Or.inr (hdiv y h')
  let p : HeightOneSpectrum (𝓞 K) :=
    ⟨Ideal.span {π}, (Ideal.span_singleton_prime hπ0).mpr hπprime, by
      rw [Ne, Ideal.span_singleton_eq_bot]; exact hπ0⟩
  have hpF : p ∉ F := by
    intro hp
    have h1 := hvS p (hSF p hp)
    rw [← hπK] at h1
    have h2 : p.valuation K (algebraMap (𝓞 K) K π) < 1 :=
      (p.valuation_lt_one_iff_mem π).mpr (Ideal.mem_span_singleton_self π)
    rw [show algebraMap (𝓞 K) K π = (π : K) from rfl, h1] at h2
    exact lt_irrefl _ h2
  refine ⟨π, p, hpF, rfl, ?_, ?_⟩
  · intro q hq
    have hxsq : IsSquare (algebraMap K (q.adicCompletion K) (a : K)) :=
      hN q (a : K) (le_trans (hballA q hq)
        (WithZero.exp_le_exp.mpr (by have := hM q (hSA q hq); omega)))
    have e : algebraMap K (q.adicCompletion K) (π : K) * ((t q : q.adicCompletion K))⁻¹ =
        (algebraMap K (q.adicCompletion K) (β0 : K) / (t q : q.adicCompletion K)) *
          (algebraMap K (q.adicCompletion K) (y : K) * algebraMap K (q.adicCompletion K) (y : K)) *
          algebraMap K (q.adicCompletion K) (a : K) := by
      rw [hπK]
      simp only [β, Units.val_mul, map_mul]
      ring
    rw [e]
    exact ((hβ0f ⟨q, hq⟩).mul ⟨_, rfl⟩).mul hxsq
  · intro w
    by_cases hw : w.IsReal
    · refine isSquare_of_ringHom_bijective
        (NumberField.InfinitePlace.Completion.extensionEmbeddingOfIsReal hw)
        (NumberField.InfinitePlace.Completion.bijective_extensionEmbeddingOfIsReal hw) ?_
      have hxpos : 0 < embedding_of_isReal hw (a : K) :=
        (ManinKP.real_order_of_ratio_near_half (hreal w hw).1 (hreal w hw).2).1
      have hβ0w := hβ0r ⟨⟨w, hw⟩, Finset.mem_univ _⟩
      have e : NumberField.InfinitePlace.Completion.extensionEmbeddingOfIsReal hw
          (algebraMap K w.Completion (π : K) * ((s w : w.Completion))⁻¹) =
          (embedding_of_isReal hw (β0 : K) / (b ⟨⟨w, hw⟩, Finset.mem_univ _⟩ : ℝ)) *
            (embedding_of_isReal hw (y : K) * embedding_of_isReal hw (y : K)) *
            embedding_of_isReal hw (a : K) := by
        rw [map_mul, map_inv₀, extEmb_algebraMap, hπK]
        simp only [β, b, Units.val_mul, map_mul, Units.val_mk0]
        ring
      rw [e]
      exact (hβ0w.mul ⟨_, rfl⟩).mul ⟨Real.sqrt _, (Real.mul_self_sqrt hxpos.le).symm⟩
    · exact isSquare_complexPlace w (not_isReal_iff_isComplex.mp hw) _

end ManinKP.RayClassTauCore
