module

public import Mathproof.Manin72Full.Kai.ExplicitFormula
public import Mathproof.Manin72Full.Kai.ExplicitFormulaInstLam
public import Mathproof.Manin72Full.Kai.ExplicitFormulaInstWeight
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

section

/-!
# The explicit formula for unitary ideal weights

`explicit_formula_sqrtLog` with its two arithmetic hypotheses discharged for
`d.coeff = normCoeff K w`, `w` a unitary ideal weight:

* `lam := lamOf w` (`ExplicitFormulaInstLam`);
* `M := [K:ℚ] · hlConst` (`norm_logDeriv_normCoeff_two_le`).

The constant `efConst` is the absolute constant of `explicit_formula_sqrtLog`.
-/

open Complex MeasureTheory Set Filter Topology
open TauCeti TauCeti.LFunctions PaperLib.LSeries
open IsDedekindDomain
open scoped Real NumberField

namespace ManinKP.Kai

/-- The absolute constant of `explicit_formula_sqrtLog`. -/
noncomputable def efConst : ℝ := Classical.choose explicit_formula_sqrtLog

theorem efConst_pos : 0 < efConst := (Classical.choose_spec explicit_formula_sqrtLog).1

variable {K : Type*} [Field K] [NumberField K]

/-- **Smoothed explicit formula for a unitary ideal weight**, with the standard `√log` error,
uniform in the weight, the shift height `H`, the smooth weight `wt` and the zero-free data. -/
theorem explicit_formula_sqrtLog_weight (w : UnitaryIdealWeight K) (d : AnalyticLFunctionData)
    (hcoeff : d.coeff = normCoeff K w.1.toIdealArithmeticFunction) {H : ℝ}
    (hd : StandardL d) (hH : ShiftBound d H) (hH0 : 0 ≤ H)
    {wt : ℝ → ℂ} {b B : ℝ} (hw : SmoothWeight wt b B)
    (E : Finset ℂ) {c₀ Q D : ℝ} (hc₀ : 0 < c₀) (hQ : 0 ≤ Q) (hD : 0 < D)
    (hzf : ∀ ρ : ℂ, d.entireCompletion ρ = 0 → ρ ∉ E →
      c₀ / (Q + D * Real.log (2 * |ρ.im| + H + 5)) ≤ 1 - ρ.re)
    {x : ℝ} (hx : 3 ≤ x) (hcond : Q + D * Real.log (H + 5) ≤ Real.sqrt (Real.log x)) :
    ‖(∑' n : ℕ, lamOf w.1 n * wt (n / x)) - poleTerm d wt x +
        ∑ ρ ∈ E, (zmult d ρ : ℂ) * (x : ℂ) ^ ρ * mellin wt ρ‖ ≤
      efConst * B * lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) * x *
        Real.exp (-(min (1 / 2) (c₀ / (1 + 2 * D))) * Real.sqrt (Real.log x)) := by
  have hM : ‖logDeriv (LSeries d.coeff) 2‖ ≤ (Module.finrank ℚ K : ℝ) * hlConst := by
    rw [hcoeff]; exact norm_logDeriv_normCoeff_two_le w
  have hlam : ∀ t : ℝ, LSeries (lamOf w.1) (2 + t * I) =
      -logDeriv (LSeries d.coeff) (2 + t * I) := fun t ↦ by
    rw [hcoeff]; exact LSeries_lamOf_two_line w t
  exact (Classical.choose_spec explicit_formula_sqrtLog).2 d H _ hd hH hH0 hM (lamOf w.1)
    (lseriesSummable_lamOf_two w) hlam wt b B hw E c₀ Q D hc₀ hQ hD hzf x hx hcond

end ManinKP.Kai

end

section

/-!
# The pole term for the smooth windows

* `norm_mellin_window_sub_le_aux`, `norm_mellin_window_sub_le`, `norm_mellin_window_one_sub_le` :
  the Mellin transform of `window a b δ` at `p` is `∫_a^b y^(p-1) dy + O(δ)`; at `p = 1` it is
  `(b - a) + O(2δ)`.
* `integral_cpow_sub_one` : `∫_a^b y^(p-1) dy = (b^p - a^p)/p` for `p ≠ 0`, `0 < a ≤ b`.
* `poleTerm_eq_of_pole_one` : if the only pole is at `1`, the pole term is
  `ord_1 · x · mellin w 1`.
-/

open Complex MeasureTheory Set Filter Topology
open TauCeti.LFunctions

namespace ManinKP.Kai

theorem mellin_eq_intervalIntegral_Ioc {f : ℝ → ℂ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hz : ∀ y, y ∉ Ioc a b → f y = 0) (s : ℂ) :
    mellin f s = ∫ y in a..b, (y : ℂ) ^ (s - 1) * f y := by
  unfold mellin
  rw [intervalIntegral.integral_of_le hab]
  simp only [smul_eq_mul]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (fun y hy ↦ lt_trans ha hy.1) fun y hy ↦ ?_
  rw [hz y hy.2, mul_zero]

theorem winD_zero_eq_zero_of_le {a b δ y : ℝ} (hδ : 0 < δ) (hab : a + 2 * δ ≤ b) (hy : y ≤ a) :
    winD 0 a b δ y = 0 := by
  have h1 : (y - a) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  have h2 : (y - b) / δ + 1 ≤ 0 := by
    have : (y - b) / δ ≤ -1 := by rw [div_le_iff₀ hδ]; linarith
    linarith
  rw [winD_zero, Real.smoothTransition.zero_of_nonpos h1,
    Real.smoothTransition.zero_of_nonpos h2, sub_zero]

theorem window_eq_zero {a b δ y : ℝ} (hδ : 0 < δ) (hab : a + 2 * δ ≤ b) (hy : y ∉ Ioc a b) :
    window a b δ y = 0 := by
  rw [window_apply]
  rw [mem_Ioc, not_and_or, not_lt, not_le] at hy
  rcases hy with hy | hy
  · rw [winD_zero_eq_zero_of_le hδ hab hy, Complex.ofReal_zero]
  · rw [winD_eq_zero 0 hδ hab (Or.inr hy), Complex.ofReal_zero]

theorem continuous_window (a b δ : ℝ) : Continuous (window a b δ) :=
  continuous_iff_continuousAt.2 fun y ↦
    ((winD_hasDerivAt 0 a b δ y).ofReal_comp).continuousAt

theorem norm_window_sub_one_le {a b δ : ℝ} (hδ : 0 < δ) (hab : a + 2 * δ ≤ b) (y : ℝ) :
    ‖window a b δ y - 1‖ ≤ 1 := by
  obtain ⟨h0, h1⟩ := winD_zero_mem hδ hab y
  rw [window_apply, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, abs_le]
  exact ⟨by linarith, by linarith⟩

theorem norm_window_le_one {a b δ : ℝ} (hδ : 0 < δ) (hab : a + 2 * δ ≤ b) (y : ℝ) :
    ‖window a b δ y‖ ≤ 1 := by
  obtain ⟨h0, h1⟩ := winD_zero_mem hδ hab y
  rw [window_apply, Complex.norm_real, Real.norm_eq_abs, abs_le]
  exact ⟨by linarith, h1⟩

theorem edge_integral_bound {F : ℝ → ℂ} {a b δ c : ℝ} (hδ : 0 < δ) (hab : a + 2 * δ ≤ b)
    (hFc : ContinuousOn F (Icc a b)) (hmid : ∀ y ∈ Icc (a + δ) (b - δ), F y = 0)
    (hb : ∀ y ∈ Icc a b, ‖F y‖ ≤ c) : ‖∫ y in a..b, F y‖ ≤ 2 * c * δ := by
  have hI : ∀ u v, a ≤ u → u ≤ v → v ≤ b → IntervalIntegrable F volume u v :=
    fun u v hu huv hv ↦ (hFc.mono (by
      rw [uIcc_of_le huv]; exact Icc_subset_Icc hu hv)).intervalIntegrable
  have h1 := hI a (a + δ) le_rfl (by linarith) (by linarith)
  have h2 := hI (a + δ) (b - δ) (by linarith) (by linarith) (by linarith)
  have h3 := hI (b - δ) b (by linarith) (by linarith) le_rfl
  have h12 := hI a (b - δ) le_rfl (by linarith) (by linarith)
  have split : ∫ y in a..b, F y =
      (∫ y in a..(a + δ), F y) + (∫ y in (a + δ)..(b - δ), F y) + ∫ y in (b - δ)..b, F y := by
    rw [intervalIntegral.integral_add_adjacent_intervals h1 h2,
      intervalIntegral.integral_add_adjacent_intervals h12 h3]
  have hm : EqOn F (fun _ ↦ (0 : ℂ)) (uIcc (a + δ) (b - δ)) := fun y hy ↦ by
    rw [uIcc_of_le (by linarith)] at hy
    exact hmid y hy
  have mid : ∫ y in (a + δ)..(b - δ), F y = 0 := by
    rw [intervalIntegral.integral_congr hm, intervalIntegral.integral_zero]
  have e1 : ‖∫ y in a..(a + δ), F y‖ ≤ c * δ := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := a + δ) (C := c)
      (f := F) (fun y hy ↦ by
        rw [uIoc_of_le (by linarith)] at hy
        exact hb y ⟨hy.1.le, by linarith [hy.2]⟩)
    rwa [add_sub_cancel_left, abs_of_pos hδ] at h
  have e3 : ‖∫ y in (b - δ)..b, F y‖ ≤ c * δ := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := b - δ) (b := b) (C := c)
      (f := F) (fun y hy ↦ by
        rw [uIoc_of_le (by linarith)] at hy
        exact hb y ⟨by linarith [hy.1], hy.2⟩)
    rwa [sub_sub_cancel, abs_of_pos hδ] at h
  rw [split, mid, add_zero]
  calc ‖(∫ y in a..(a + δ), F y) + ∫ y in (b - δ)..b, F y‖
      ≤ ‖∫ y in a..(a + δ), F y‖ + ‖∫ y in (b - δ)..b, F y‖ := norm_add_le _ _
    _ ≤ c * δ + c * δ := add_le_add e1 e3
    _ = 2 * c * δ := by ring

/-- The Mellin transform of a window is the Mellin transform of the sharp cutoff up to `O(δ)`. -/
theorem norm_mellin_window_sub_le_aux {a b δ c : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hab : a + 2 * δ ≤ b) (p : ℂ) (hc : ∀ y ∈ Icc a b, ‖(y : ℂ) ^ (p - 1)‖ ≤ c) :
    ‖mellin (window a b δ) p - ∫ y in a..b, (y : ℂ) ^ (p - 1)‖ ≤ 2 * c * δ := by
  have hab' : a ≤ b := by linarith
  have hc0 : 0 ≤ c := (norm_nonneg _).trans (hc a ⟨le_rfl, hab'⟩)
  rw [mellin_eq_intervalIntegral_Ioc ha hab' (fun y hy ↦ window_eq_zero hδ hab hy)]
  have hcp : ContinuousOn (fun y : ℝ ↦ (y : ℂ) ^ (p - 1)) (Icc a b) := fun y hy ↦
    (Complex.continuousAt_ofReal_cpow_const y _
      (Or.inr (lt_of_lt_of_le ha hy.1).ne')).continuousWithinAt
  have hcw := continuous_window a b δ
  have hcpu : ContinuousOn (fun y : ℝ ↦ (y : ℂ) ^ (p - 1)) (uIcc a b) := by
    rw [uIcc_of_le hab']; exact hcp
  have hi1 : IntervalIntegrable (fun y : ℝ ↦ (y : ℂ) ^ (p - 1) * window a b δ y) volume a b :=
    (hcpu.mul hcw.continuousOn).intervalIntegrable
  have hi2 : IntervalIntegrable (fun y : ℝ ↦ (y : ℂ) ^ (p - 1)) volume a b :=
    hcpu.intervalIntegrable
  have e : (∫ y in a..b, (y : ℂ) ^ (p - 1) * window a b δ y) - ∫ y in a..b, (y : ℂ) ^ (p - 1) =
      ∫ y in a..b, (y : ℂ) ^ (p - 1) * (window a b δ y - 1) := by
    rw [← intervalIntegral.integral_sub hi1 hi2]
    exact intervalIntegral.integral_congr fun y _ ↦ by beta_reduce; ring
  rw [e]
  refine edge_integral_bound hδ hab (hcp.mul (hcw.continuousOn.sub continuousOn_const))
    (fun y hy ↦ ?_) (fun y hy ↦ ?_)
  · rw [window_apply, winD_zero_eq_one hδ hy.1 hy.2, Complex.ofReal_one, sub_self, mul_zero]
  · rw [norm_mul]
    calc ‖(y : ℂ) ^ (p - 1)‖ * ‖window a b δ y - 1‖ ≤ c * 1 :=
          mul_le_mul (hc y hy) (norm_window_sub_one_le hδ hab y) (norm_nonneg _) hc0
      _ = c := mul_one c

theorem norm_cpow_sub_one_le_two {y : ℝ} {p : ℂ} (hy : 1 / 2 ≤ y) (hp0 : 0 ≤ p.re)
    (hp1 : p.re ≤ 1) : ‖(y : ℂ) ^ (p - 1)‖ ≤ 2 := by
  have hy0 : 0 < y := by linarith
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hy0]
  have he : (p - 1).re = p.re - 1 := by simp
  rw [he]
  rcases le_total 1 y with h | h
  · exact (Real.rpow_le_one_of_one_le_of_nonpos h (by linarith)).trans (by norm_num)
  · have h2 : y⁻¹ ≤ 2 := by
      refine inv_le_of_inv_le₀ (by norm_num : (0 : ℝ) < 2) ?_
      have e2 : (2 : ℝ)⁻¹ = 1 / 2 := by norm_num
      rw [e2]; exact hy
    calc y ^ (p.re - 1) ≤ y ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hy0 h (by linarith)
      _ = y⁻¹ := Real.rpow_neg_one y
      _ ≤ 2 := h2

/-- For `0 ≤ Re p ≤ 1` and `1/2 ≤ a`: `mellin (window a b δ) p = ∫_a^b y^(p-1) dy + O(4δ)`. -/
theorem norm_mellin_window_sub_le {a b δ : ℝ} (ha : 1 / 2 ≤ a) (hδ : 0 < δ)
    (hab : a + 2 * δ ≤ b) {p : ℂ} (hp0 : 0 ≤ p.re) (hp1 : p.re ≤ 1) :
    ‖mellin (window a b δ) p - ∫ y in a..b, (y : ℂ) ^ (p - 1)‖ ≤ 4 * δ := by
  have h := norm_mellin_window_sub_le_aux (c := 2) (by linarith : 0 < a) hδ hab p
    (fun y hy ↦ norm_cpow_sub_one_le_two (ha.trans hy.1) hp0 hp1)
  linarith

/-- At the pole `p = 1`: `mellin (window a b δ) 1 = (b - a) + O(2δ)`. -/
theorem norm_mellin_window_one_sub_le {a b δ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hab : a + 2 * δ ≤ b) :
    ‖mellin (window a b δ) 1 - ((b - a : ℝ) : ℂ)‖ ≤ 2 * δ := by
  have h := norm_mellin_window_sub_le_aux (c := 1) ha hδ hab 1
    (fun y _ ↦ by rw [sub_self, Complex.cpow_zero, norm_one])
  have e : ∫ y in a..b, (y : ℂ) ^ ((1 : ℂ) - 1) = ((b - a : ℝ) : ℂ) := by
    simp only [sub_self, Complex.cpow_zero]
    rw [intervalIntegral.integral_const]
    simp
  rw [e] at h
  linarith

theorem integral_cpow_sub_one {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {p : ℂ} (hp : p ≠ 0) :
    ∫ y in a..b, (y : ℂ) ^ (p - 1) = ((b : ℂ) ^ p - (a : ℂ) ^ p) / p := by
  have h0 : (0 : ℝ) ∉ uIcc a b := by
    rw [uIcc_of_le hab]; exact fun h ↦ absurd h.1 (not_le.2 ha)
  have h := integral_cpow (a := a) (b := b) (r := p - 1)
    (Or.inr ⟨fun h ↦ hp (by linear_combination h), h0⟩)
  rwa [sub_add_cancel] at h

/-- If the only pole is at `s = 1`, the pole term is `ord_1 · x · mellin w 1`. -/
theorem poleTerm_eq_of_pole_one {d : AnalyticLFunctionData}
    (hpole : ∀ p : ℂ, d.polarOrder p ≠ 0 → p = 1) (w : ℝ → ℂ) (x : ℝ) :
    poleTerm d w x = (d.polarOrder 1 : ℂ) * x * mellin w 1 := by
  unfold poleTerm
  rw [Finset.sum_eq_single (1 : ℂ)
    (fun p hp hne ↦ absurd (hpole p (Finsupp.mem_support_iff.1 hp)) hne)
    (fun h1 ↦ by
      have h0 : d.polarOrder 1 = 0 := by simpa using h1
      rw [h0]; simp)]
  rw [Complex.cpow_one]

/-! ### Poles at `0` and `1` (F19: the completed Dedekind zeta function) -/

/-- If the poles are at `s = 0` and `s = 1` only, the pole term is
`ord_1 · x · mellin w 1 + ord_0 · mellin w 0`. -/
theorem poleTerm_eq_of_pole_zero_one {d : AnalyticLFunctionData}
    (hpole : ∀ p : ℂ, d.polarOrder p ≠ 0 → p = 0 ∨ p = 1) (w : ℝ → ℂ) (x : ℝ) :
    poleTerm d w x =
      (d.polarOrder 1 : ℂ) * x * mellin w 1 + (d.polarOrder 0 : ℂ) * mellin w 0 := by
  classical
  unfold poleTerm
  have hsub : d.polarOrder.support ⊆ {0, 1} := fun p hp ↦ by
    rcases hpole p (Finsupp.mem_support_iff.mp hp) with h | h <;> simp [h]
  rw [Finset.sum_subset hsub (fun p _ hp ↦ by
    simp only [Finsupp.mem_support_iff, not_not] at hp
    rw [hp]; simp)]
  rw [Finset.sum_pair zero_ne_one, Complex.cpow_zero, Complex.cpow_one]
  ring

/-- The Mellin transform of the window `[1/2, 1]` at the pole `p = 0` is bounded. -/
theorem norm_mellin_window_zero_le {δ : ℝ} (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) :
    ‖mellin (window (1 / 2) 1 δ) 0‖ ≤ 2 := by
  have hab : (1 / 2 : ℝ) + 2 * δ ≤ 1 := by linarith
  have h1 := norm_mellin_window_sub_le (a := 1 / 2) (b := 1) le_rfl hδ hab (p := 0)
    (by simp) (by simp)
  have h2 : ‖∫ y in (1 / 2 : ℝ)..1, (y : ℂ) ^ ((0 : ℂ) - 1)‖ ≤ 2 * |(1 : ℝ) - 1 / 2| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ by
      rw [Set.uIoc_of_le (by norm_num)] at hy
      exact norm_cpow_sub_one_le_two hy.1.le (by simp) (by simp)
  have h3 : |(1 : ℝ) - 1 / 2| = 1 / 2 := by
    rw [abs_of_pos (by norm_num)]; norm_num
  rw [h3] at h2
  calc ‖mellin (window (1 / 2) 1 δ) 0‖
      = ‖(mellin (window (1 / 2) 1 δ) 0 - ∫ y in (1 / 2 : ℝ)..1, (y : ℂ) ^ ((0 : ℂ) - 1)) +
          ∫ y in (1 / 2 : ℝ)..1, (y : ℂ) ^ ((0 : ℂ) - 1)‖ := by rw [sub_add_cancel]
    _ ≤ ‖mellin (window (1 / 2) 1 δ) 0 - ∫ y in (1 / 2 : ℝ)..1, (y : ℂ) ^ ((0 : ℂ) - 1)‖ +
          ‖∫ y in (1 / 2 : ℝ)..1, (y : ℂ) ^ ((0 : ℂ) - 1)‖ := norm_add_le _ _
    _ ≤ 4 * δ + 1 := add_le_add h1 (by linarith)
    _ ≤ 2 := by linarith

/-- Every polar order is at most the total polar order. -/
theorem polarOrder_le_polarDeg (d : AnalyticLFunctionData) (p : ℂ) :
    (d.polarOrder p : ℝ) ≤ polarDeg d := by
  by_cases hp : p ∈ d.polarOrder.support
  · unfold polarDeg
    exact Finset.single_le_sum (f := fun q ↦ (d.polarOrder q : ℝ))
      (fun _ _ ↦ Nat.cast_nonneg _) hp
  · have h0 : d.polarOrder p = 0 := by simpa using hp
    rw [h0, Nat.cast_zero]
    exact polarDeg_nonneg d

end ManinKP.Kai

end

section

/-!
# De-smoothing on one dyadic block

* `norm_lamOf_le` : `‖lamOf w n‖ ≤ [K:ℚ] · log n` (crude edge bound).
* `norm_smooth_sub_block_le` : the smoothed sum with the window `[1/2, 1]` differs from the sharp
  sum over `x/2 < n ≤ x` by at most `[K:ℚ] · log x · (2δx + 2)`.
* `lamOf_block_sqrtLog` : the sharp block sum `∑_{x/2 < n ≤ x} lamOf w n` with its main terms and
  error `≪ x · log x · exp(-(κ/5) √log x)`.
-/

open Complex MeasureTheory Set Filter Topology
open TauCeti TauCeti.LFunctions PaperLib.LSeries
open IsDedekindDomain
open scoped Real NumberField

namespace ManinKP.Kai

variable {K : Type*} [Field K] [NumberField K]

/-! ### The crude bound for `lamOf` -/

theorem ppCoeff_norm_le (w : UnitaryIdealWeight K) (pe : HeightOneSpectrum (𝓞 K) × ℕ) :
    ‖ppCoeff w.1 pe‖ ≤ Real.log (ppNorm pe) := by
  unfold ppCoeff
  rw [norm_mul, norm_pow, log_absNorm_eq, Complex.norm_real,
    Real.norm_of_nonneg (log_absNorm_nonneg pe.1)]
  have h1 : ‖w.1 pe.1.asIdeal‖ ^ (pe.2 + 1) ≤ 1 :=
    pow_le_one₀ (norm_nonneg _) (w.norm_le_one _)
  have hN : (Ideal.absNorm pe.1.asIdeal : ℝ) ≤ (ppNorm pe : ℝ) := by
    unfold ppNorm
    exact_mod_cast Nat.le_self_pow (Nat.succ_ne_zero _) _
  calc Real.log (Ideal.absNorm pe.1.asIdeal : ℝ) * ‖w.1 pe.1.asIdeal‖ ^ (pe.2 + 1)
      ≤ Real.log (Ideal.absNorm pe.1.asIdeal : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left h1 (log_absNorm_nonneg pe.1)
    _ = Real.log (Ideal.absNorm pe.1.asIdeal : ℝ) := mul_one _
    _ ≤ Real.log (ppNorm pe) :=
        Real.log_le_log (by exact_mod_cast absNorm_pos_zf pe.1) hN

theorem rationalPrimeBelow_eq_minFac (pe : HeightOneSpectrum (𝓞 K) × ℕ) :
    rationalPrimeBelow pe.1 = (ppNorm pe).minFac := by
  have hp := prime_rationalPrimeBelow pe.1
  have h := absNorm_eq_rationalPrimeBelow_pow pe.1
  have h1 := NumberField.HeightOneSpectrum.one_lt_absNorm pe.1
  have hf : ∀ f : ℕ, Ideal.absNorm pe.1.asIdeal = rationalPrimeBelow pe.1 ^ f → f ≠ 0 :=
    fun f hf h0 ↦ by
      rw [hf, h0, pow_zero] at h1; exact lt_irrefl _ h1
  unfold ppNorm
  rw [h, ← pow_mul, Nat.pow_minFac (Nat.mul_ne_zero (hf _ h) (Nat.succ_ne_zero _)),
    hp.minFac_eq]

/-- **Crude bound**: `‖lamOf w n‖ ≤ [K:ℚ] · log n`. -/
theorem norm_lamOf_le (w : UnitaryIdealWeight K) (n : ℕ) :
    ‖lamOf w.1 n‖ ≤ (Module.finrank ℚ K : ℝ) * Real.log n := by
  classical
  unfold lamOf
  have hln : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
  have hfin : ∀ u : Finset (ppNorm (K := K) ⁻¹' {n}),
      ∑ pe ∈ u, ‖ppCoeff w.1 pe.1‖ ≤ (Module.finrank ℚ K : ℝ) * Real.log n := by
    intro u
    have hterm : ∀ pe ∈ u, ‖ppCoeff w.1 pe.1‖ ≤ Real.log n := fun pe _ ↦ by
      have h := ppCoeff_norm_le w pe.1
      have e : ppNorm pe.1 = n := pe.2
      rwa [e] at h
    have hcard : u.card ≤ Module.finrank ℚ K := by
      have hinj : Function.Injective
          (fun pe : (ppNorm (K := K) ⁻¹' {n}) ↦ pe.1.1) := by
        intro pe pe' h
        have e : ppNorm pe.1 = n := pe.2
        have e' : ppNorm pe'.1 = n := pe'.2
        have h' : pe.1.1 = pe'.1.1 := h
        have hk : pe.1.2 = pe'.1.2 := by
          have h2 := NumberField.HeightOneSpectrum.one_lt_absNorm pe.1.1
          have h3 : ppNorm pe.1 = ppNorm pe'.1 := e.trans e'.symm
          unfold ppNorm at h3
          rw [← h'] at h3
          exact Nat.succ_injective (Nat.pow_right_injective h2 h3)
        exact Subtype.ext (Prod.ext h' hk)
      have hF : (u.image fun pe ↦ pe.1.1).filter
          (fun 𝔮 ↦ rationalPrimeBelow 𝔮 = n.minFac) = u.image fun pe ↦ pe.1.1 := by
        refine Finset.filter_true_of_mem fun 𝔮 h𝔮 ↦ ?_
        obtain ⟨pe, _, rfl⟩ := Finset.mem_image.1 h𝔮
        have e : ppNorm pe.1 = n := pe.2
        exact (rationalPrimeBelow_eq_minFac pe.1).trans (congrArg Nat.minFac e)
      have h := card_filter_rationalPrimeBelow_le_finrank (u.image fun pe ↦ pe.1.1) n.minFac
      rwa [hF, Finset.card_image_of_injective _ hinj] at h
    calc ∑ pe ∈ u, ‖ppCoeff w.1 pe.1‖ ≤ ∑ pe ∈ u, Real.log n := Finset.sum_le_sum hterm
      _ = (u.card : ℝ) * Real.log n := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Module.finrank ℚ K : ℝ) * Real.log n :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hln
  have hs : Summable fun pe : (ppNorm (K := K) ⁻¹' {n}) ↦ ‖ppCoeff w.1 pe.1‖ :=
    summable_of_sum_le (fun _ ↦ norm_nonneg _) hfin
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_of_sum_le hfin)

/-! ### Smoothed sum versus sharp block sum -/

theorem norm_smooth_sub_block_le (w : UnitaryIdealWeight K) {x δ : ℝ} (hx : 1 ≤ x)
    (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) :
    ‖(∑' n : ℕ, lamOf w.1 n * window (1 / 2) 1 δ (n / x)) -
        ∑ n ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊, lamOf w.1 n‖ ≤
      (Module.finrank ℚ K : ℝ) * Real.log x * (2 * δ * x + 2) := by
  classical
  have hx0 : 0 < x := by linarith
  have hab : (1 / 2 : ℝ) + 2 * δ ≤ 1 := by linarith
  have hδx0 : 0 ≤ δ * x := by positivity
  have hδx : δ * x ≤ x / 4 := by nlinarith
  have hmemI : ∀ n ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊, x / 2 < n ∧ (n : ℝ) ≤ x ∧ 0 < n := fun n hn ↦ by
    rw [Finset.mem_Ioc] at hn
    exact ⟨Nat.lt_of_floor_lt hn.1, (Nat.le_floor_iff hx0.le).1 hn.2, by omega⟩
  have hout : ∀ n ∉ Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊,
      lamOf w.1 n * window (1 / 2) 1 δ (n / x) = 0 := fun n hn ↦ by
    have h0 : window (1 / 2) 1 δ (n / x) = 0 := by
      refine window_eq_zero hδ hab fun hmem ↦ hn ?_
      rw [Finset.mem_Ioc]
      have h1 : x / 2 < n := by
        have h := hmem.1
        rw [lt_div_iff₀ hx0] at h
        linarith
      have h2 : (n : ℝ) ≤ x := by
        have h := hmem.2
        rwa [div_le_one hx0] at h
      exact ⟨(Nat.floor_lt (by positivity)).2 h1, Nat.le_floor h2⟩
    rw [h0, mul_zero]
  rw [tsum_eq_sum hout, ← Finset.sum_sub_distrib]
  have hc0 : 0 ≤ (Module.finrank ℚ K : ℝ) * Real.log x :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hx)
  have hpt : ∀ n ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊,
      ‖lamOf w.1 n * window (1 / 2) 1 δ (n / x) - lamOf w.1 n‖ ≤
        if n ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊x / 2 + δ * x⌋₊ ∪ Finset.Ioc ⌊x - δ * x⌋₊ ⌊x⌋₊
          then (Module.finrank ℚ K : ℝ) * Real.log x else 0 := fun n hn ↦ by
    obtain ⟨h1, h2, h3⟩ := hmemI n hn
    have hn1 : (0 : ℝ) < n := by exact_mod_cast h3
    have hlam : ‖lamOf w.1 n‖ ≤ (Module.finrank ℚ K : ℝ) * Real.log x :=
      (norm_lamOf_le w n).trans
        (mul_le_mul_of_nonneg_left (Real.log_le_log hn1 h2) (Nat.cast_nonneg _))
    have e : lamOf w.1 n * window (1 / 2) 1 δ (n / x) - lamOf w.1 n =
        lamOf w.1 n * (window (1 / 2) 1 δ (n / x) - 1) := by ring
    rw [e, norm_mul]
    split_ifs with hB
    · calc ‖lamOf w.1 n‖ * ‖window (1 / 2) 1 δ (n / x) - 1‖
          ≤ ((Module.finrank ℚ K : ℝ) * Real.log x) * 1 :=
            mul_le_mul hlam (norm_window_sub_one_le hδ hab _) (norm_nonneg _) hc0
        _ = (Module.finrank ℚ K : ℝ) * Real.log x := mul_one _
    · rw [Finset.mem_union, not_or] at hB
      have g1 : x / 2 + δ * x < n := by
        by_contra hcon
        exact hB.1 (Finset.mem_Ioc.2 ⟨(Finset.mem_Ioc.1 hn).1, Nat.le_floor (not_lt.1 hcon)⟩)
      have g2 : (n : ℝ) ≤ x - δ * x := by
        by_contra hcon
        refine hB.2 (Finset.mem_Ioc.2 ⟨?_, (Finset.mem_Ioc.1 hn).2⟩)
        exact (Nat.floor_lt (by linarith)).2 (not_le.1 hcon)
      have hone : window (1 / 2) 1 δ (n / x) = 1 := by
        rw [window_apply, winD_zero_eq_one hδ (by rw [le_div_iff₀ hx0]; linarith)
          (by rw [div_le_iff₀ hx0]; linarith), Complex.ofReal_one]
      rw [hone, sub_self, norm_zero, mul_zero]
  have hB1 : ((Finset.Ioc ⌊x / 2⌋₊ ⌊x / 2 + δ * x⌋₊).card : ℝ) ≤ δ * x + 1 := by
    rw [Nat.card_Ioc, Nat.cast_sub (Nat.floor_mono (by linarith))]
    have h1 := Nat.floor_le (show 0 ≤ x / 2 + δ * x by positivity)
    have h2 := Nat.lt_floor_add_one (x / 2)
    linarith
  have hB2 : ((Finset.Ioc ⌊x - δ * x⌋₊ ⌊x⌋₊).card : ℝ) ≤ δ * x + 1 := by
    rw [Nat.card_Ioc, Nat.cast_sub (Nat.floor_mono (by linarith))]
    have h1 := Nat.floor_le hx0.le
    have h2 := Nat.lt_floor_add_one (x - δ * x)
    linarith
  have hcard : (((Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊) ∩
      (Finset.Ioc ⌊x / 2⌋₊ ⌊x / 2 + δ * x⌋₊ ∪ Finset.Ioc ⌊x - δ * x⌋₊ ⌊x⌋₊)).card : ℝ) ≤
      2 * δ * x + 2 := by
    have h1 : ((Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊) ∩
        (Finset.Ioc ⌊x / 2⌋₊ ⌊x / 2 + δ * x⌋₊ ∪ Finset.Ioc ⌊x - δ * x⌋₊ ⌊x⌋₊)).card ≤
        (Finset.Ioc ⌊x / 2⌋₊ ⌊x / 2 + δ * x⌋₊).card + (Finset.Ioc ⌊x - δ * x⌋₊ ⌊x⌋₊).card :=
      (Finset.card_le_card Finset.inter_subset_right).trans (Finset.card_union_le _ _)
    have h2 : (((Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊) ∩
        (Finset.Ioc ⌊x / 2⌋₊ ⌊x / 2 + δ * x⌋₊ ∪ Finset.Ioc ⌊x - δ * x⌋₊ ⌊x⌋₊)).card : ℝ) ≤
        ((Finset.Ioc ⌊x / 2⌋₊ ⌊x / 2 + δ * x⌋₊).card : ℝ) +
          ((Finset.Ioc ⌊x - δ * x⌋₊ ⌊x⌋₊).card : ℝ) := by exact_mod_cast h1
    linarith
  calc ‖∑ n ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊,
        (lamOf w.1 n * window (1 / 2) 1 δ (n / x) - lamOf w.1 n)‖
      ≤ ∑ n ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊,
          ‖lamOf w.1 n * window (1 / 2) 1 δ (n / x) - lamOf w.1 n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊,
          (if n ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊x / 2 + δ * x⌋₊ ∪ Finset.Ioc ⌊x - δ * x⌋₊ ⌊x⌋₊
            then (Module.finrank ℚ K : ℝ) * Real.log x else 0) := Finset.sum_le_sum hpt
    _ = ∑ n ∈ (Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊) ∩
          (Finset.Ioc ⌊x / 2⌋₊ ⌊x / 2 + δ * x⌋₊ ∪ Finset.Ioc ⌊x - δ * x⌋₊ ⌊x⌋₊),
          (Module.finrank ℚ K : ℝ) * Real.log x := Finset.sum_ite_mem _ _ _
    _ = (((Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊) ∩
          (Finset.Ioc ⌊x / 2⌋₊ ⌊x / 2 + δ * x⌋₊ ∪ Finset.Ioc ⌊x - δ * x⌋₊ ⌊x⌋₊)).card : ℝ) *
          ((Module.finrank ℚ K : ℝ) * Real.log x) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * δ * x + 2) * ((Module.finrank ℚ K : ℝ) * Real.log x) :=
        mul_le_mul_of_nonneg_right hcard hc0
    _ = (Module.finrank ℚ K : ℝ) * Real.log x * (2 * δ * x + 2) := by ring

/-! ### The block theorem -/

/-- The absolute constant of `smoothWeight_window`. -/
noncomputable def winConst : ℝ := Classical.choose smoothWeight_window

theorem winConst_pos : 0 < winConst := (Classical.choose_spec smoothWeight_window).1

theorem smoothWeight_window' {a b δ : ℝ} (ha : 1 / 2 ≤ a) (hδ : 0 < δ) (hab : a + 2 * δ ≤ b) :
    SmoothWeight (window a b δ) b (64 * (b + 1) ^ 2 + winConst * (b + 1) ^ 6 * (δ⁻¹) ^ 4) :=
  (Classical.choose_spec smoothWeight_window).2 a b δ ha hδ hab

/-- Total multiplicity of the exceptional set. -/
noncomputable def excCount (d : AnalyticLFunctionData) (E : Finset ℂ) : ℝ :=
  ∑ ρ ∈ E, (zmult d ρ : ℝ)

theorem excCount_nonneg (d : AnalyticLFunctionData) (E : Finset ℂ) : 0 ≤ excCount d E :=
  Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

/-- The absolute constant of the block theorem. -/
noncomputable def blockConst : ℝ := efConst * (256 + 16384 * winConst) + 3

theorem blockConst_pos : 0 < blockConst := by
  have h1 := efConst_pos
  have h2 := winConst_pos
  unfold blockConst
  positivity

/-- **Sharp explicit formula on a dyadic block** (poles at `0` and `1` allowed; F19: the pole at
`0` contributes `ord₀ · mellin w 0 = O(ord₀)`, absorbed in `lcond`).  With `κ = min (1/2) (c₀/(1+2D))`:
`∑_{x/2 < n ≤ x} lamOf w n = ord₁ · x/2 - ∑_{ρ ∈ E} m_ρ (x^ρ - (x/2)^ρ)/ρ + O(x log x e^{-(κ/5)√log x})`,
uniformly in `w`, `H`, and the zero-free data. -/
theorem lamOf_block_sqrtLog01 (w : UnitaryIdealWeight K) (d : AnalyticLFunctionData)
    (hcoeff : d.coeff = normCoeff K w.1.toIdealArithmeticFunction) {H : ℝ}
    (hd : StandardL d) (hH : ShiftBound d H) (hH0 : 0 ≤ H)
    (hpole : ∀ p : ℂ, d.polarOrder p ≠ 0 → p = 0 ∨ p = 1)
    (E : Finset ℂ) (hE : ∀ ρ ∈ E, 0 < ρ.re ∧ ρ.re ≤ 1)
    {c₀ Q D : ℝ} (hc₀ : 0 < c₀) (hQ : 0 ≤ Q) (hD : 0 < D)
    (hzf : ∀ ρ : ℂ, d.entireCompletion ρ = 0 → ρ ∉ E →
      c₀ / (Q + D * Real.log (2 * |ρ.im| + H + 5)) ≤ 1 - ρ.re)
    {x : ℝ} (hx : 3 ≤ x) (hcond : Q + D * Real.log (H + 5) ≤ Real.sqrt (Real.log x)) :
    ‖(∑ n ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊, lamOf w.1 n) - (d.polarOrder 1 : ℂ) * ((x : ℂ) / 2) +
        ∑ ρ ∈ E, (zmult d ρ : ℂ) * (((x : ℂ) ^ ρ - ((x / 2 : ℝ) : ℂ) ^ ρ) / ρ)‖ ≤
      blockConst * (lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) + (Module.finrank ℚ K : ℝ) +
          (d.polarOrder 1 : ℝ) + excCount d E) * x * Real.log x *
        Real.exp (-(min (1 / 2) (c₀ / (1 + 2 * D)) / 5) * Real.sqrt (Real.log x)) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  -- abbreviations
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = min (1 / 2) (c₀ / (1 + 2 * D)) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = Real.sqrt (Real.log x) := ⟨_, rfl⟩
  rw [← hκ, ← ht]
  have hκ0 : 0 < κ := by
    rw [hκ]; exact lt_min (by norm_num) (div_pos hc₀ (by linarith))
  have hκ2 : κ ≤ 1 / 2 := by rw [hκ]; exact min_le_left _ _
  have hlogx : 1 ≤ Real.log x := by
    have h3 : Real.exp 1 ≤ x := by
      have := Real.exp_one_lt_d9
      linarith
    exact (Real.le_log_iff_exp_le hx0).2 h3
  have ht1 : 1 ≤ t := by
    rw [ht]
    have h := Real.sqrt_le_sqrt hlogx
    rwa [Real.sqrt_one] at h
  have hL : t ^ 2 = Real.log x := by rw [ht]; exact Real.sq_sqrt (by linarith)
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = Real.exp (-(κ / 5) * t) := ⟨_, rfl⟩
  rw [← hη]
  have hη0 : 0 < η := by rw [hη]; exact Real.exp_pos _
  have hη1 : η ≤ 1 := by
    rw [hη]; exact Real.exp_le_one_iff.2 (by nlinarith)
  have hη5 : Real.exp (-κ * t) = η ^ 5 := by
    rw [hη, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hxη : 1 ≤ x * η := by
    have h1 : κ / 5 * t ≤ t := by nlinarith
    have h2 : t ≤ t ^ 2 := by nlinarith
    calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
      _ ≤ Real.exp (Real.log x + -(κ / 5) * t) := Real.exp_le_exp.2 (by linarith)
      _ = x * η := by rw [Real.exp_add, Real.exp_log hx0, hη]
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = η / 4 := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδdef]; positivity
  have hδ4 : δ ≤ 1 / 4 := by rw [hδdef]; linarith
  have hab : (1 / 2 : ℝ) + 2 * δ ≤ 1 := by linarith
  have hW := smoothWeight_window' (a := 1 / 2) (b := 1) (δ := δ) le_rfl hδ hab
  -- the four inputs
  have hA1 := norm_smooth_sub_block_le w (x := x) (δ := δ) hx1 hδ hδ4
  have hR := explicit_formula_sqrtLog_weight w d hcoeff hd hH hH0 hW E hc₀ hQ hD hzf hx hcond
  rw [← hκ, ← ht, poleTerm_eq_of_pole_zero_one hpole, hη5] at hR
  have hM1 := norm_mellin_window_one_sub_le (a := 1 / 2) (b := 1) (δ := δ) (by norm_num) hδ hab
  have hc1 : (((1 : ℝ) - 1 / 2 : ℝ) : ℂ) = 1 / 2 := by push_cast; ring
  rw [hc1] at hM1
  -- the constant `B`
  have hBη : (64 * ((1 : ℝ) + 1) ^ 2 + winConst * ((1 : ℝ) + 1) ^ 6 * (δ⁻¹) ^ 4) * η ^ 5 ≤
      (256 + 16384 * winConst) * η := by
    have hinv : δ⁻¹ = 4 * η⁻¹ := by rw [hδdef, inv_div, div_eq_mul_inv]
    have h1 : η⁻¹ * η = 1 := inv_mul_cancel₀ hη0.ne'
    have h5 : η ^ 5 ≤ η := by
      calc η ^ 5 = η * η ^ 4 := by ring
        _ ≤ η * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hη0.le hη1) hη0.le
        _ = η := mul_one η
    have hw := winConst_pos
    calc (64 * ((1 : ℝ) + 1) ^ 2 + winConst * ((1 : ℝ) + 1) ^ 6 * (δ⁻¹) ^ 4) * η ^ 5
        = 256 * η ^ 5 + 16384 * winConst * (η⁻¹ * η) ^ 4 * η := by rw [hinv]; ring
      _ = 256 * η ^ 5 + 16384 * winConst * η := by rw [h1]; ring
      _ ≤ 256 * η + 16384 * winConst * η := by linarith
      _ = (256 + 16384 * winConst) * η := by ring
  -- the exceptional sum
  have hρ0 : ∀ ρ ∈ E, ρ ≠ 0 := fun ρ hρ h0 ↦ by
    have h := (hE ρ hρ).1
    rw [h0, Complex.zero_re] at h
    exact lt_irrefl _ h
  have hxI : ∀ ρ ∈ E, (x : ℂ) ^ ρ * (∫ y in (1 / 2 : ℝ)..1, (y : ℂ) ^ (ρ - 1)) =
      ((x : ℂ) ^ ρ - ((x / 2 : ℝ) : ℂ) ^ ρ) / ρ := fun ρ hρ ↦ by
    rw [integral_cpow_sub_one (by norm_num) (by norm_num) (hρ0 ρ hρ)]
    have e2 : x / 2 = x * (1 / 2) := by ring
    have h2 : ((x / 2 : ℝ) : ℂ) ^ ρ = (x : ℂ) ^ ρ * (((1 / 2 : ℝ)) : ℂ) ^ ρ := by
      rw [e2, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hx0.le (by norm_num)]
    rw [h2, Complex.ofReal_one, Complex.one_cpow]
    ring
  have hxρ : ∀ ρ ∈ E, ‖(x : ℂ) ^ ρ‖ ≤ x := fun ρ hρ ↦ by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    calc x ^ ρ.re ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (hE ρ hρ).2
      _ = x := Real.rpow_one x
  have hA3 : ‖∑ ρ ∈ E, (zmult d ρ : ℂ) * (x : ℂ) ^ ρ *
      (mellin (window (1 / 2) 1 δ) ρ - ∫ y in (1 / 2 : ℝ)..1, (y : ℂ) ^ (ρ - 1))‖ ≤
      excCount d E * (x * (4 * δ)) := by
    unfold excCount
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ hρ ↦ ?_)
    rw [norm_mul, norm_mul, Complex.norm_natCast, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hxρ ρ hρ)
        (norm_mellin_window_sub_le le_rfl hδ hab (hE ρ hρ).1.le (hE ρ hρ).2)
        (norm_nonneg _) hx0.le) (Nat.cast_nonneg _)
  have hsum : (∑ ρ ∈ E, (zmult d ρ : ℂ) * (x : ℂ) ^ ρ * mellin (window (1 / 2) 1 δ) ρ) -
      ∑ ρ ∈ E, (zmult d ρ : ℂ) * (x : ℂ) ^ ρ *
        (mellin (window (1 / 2) 1 δ) ρ - ∫ y in (1 / 2 : ℝ)..1, (y : ℂ) ^ (ρ - 1)) =
      ∑ ρ ∈ E, (zmult d ρ : ℂ) * (((x : ℂ) ^ ρ - ((x / 2 : ℝ) : ℂ) ^ ρ) / ρ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
    rw [← hxI ρ hρ]
    ring
  -- abstract the complex quantities
  obtain ⟨S, hS⟩ : ∃ S : ℂ, S = ∑' n : ℕ, lamOf w.1 n * window (1 / 2) 1 δ (n / x) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℂ, T = ∑ n ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊, lamOf w.1 n := ⟨_, rfl⟩
  obtain ⟨M1, hMdef⟩ : ∃ M1 : ℂ, M1 = mellin (window (1 / 2) 1 δ) 1 := ⟨_, rfl⟩
  obtain ⟨SM, hSM⟩ : ∃ SM : ℂ, SM =
      ∑ ρ ∈ E, (zmult d ρ : ℂ) * (x : ℂ) ^ ρ * mellin (window (1 / 2) 1 δ) ρ := ⟨_, rfl⟩
  obtain ⟨A3, hA3def⟩ : ∃ A3 : ℂ, A3 = ∑ ρ ∈ E, (zmult d ρ : ℂ) * (x : ℂ) ^ ρ *
      (mellin (window (1 / 2) 1 δ) ρ - ∫ y in (1 / 2 : ℝ)..1, (y : ℂ) ^ (ρ - 1)) := ⟨_, rfl⟩
  obtain ⟨SI, hSI⟩ : ∃ SI : ℂ, SI =
      ∑ ρ ∈ E, (zmult d ρ : ℂ) * (((x : ℂ) ^ ρ - ((x / 2 : ℝ) : ℂ) ^ ρ) / ρ) := ⟨_, rfl⟩
  rw [← hS, ← hT] at hA1
  obtain ⟨M0, hM0def⟩ : ∃ M0 : ℂ, M0 = mellin (window (1 / 2) 1 δ) 0 := ⟨_, rfl⟩
  have hM0 : ‖M0‖ ≤ 2 := by rw [hM0def]; exact norm_mellin_window_zero_le hδ hδ4
  rw [← hS, ← hMdef, ← hSM, ← hM0def] at hR
  rw [← hMdef] at hM1
  rw [← hA3def] at hA3
  rw [← hSM, ← hA3def, ← hSI] at hsum
  rw [← hT, ← hSI]
  have key : T - (d.polarOrder 1 : ℂ) * ((x : ℂ) / 2) + SI =
      -(S - T) + (S - ((d.polarOrder 1 : ℂ) * x * M1 + (d.polarOrder 0 : ℂ) * M0) + SM) +
        (d.polarOrder 1 : ℂ) * x * (M1 - 1 / 2) - A3 + (d.polarOrder 0 : ℂ) * M0 := by
    linear_combination (-1 : ℂ) * hsum
  have hA0 : ‖(d.polarOrder 0 : ℂ) * M0‖ ≤ (d.polarOrder 0 : ℝ) * 2 := by
    rw [norm_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left hM0 (Nat.cast_nonneg _)
  have hA2 : ‖(d.polarOrder 1 : ℂ) * x * (M1 - 1 / 2)‖ ≤ (d.polarOrder 1 : ℝ) * x * (2 * δ) := by
    rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg hx0.le]
    exact mul_le_mul_of_nonneg_left hM1 (mul_nonneg (Nat.cast_nonneg _) hx0.le)
  have hnorm : ‖T - (d.polarOrder 1 : ℂ) * ((x : ℂ) / 2) + SI‖ ≤
      (Module.finrank ℚ K : ℝ) * Real.log x * (2 * δ * x + 2) +
        efConst * (64 * ((1 : ℝ) + 1) ^ 2 + winConst * ((1 : ℝ) + 1) ^ 6 * (δ⁻¹) ^ 4) *
          lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) * x * η ^ 5 +
        (d.polarOrder 1 : ℝ) * x * (2 * δ) + excCount d E * (x * (4 * δ)) +
        (d.polarOrder 0 : ℝ) * 2 := by
    rw [key]
    refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add ?_ hR)) hA2)) hA3)) hA0)
    rw [norm_neg]; exact hA1
  refine hnorm.trans ?_
  -- real arithmetic
  have hef := efConst_pos
  have hwc := winConst_pos
  have hlc : 0 ≤ lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) :=
    lcond_nonneg d hH0 (mul_nonneg (Nat.cast_nonneg _) hlConst_nonneg)
  have hexc := excCount_nonneg d E
  have hdeg : (0 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := Nat.cast_nonneg _
  have ho : (0 : ℝ) ≤ (d.polarOrder 1 : ℝ) := Nat.cast_nonneg _
  have hL0 : 0 ≤ Real.log x := by linarith
  have hU : 0 ≤ x * Real.log x * η := by positivity
  have hU1 : x * η ≤ x * Real.log x * η := by
    have : x * η * 1 ≤ x * η * Real.log x :=
      mul_le_mul_of_nonneg_left hlogx (by positivity)
    linarith
  have t1 : (Module.finrank ℚ K : ℝ) * Real.log x * (2 * δ * x + 2) ≤
      3 * (Module.finrank ℚ K : ℝ) * (x * Real.log x * η) := by
    have h2 : 2 * δ * x + 2 ≤ 3 * (x * η) := by rw [hδdef]; linarith
    calc (Module.finrank ℚ K : ℝ) * Real.log x * (2 * δ * x + 2)
        ≤ (Module.finrank ℚ K : ℝ) * Real.log x * (3 * (x * η)) :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg hdeg hL0)
      _ = 3 * (Module.finrank ℚ K : ℝ) * (x * Real.log x * η) := by ring
  have t2 : efConst * (64 * ((1 : ℝ) + 1) ^ 2 + winConst * ((1 : ℝ) + 1) ^ 6 * (δ⁻¹) ^ 4) *
        lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) * x * η ^ 5 ≤
      efConst * (256 + 16384 * winConst) * lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) *
        (x * Real.log x * η) := by
    have hk : 0 ≤ efConst * lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) * x := by positivity
    have hk2 : 0 ≤ efConst * (256 + 16384 * winConst) *
        lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) := by positivity
    calc efConst * (64 * ((1 : ℝ) + 1) ^ 2 + winConst * ((1 : ℝ) + 1) ^ 6 * (δ⁻¹) ^ 4) *
          lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) * x * η ^ 5
        = (efConst * lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) * x) *
            ((64 * ((1 : ℝ) + 1) ^ 2 + winConst * ((1 : ℝ) + 1) ^ 6 * (δ⁻¹) ^ 4) * η ^ 5) := by
          ring
      _ ≤ (efConst * lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) * x) *
            ((256 + 16384 * winConst) * η) := mul_le_mul_of_nonneg_left hBη hk
      _ = efConst * (256 + 16384 * winConst) *
            lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) * (x * η) := by ring
      _ ≤ efConst * (256 + 16384 * winConst) *
            lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) * (x * Real.log x * η) :=
          mul_le_mul_of_nonneg_left hU1 hk2
  have t3 : (d.polarOrder 1 : ℝ) * x * (2 * δ) ≤ 3 * (d.polarOrder 1 : ℝ) * (x * Real.log x * η) := by
    have h2 : x * (2 * δ) ≤ 3 * (x * Real.log x * η) := by
      rw [hδdef]
      have : 0 ≤ x * η := by positivity
      linarith
    calc (d.polarOrder 1 : ℝ) * x * (2 * δ) = (d.polarOrder 1 : ℝ) * (x * (2 * δ)) := by ring
      _ ≤ (d.polarOrder 1 : ℝ) * (3 * (x * Real.log x * η)) := mul_le_mul_of_nonneg_left h2 ho
      _ = 3 * (d.polarOrder 1 : ℝ) * (x * Real.log x * η) := by ring
  have t4 : excCount d E * (x * (4 * δ)) ≤ 3 * excCount d E * (x * Real.log x * η) := by
    have h2 : x * (4 * δ) ≤ 3 * (x * Real.log x * η) := by
      rw [hδdef]
      have : 0 ≤ x * η := by positivity
      linarith
    calc excCount d E * (x * (4 * δ)) ≤ excCount d E * (3 * (x * Real.log x * η)) :=
          mul_le_mul_of_nonneg_left h2 hexc
      _ = 3 * excCount d E * (x * Real.log x * η) := by ring
  have hp0 : (d.polarOrder 0 : ℝ) ≤ lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) := by
    have h1 := polarOrder_le_polarDeg d 0
    have h2 := log_conductor_nonneg d
    have h3 : 0 ≤ (d.degree : ℝ) * Real.log (H + 5) :=
      mul_nonneg (Nat.cast_nonneg _) (by have := one_le_log_add_five hH0; linarith)
    have h4 : 0 ≤ (Module.finrank ℚ K : ℝ) * hlConst :=
      mul_nonneg (Nat.cast_nonneg _) hlConst_nonneg
    unfold lcond
    linarith
  have hone : 1 ≤ x * Real.log x * η := hxη.trans hU1
  have t5 : (d.polarOrder 0 : ℝ) * 2 ≤
      2 * lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) * (x * Real.log x * η) := by
    calc (d.polarOrder 0 : ℝ) * 2 ≤ lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) * 2 :=
          mul_le_mul_of_nonneg_right hp0 (by norm_num)
      _ = 2 * lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) * 1 := by ring
      _ ≤ 2 * lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) * (x * Real.log x * η) :=
          mul_le_mul_of_nonneg_left hone (by linarith)
  have hcoef : (efConst * (256 + 16384 * winConst) + 2) *
        lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) + 3 * (Module.finrank ℚ K : ℝ) +
        3 * (d.polarOrder 1 : ℝ) + 3 * excCount d E ≤
      blockConst * (lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) + (Module.finrank ℚ K : ℝ) +
          (d.polarOrder 1 : ℝ) + excCount d E) := by
    unfold blockConst
    have h1 : 0 ≤ efConst * (256 + 16384 * winConst) *
        ((Module.finrank ℚ K : ℝ) + (d.polarOrder 1 : ℝ) + excCount d E) := by positivity
    have e : (efConst * (256 + 16384 * winConst) + 3) *
        (lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) + (Module.finrank ℚ K : ℝ) +
          (d.polarOrder 1 : ℝ) + excCount d E) =
        ((efConst * (256 + 16384 * winConst) + 2) *
          lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) + 3 * (Module.finrank ℚ K : ℝ) +
          3 * (d.polarOrder 1 : ℝ) + 3 * excCount d E) +
        (efConst * (256 + 16384 * winConst) *
          ((Module.finrank ℚ K : ℝ) + (d.polarOrder 1 : ℝ) + excCount d E) +
          lcond d H ((Module.finrank ℚ K : ℝ) * hlConst)) := by ring
    rw [e]
    linarith only [h1, hlc]
  calc (Module.finrank ℚ K : ℝ) * Real.log x * (2 * δ * x + 2) +
        efConst * (64 * ((1 : ℝ) + 1) ^ 2 + winConst * ((1 : ℝ) + 1) ^ 6 * (δ⁻¹) ^ 4) *
          lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) * x * η ^ 5 +
        (d.polarOrder 1 : ℝ) * x * (2 * δ) + excCount d E * (x * (4 * δ)) +
        (d.polarOrder 0 : ℝ) * 2
      ≤ ((efConst * (256 + 16384 * winConst) + 2) *
          lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) + 3 * (Module.finrank ℚ K : ℝ) +
          3 * (d.polarOrder 1 : ℝ) + 3 * excCount d E) * (x * Real.log x * η) := by linarith
    _ ≤ (blockConst * (lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) +
          (Module.finrank ℚ K : ℝ) + (d.polarOrder 1 : ℝ) + excCount d E)) *
          (x * Real.log x * η) := mul_le_mul_of_nonneg_right hcoef hU
    _ = blockConst * (lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) +
          (Module.finrank ℚ K : ℝ) + (d.polarOrder 1 : ℝ) + excCount d E) * x * Real.log x * η := by
        ring

/-- **Sharp explicit formula on a dyadic block**, poles only at `s = 1` (the original F1
statement; a special case of `lamOf_block_sqrtLog01`). -/
theorem lamOf_block_sqrtLog (w : UnitaryIdealWeight K) (d : AnalyticLFunctionData)
    (hcoeff : d.coeff = normCoeff K w.1.toIdealArithmeticFunction) {H : ℝ}
    (hd : StandardL d) (hH : ShiftBound d H) (hH0 : 0 ≤ H)
    (hpole : ∀ p : ℂ, d.polarOrder p ≠ 0 → p = 1)
    (E : Finset ℂ) (hE : ∀ ρ ∈ E, 0 < ρ.re ∧ ρ.re ≤ 1)
    {c₀ Q D : ℝ} (hc₀ : 0 < c₀) (hQ : 0 ≤ Q) (hD : 0 < D)
    (hzf : ∀ ρ : ℂ, d.entireCompletion ρ = 0 → ρ ∉ E →
      c₀ / (Q + D * Real.log (2 * |ρ.im| + H + 5)) ≤ 1 - ρ.re)
    {x : ℝ} (hx : 3 ≤ x) (hcond : Q + D * Real.log (H + 5) ≤ Real.sqrt (Real.log x)) :
    ‖(∑ n ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊, lamOf w.1 n) - (d.polarOrder 1 : ℂ) * ((x : ℂ) / 2) +
        ∑ ρ ∈ E, (zmult d ρ : ℂ) * (((x : ℂ) ^ ρ - ((x / 2 : ℝ) : ℂ) ^ ρ) / ρ)‖ ≤
      blockConst * (lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) + (Module.finrank ℚ K : ℝ) +
          (d.polarOrder 1 : ℝ) + excCount d E) * x * Real.log x *
        Real.exp (-(min (1 / 2) (c₀ / (1 + 2 * D)) / 5) * Real.sqrt (Real.log x)) :=
  lamOf_block_sqrtLog01 w d hcoeff hd hH hH0 (fun p hp ↦ Or.inr (hpole p hp)) E hE hc₀ hQ hD hzf
    hx hcond

end ManinKP.Kai

end

section

/-!
# The sharp-cutoff explicit formula for `lamOf w` (dyadic summation)

`lamOf_sharp_sqrtLog` :
`∑_{n ≤ x} lamOf w n = ord₁ · x - ∑_{ρ ∈ E} m_ρ x^ρ/ρ + O(W · x · log x · exp(-(κ/10) √log x))`,
`κ = min (1/2) (c₀/(1+2D))`, uniformly in the unitary weight `w`, the shift height `H` and the
zero-free data, conditional only on `StandardL d`, `ShiftBound d H`, the zero-free region off `E`,
poles only at `1`, and `E ⊆ {0 < Re ≤ 1}`.
-/

open Complex MeasureTheory Set Filter Topology
open TauCeti TauCeti.LFunctions PaperLib.LSeries
open IsDedekindDomain
open scoped Real NumberField

namespace ManinKP.Kai

variable {K : Type*} [Field K] [NumberField K]

/-- `ψ_w(u) = ∑_{n ≤ u} lamOf w n`. -/
noncomputable def psiLam (w : MultiplicativeIdealWeight K) (u : ℝ) : ℂ :=
  ∑ n ∈ Finset.Ioc 0 ⌊u⌋₊, lamOf w n

/-- The main term `ord₁ · u - ∑_{ρ ∈ E} m_ρ u^ρ / ρ`. -/
noncomputable def mainP (d : AnalyticLFunctionData) (E : Finset ℂ) (u : ℝ) : ℂ :=
  (d.polarOrder 1 : ℂ) * u - ∑ ρ ∈ E, (zmult d ρ : ℂ) * ((u : ℂ) ^ ρ / ρ)

/-- `∑_{ρ ∈ E} m_ρ / |ρ|`. -/
noncomputable def excInv (d : AnalyticLFunctionData) (E : Finset ℂ) : ℝ :=
  ∑ ρ ∈ E, (zmult d ρ : ℝ) * ‖ρ‖⁻¹

/-- The weight of the exceptional set: `∑_{ρ ∈ E} m_ρ (1 + 1/|ρ|)`. -/
noncomputable def excW (d : AnalyticLFunctionData) (E : Finset ℂ) : ℝ :=
  ∑ ρ ∈ E, (zmult d ρ : ℝ) * (1 + ‖ρ‖⁻¹)

theorem excW_eq (d : AnalyticLFunctionData) (E : Finset ℂ) :
    excW d E = excCount d E + excInv d E := by
  unfold excW excCount excInv
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ρ _ ↦ by ring

theorem excInv_nonneg (d : AnalyticLFunctionData) (E : Finset ℂ) : 0 ≤ excInv d E :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.2 (norm_nonneg _))

theorem telescope_norm (g : ℕ → ℂ) (e : ℕ → ℝ) (J : ℕ)
    (h : ∀ j < J, ‖g j - g (j + 1)‖ ≤ e j) :
    ‖g 0 - g J‖ ≤ ∑ j ∈ Finset.range J, e j := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ]
    have h1 := ih fun j hj ↦ h j (Nat.lt_succ_of_lt hj)
    have h2 := h J (Nat.lt_succ_self J)
    calc ‖g 0 - g (J + 1)‖ = ‖(g 0 - g J) + (g J - g (J + 1))‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖g 0 - g J‖ + ‖g J - g (J + 1)‖ := norm_add_le _ _
      _ ≤ ∑ j ∈ Finset.range J, e j + e J := add_le_add h1 h2

theorem exists_dyadic {y : ℝ} (hy : 1 ≤ y) :
    ∃ J : ℕ, (2 : ℝ) ^ J ≤ y ∧ y < (2 : ℝ) ^ (J + 1) := by
  have hf : ⌊y⌋₊ ≠ 0 := (Nat.floor_pos.2 hy).ne'
  refine ⟨Nat.log 2 ⌊y⌋₊, ?_, ?_⟩
  · have h := Nat.pow_log_le_self 2 hf
    have h' : ((2 ^ Nat.log 2 ⌊y⌋₊ : ℕ) : ℝ) ≤ (⌊y⌋₊ : ℝ) := by exact_mod_cast h
    have h2 := Nat.floor_le (by linarith : 0 ≤ y)
    push_cast at h'
    linarith
  · have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ⌊y⌋₊
    have h' : ((⌊y⌋₊ + 1 : ℕ) : ℝ) ≤ ((2 ^ (Nat.log 2 ⌊y⌋₊ + 1) : ℕ) : ℝ) := by
      exact_mod_cast h
    have h2 := Nat.lt_floor_add_one y
    push_cast at h'
    linarith

theorem norm_psiLam_le (w : UnitaryIdealWeight K) {u : ℝ} (hu : 1 ≤ u) :
    ‖psiLam w.1 u‖ ≤ (Module.finrank ℚ K : ℝ) * u * Real.log u := by
  unfold psiLam
  have hu0 : 0 ≤ u := by linarith
  have hpt : ∀ n ∈ Finset.Ioc 0 ⌊u⌋₊,
      ‖lamOf w.1 n‖ ≤ (Module.finrank ℚ K : ℝ) * Real.log u := fun n hn ↦ by
    rw [Finset.mem_Ioc] at hn
    have h2 : (n : ℝ) ≤ u := (Nat.le_floor_iff hu0).1 hn.2
    have hn1 : (0 : ℝ) < n := by exact_mod_cast hn.1
    exact (norm_lamOf_le w n).trans
      (mul_le_mul_of_nonneg_left (Real.log_le_log hn1 h2) (Nat.cast_nonneg _))
  calc ‖∑ n ∈ Finset.Ioc 0 ⌊u⌋₊, lamOf w.1 n‖
      ≤ ∑ n ∈ Finset.Ioc 0 ⌊u⌋₊, ‖lamOf w.1 n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Ioc 0 ⌊u⌋₊, (Module.finrank ℚ K : ℝ) * Real.log u :=
        Finset.sum_le_sum hpt
    _ = (⌊u⌋₊ : ℝ) * ((Module.finrank ℚ K : ℝ) * Real.log u) := by
        rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, Nat.sub_zero]
    _ ≤ u * ((Module.finrank ℚ K : ℝ) * Real.log u) :=
        mul_le_mul_of_nonneg_right (Nat.floor_le hu0)
          (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hu))
    _ = (Module.finrank ℚ K : ℝ) * u * Real.log u := by ring

theorem norm_mainP_le (d : AnalyticLFunctionData) (E : Finset ℂ)
    (hE : ∀ ρ ∈ E, 0 < ρ.re ∧ ρ.re ≤ 1) {u : ℝ} (hu : 1 ≤ u) :
    ‖mainP d E u‖ ≤ u * ((d.polarOrder 1 : ℝ) + excInv d E) := by
  have hu0 : 0 < u := by linarith
  unfold mainP
  have h1 : ‖(d.polarOrder 1 : ℂ) * (u : ℂ)‖ = (d.polarOrder 1 : ℝ) * u := by
    rw [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg hu0.le]
  have h2 : ‖∑ ρ ∈ E, (zmult d ρ : ℂ) * ((u : ℂ) ^ ρ / ρ)‖ ≤ u * excInv d E := by
    unfold excInv
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ hρ ↦ ?_)
    rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hu0,
      div_eq_mul_inv]
    have h3 : u ^ ρ.re ≤ u :=
      (Real.rpow_le_rpow_of_exponent_le hu (hE ρ hρ).2).trans_eq (Real.rpow_one u)
    calc (zmult d ρ : ℝ) * (u ^ ρ.re * ‖ρ‖⁻¹) ≤ (zmult d ρ : ℝ) * (u * ‖ρ‖⁻¹) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h3 (inv_nonneg.2 (norm_nonneg _))) (Nat.cast_nonneg _)
      _ = u * ((zmult d ρ : ℝ) * ‖ρ‖⁻¹) := by ring
  calc ‖(d.polarOrder 1 : ℂ) * (u : ℂ) - ∑ ρ ∈ E, (zmult d ρ : ℂ) * ((u : ℂ) ^ ρ / ρ)‖
      ≤ ‖(d.polarOrder 1 : ℂ) * (u : ℂ)‖ + ‖∑ ρ ∈ E, (zmult d ρ : ℂ) * ((u : ℂ) ^ ρ / ρ)‖ :=
        norm_sub_le _ _
    _ ≤ (d.polarOrder 1 : ℝ) * u + u * excInv d E := by rw [h1]; linarith
    _ = u * ((d.polarOrder 1 : ℝ) + excInv d E) := by ring

/-- The block theorem in telescoping form. -/
theorem block_step01 (w : UnitaryIdealWeight K) (d : AnalyticLFunctionData)
    (hcoeff : d.coeff = normCoeff K w.1.toIdealArithmeticFunction) {H : ℝ}
    (hd : StandardL d) (hH : ShiftBound d H) (hH0 : 0 ≤ H)
    (hpole : ∀ p : ℂ, d.polarOrder p ≠ 0 → p = 0 ∨ p = 1)
    (E : Finset ℂ) (hE : ∀ ρ ∈ E, 0 < ρ.re ∧ ρ.re ≤ 1)
    {c₀ Q D : ℝ} (hc₀ : 0 < c₀) (hQ : 0 ≤ Q) (hD : 0 < D)
    (hzf : ∀ ρ : ℂ, d.entireCompletion ρ = 0 → ρ ∉ E →
      c₀ / (Q + D * Real.log (2 * |ρ.im| + H + 5)) ≤ 1 - ρ.re)
    {u : ℝ} (hu : 3 ≤ u) (hcond : Q + D * Real.log (H + 5) ≤ Real.sqrt (Real.log u)) :
    ‖(psiLam w.1 u - mainP d E u) - (psiLam w.1 (u / 2) - mainP d E (u / 2))‖ ≤
      blockConst * (lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) + (Module.finrank ℚ K : ℝ) +
          (d.polarOrder 1 : ℝ) + excCount d E) * u * Real.log u *
        Real.exp (-(min (1 / 2) (c₀ / (1 + 2 * D)) / 5) * Real.sqrt (Real.log u)) := by
  have h := lamOf_block_sqrtLog01 w d hcoeff hd hH hH0 hpole E hE hc₀ hQ hD hzf hu hcond
  have hT : ∑ n ∈ Finset.Ioc ⌊u / 2⌋₊ ⌊u⌋₊, lamOf w.1 n =
      psiLam w.1 u - psiLam w.1 (u / 2) := by
    unfold psiLam
    rw [← Finset.sum_Ioc_consecutive _ (Nat.zero_le _)
      (Nat.floor_mono (by linarith : u / 2 ≤ u))]
    ring
  have e3 : ∑ ρ ∈ E, (zmult d ρ : ℂ) * (((u : ℂ) ^ ρ - ((u / 2 : ℝ) : ℂ) ^ ρ) / ρ) =
      (∑ ρ ∈ E, (zmult d ρ : ℂ) * ((u : ℂ) ^ ρ / ρ)) -
        ∑ ρ ∈ E, (zmult d ρ : ℂ) * (((u / 2 : ℝ) : ℂ) ^ ρ / ρ) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ρ _ ↦ by ring
  have hc : (u : ℂ) / 2 = ((u / 2 : ℝ) : ℂ) := by push_cast; ring
  have e : (psiLam w.1 u - mainP d E u) - (psiLam w.1 (u / 2) - mainP d E (u / 2)) =
      (∑ n ∈ Finset.Ioc ⌊u / 2⌋₊ ⌊u⌋₊, lamOf w.1 n) - (d.polarOrder 1 : ℂ) * ((u : ℂ) / 2) +
        ∑ ρ ∈ E, (zmult d ρ : ℂ) * (((u : ℂ) ^ ρ - ((u / 2 : ℝ) : ℂ) ^ ρ) / ρ) := by
    rw [hT, e3, hc]
    unfold mainP
    have hc2 : ((u / 2 : ℝ) : ℂ) = (u : ℂ) - ((u / 2 : ℝ) : ℂ) := by push_cast; ring
    linear_combination (d.polarOrder 1 : ℂ) * hc2
  rw [e]
  exact h

/-- The absolute constant of the sharp theorem. -/
noncomputable def sharpConst : ℝ := 2 * blockConst + 2

theorem sharpConst_pos : 0 < sharpConst := by
  have := blockConst_pos
  unfold sharpConst
  linarith

/-- **Sharp-cutoff explicit formula** for the von Mangoldt-weighted coefficients of a unitary
ideal weight, with the classical `√log` error (a `log x` factor is kept explicit):
`∑_{n ≤ x} lamOf w n = ord₁ · x - ∑_{ρ ∈ E} m_ρ x^ρ/ρ + O(W x log x e^{-(κ/10)√log x})`. -/
theorem lamOf_sharp_sqrtLog01 (w : UnitaryIdealWeight K) (d : AnalyticLFunctionData)
    (hcoeff : d.coeff = normCoeff K w.1.toIdealArithmeticFunction) {H : ℝ}
    (hd : StandardL d) (hH : ShiftBound d H) (hH0 : 0 ≤ H)
    (hpole : ∀ p : ℂ, d.polarOrder p ≠ 0 → p = 0 ∨ p = 1)
    (E : Finset ℂ) (hE : ∀ ρ ∈ E, 0 < ρ.re ∧ ρ.re ≤ 1)
    {c₀ Q D : ℝ} (hc₀ : 0 < c₀) (hQ : 0 ≤ Q) (hD : 0 < D)
    (hzf : ∀ ρ : ℂ, d.entireCompletion ρ = 0 → ρ ∉ E →
      c₀ / (Q + D * Real.log (2 * |ρ.im| + H + 5)) ≤ 1 - ρ.re)
    {x : ℝ} (hx : 9 ≤ x)
    (hcond : Q + D * Real.log (H + 5) ≤ Real.sqrt (Real.log x) / 2) :
    ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, lamOf w.1 n) - (d.polarOrder 1 : ℂ) * x +
        ∑ ρ ∈ E, (zmult d ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)‖ ≤
      sharpConst * (lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) + (Module.finrank ℚ K : ℝ) +
          (d.polarOrder 1 : ℝ) + excW d E) * x * Real.log x *
        Real.exp (-(min (1 / 2) (c₀ / (1 + 2 * D)) / 10) * Real.sqrt (Real.log x)) := by
  have hx0 : 0 < x := by linarith
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = min (1 / 2) (c₀ / (1 + 2 * D)) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = Real.sqrt (Real.log x) := ⟨_, rfl⟩
  rw [← hκ, ← ht]
  rw [← ht] at hcond
  have hκ0 : 0 < κ := by
    rw [hκ]; exact lt_min (by norm_num) (div_pos hc₀ (by linarith))
  have hκ2 : κ ≤ 1 / 2 := by rw [hκ]; exact min_le_left _ _
  have hlogx : 1 ≤ Real.log x := by
    have h3 : Real.exp 1 ≤ x := by
      have := Real.exp_one_lt_d9
      linarith
    exact (Real.le_log_iff_exp_le hx0).2 h3
  have ht1 : 1 ≤ t := by
    rw [ht]
    have h := Real.sqrt_le_sqrt hlogx
    rwa [Real.sqrt_one] at h
  have hL : t ^ 2 = Real.log x := by rw [ht]; exact Real.sq_sqrt (by linarith)
  have hκt : κ * t ≤ 1 / 2 * t := mul_le_mul_of_nonneg_right hκ2 (by linarith)
  have htt : t ≤ t ^ 2 := by nlinarith
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = Real.exp (-(κ / 10) * t) := ⟨_, rfl⟩
  rw [← hθ]
  have hθ0 : 0 < θ := by rw [hθ]; exact Real.exp_pos _
  -- `y = √x`
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = Real.sqrt x := ⟨_, rfl⟩
  have hyy : y * y = x := by rw [hy]; exact Real.mul_self_sqrt hx0.le
  have hy3 : 3 ≤ y := by
    rw [hy]
    have h := Real.sqrt_le_sqrt (show (3 : ℝ) ^ 2 ≤ x by norm_num; linarith)
    rwa [Real.sqrt_sq (by norm_num)] at h
  have hy0 : 0 < y := by linarith
  have hlogy : Real.log y = Real.log x / 2 := by rw [hy]; exact Real.log_sqrt hx0.le
  have hyθ : y ≤ x * θ := by
    have h1 : 1 ≤ θ * y := by
      calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
        _ ≤ Real.exp (-(κ / 10) * t + Real.log y) :=
            Real.exp_le_exp.2 (by rw [hlogy, ← hL]; linarith)
        _ = θ * y := by rw [Real.exp_add, Real.exp_log hy0, hθ]
    calc y = y * 1 := (mul_one y).symm
      _ ≤ y * (θ * y) := mul_le_mul_of_nonneg_left h1 hy0.le
      _ = x * θ := by rw [← hyy]; ring
  obtain ⟨J, hJ1, hJ2⟩ := exists_dyadic (by linarith : (1 : ℝ) ≤ y)
  have hxj : ∀ j ≤ J, y ≤ x / 2 ^ j ∧ x / 2 ^ j ≤ x := fun j hj ↦ by
    have hp : (0 : ℝ) < 2 ^ j := by positivity
    have h2 : (2 : ℝ) ^ j ≤ 2 ^ J := pow_le_pow_right₀ (by norm_num) hj
    have h1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    constructor
    · rw [le_div_iff₀ hp]
      calc y * 2 ^ j ≤ y * y := mul_le_mul_of_nonneg_left (h2.trans hJ1) hy0.le
        _ = x := hyy
    · exact div_le_self hx0.le h1
  -- weights
  obtain ⟨Wt, hWt⟩ : ∃ Wt : ℝ, Wt = lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) +
      (Module.finrank ℚ K : ℝ) + (d.polarOrder 1 : ℝ) + excCount d E := ⟨_, rfl⟩
  have hlc : 0 ≤ lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) :=
    lcond_nonneg d hH0 (mul_nonneg (Nat.cast_nonneg _) hlConst_nonneg)
  have hexc := excCount_nonneg d E
  have hinv := excInv_nonneg d E
  have hdeg : (0 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := Nat.cast_nonneg _
  have ho : (0 : ℝ) ≤ (d.polarOrder 1 : ℝ) := Nat.cast_nonneg _
  have hWt0 : (Module.finrank ℚ K : ℝ) + (d.polarOrder 1 : ℝ) ≤ Wt := by rw [hWt]; linarith
  have hWtn : 0 ≤ Wt := by linarith
  have hbc := blockConst_pos
  have hL0 : 0 ≤ Real.log x := by linarith
  -- the telescoping steps
  have hstep : ∀ j < J,
      ‖(psiLam w.1 (x / 2 ^ j) - mainP d E (x / 2 ^ j)) -
          (psiLam w.1 (x / 2 ^ (j + 1)) - mainP d E (x / 2 ^ (j + 1)))‖ ≤
        blockConst * Wt * (x * (1 / 2) ^ j) * Real.log x * θ := fun j hj ↦ by
    obtain ⟨h1, h2⟩ := hxj j hj.le
    have hu3 : 3 ≤ x / 2 ^ j := hy3.trans h1
    have hu0 : 0 < x / 2 ^ j := by linarith
    have hlog1 : Real.log x / 2 ≤ Real.log (x / 2 ^ j) := by
      rw [← hlogy]; exact Real.log_le_log hy0 h1
    have hlog2 : Real.log (x / 2 ^ j) ≤ Real.log x := Real.log_le_log hu0 h2
    have hsq : t / 2 ≤ Real.sqrt (Real.log (x / 2 ^ j)) := by
      have e4 : (t / 2) ^ 2 = Real.log x / 4 := by rw [← hL]; ring
      have h := Real.sqrt_le_sqrt (show (t / 2) ^ 2 ≤ Real.log (x / 2 ^ j) by linarith)
      rwa [Real.sqrt_sq (by linarith)] at h
    have hb := block_step01 w d hcoeff hd hH hH0 hpole E hE hc₀ hQ hD hzf hu3 (hcond.trans hsq)
    rw [← hκ, ← hWt] at hb
    have e2 : x / 2 ^ j / 2 = x / 2 ^ (j + 1) := by rw [pow_succ, div_div]
    rw [e2] at hb
    refine hb.trans ?_
    have hexp : Real.exp (-(κ / 5) * Real.sqrt (Real.log (x / 2 ^ j))) ≤ θ := by
      rw [hθ]
      have h5 := mul_le_mul_of_nonneg_left hsq (by linarith : 0 ≤ κ / 5)
      exact Real.exp_le_exp.2 (by linarith)
    have eu : x / 2 ^ j = x * (1 / 2) ^ j := by rw [one_div, inv_pow, div_eq_mul_inv]
    rw [eu] at hlog2 hexp hu0 ⊢
    have hk : 0 ≤ blockConst * Wt * (x * (1 / 2) ^ j) := by positivity
    exact mul_le_mul (mul_le_mul_of_nonneg_left hlog2 hk) hexp (Real.exp_pos _).le
      (mul_nonneg hk hL0)
  have htel := telescope_norm (fun j ↦ psiLam w.1 (x / 2 ^ j) - mainP d E (x / 2 ^ j))
    (fun j ↦ blockConst * Wt * (x * (1 / 2) ^ j) * Real.log x * θ) J hstep
  beta_reduce at htel
  have hgeo : ∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ j ≤ 2 :=
    sum_le_hasSum _ (fun _ _ ↦ by positivity) hasSum_geometric_two
  have hsumE : ∑ j ∈ Finset.range J, blockConst * Wt * (x * (1 / 2) ^ j) * Real.log x * θ ≤
      2 * blockConst * Wt * x * Real.log x * θ := by
    have e : ∀ j : ℕ, blockConst * Wt * (x * (1 / 2 : ℝ) ^ j) * Real.log x * θ =
        (blockConst * Wt * x * Real.log x * θ) * (1 / 2 : ℝ) ^ j := fun j ↦ by ring
    rw [Finset.sum_congr rfl fun j _ ↦ e j, ← Finset.mul_sum]
    calc (blockConst * Wt * x * Real.log x * θ) * ∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ j
        ≤ (blockConst * Wt * x * Real.log x * θ) * 2 :=
          mul_le_mul_of_nonneg_left hgeo (by positivity)
      _ = 2 * blockConst * Wt * x * Real.log x * θ := by ring
  -- the tail
  obtain ⟨hJa, hJb⟩ := hxj J le_rfl
  have hxJ2 : x / 2 ^ J ≤ 2 * y := by
    rw [div_le_iff₀ (by positivity)]
    have h : y * y ≤ y * (2 ^ J * 2) :=
      mul_le_mul_of_nonneg_left (by rw [← pow_succ]; exact hJ2.le) hy0.le
    rw [← hyy]; linarith
  have hu1 : 1 ≤ x / 2 ^ J := by linarith
  have hψ := norm_psiLam_le w hu1
  have hP := norm_mainP_le d E hE hu1
  have hlogJ : Real.log (x / 2 ^ J) ≤ Real.log x := Real.log_le_log (by linarith) hJb
  have htail : ‖psiLam w.1 (x / 2 ^ J) - mainP d E (x / 2 ^ J)‖ ≤
      2 * (x * θ) * Real.log x *
        ((Module.finrank ℚ K : ℝ) + (d.polarOrder 1 : ℝ) + excInv d E) := by
    have hA : (Module.finrank ℚ K : ℝ) * (x / 2 ^ J) * Real.log (x / 2 ^ J) ≤
        (x / 2 ^ J) * Real.log x * (Module.finrank ℚ K : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hlogJ
        (mul_nonneg hdeg (by linarith : (0 : ℝ) ≤ x / 2 ^ J))
      linarith
    have hB : (x / 2 ^ J) * ((d.polarOrder 1 : ℝ) + excInv d E) ≤
        (x / 2 ^ J) * Real.log x * ((d.polarOrder 1 : ℝ) + excInv d E) := by
      have h0 : 0 ≤ (x / 2 ^ J) * ((d.polarOrder 1 : ℝ) + excInv d E) :=
        mul_nonneg (by linarith) (by linarith)
      have h := mul_le_mul_of_nonneg_left hlogx h0
      linarith
    have hC : (x / 2 ^ J) * Real.log x *
          ((Module.finrank ℚ K : ℝ) + (d.polarOrder 1 : ℝ) + excInv d E) ≤
        2 * (x * θ) * Real.log x *
          ((Module.finrank ℚ K : ℝ) + (d.polarOrder 1 : ℝ) + excInv d E) := by
      have h0 : 0 ≤ Real.log x *
          ((Module.finrank ℚ K : ℝ) + (d.polarOrder 1 : ℝ) + excInv d E) :=
        mul_nonneg hL0 (by linarith)
      have h1 : x / 2 ^ J ≤ 2 * (x * θ) := by linarith
      have h := mul_le_mul_of_nonneg_right h1 h0
      linarith
    calc ‖psiLam w.1 (x / 2 ^ J) - mainP d E (x / 2 ^ J)‖
        ≤ ‖psiLam w.1 (x / 2 ^ J)‖ + ‖mainP d E (x / 2 ^ J)‖ := norm_sub_le _ _
      _ ≤ 2 * (x * θ) * Real.log x *
          ((Module.finrank ℚ K : ℝ) + (d.polarOrder 1 : ℝ) + excInv d E) := by linarith
  -- the value at `j = 0`
  have hg0 : psiLam w.1 (x / 2 ^ 0) - mainP d E (x / 2 ^ 0) =
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, lamOf w.1 n) - (d.polarOrder 1 : ℂ) * x +
        ∑ ρ ∈ E, (zmult d ρ : ℂ) * ((x : ℂ) ^ ρ / ρ) := by
    rw [pow_zero, div_one]
    unfold psiLam mainP
    have hI : Finset.Icc 1 ⌊x⌋₊ = Finset.Ioc 0 ⌊x⌋₊ := by
      ext n; rw [Finset.mem_Icc, Finset.mem_Ioc]; exact Iff.rfl
    rw [hI]
    ring
  rw [← hg0]
  have hWeq : lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) + (Module.finrank ℚ K : ℝ) +
      (d.polarOrder 1 : ℝ) + excW d E = Wt + excInv d E := by
    rw [excW_eq, hWt]; ring
  rw [hWeq]
  have hX : 0 ≤ x * Real.log x * θ := by positivity
  have h1 : 0 ≤ blockConst * excInv d E * (x * Real.log x * θ) := by positivity
  have h2 : ((Module.finrank ℚ K : ℝ) + (d.polarOrder 1 : ℝ)) * (x * Real.log x * θ) ≤
      Wt * (x * Real.log x * θ) := mul_le_mul_of_nonneg_right hWt0 hX
  calc ‖psiLam w.1 (x / 2 ^ 0) - mainP d E (x / 2 ^ 0)‖
      = ‖((psiLam w.1 (x / 2 ^ 0) - mainP d E (x / 2 ^ 0)) -
          (psiLam w.1 (x / 2 ^ J) - mainP d E (x / 2 ^ J))) +
          (psiLam w.1 (x / 2 ^ J) - mainP d E (x / 2 ^ J))‖ := by rw [sub_add_cancel]
    _ ≤ ‖(psiLam w.1 (x / 2 ^ 0) - mainP d E (x / 2 ^ 0)) -
          (psiLam w.1 (x / 2 ^ J) - mainP d E (x / 2 ^ J))‖ +
          ‖psiLam w.1 (x / 2 ^ J) - mainP d E (x / 2 ^ J)‖ := norm_add_le _ _
    _ ≤ 2 * blockConst * Wt * x * Real.log x * θ +
          2 * (x * θ) * Real.log x *
            ((Module.finrank ℚ K : ℝ) + (d.polarOrder 1 : ℝ) + excInv d E) :=
        add_le_add (htel.trans hsumE) htail
    _ ≤ sharpConst * (Wt + excInv d E) * x * Real.log x * θ := by
        unfold sharpConst
        nlinarith

/-- **Sharp-cutoff explicit formula**, poles only at `s = 1` (the original F1 statement; a special
case of `lamOf_sharp_sqrtLog01`, which allows poles at `0` and `1`). -/
theorem lamOf_sharp_sqrtLog (w : UnitaryIdealWeight K) (d : AnalyticLFunctionData)
    (hcoeff : d.coeff = normCoeff K w.1.toIdealArithmeticFunction) {H : ℝ}
    (hd : StandardL d) (hH : ShiftBound d H) (hH0 : 0 ≤ H)
    (hpole : ∀ p : ℂ, d.polarOrder p ≠ 0 → p = 1)
    (E : Finset ℂ) (hE : ∀ ρ ∈ E, 0 < ρ.re ∧ ρ.re ≤ 1)
    {c₀ Q D : ℝ} (hc₀ : 0 < c₀) (hQ : 0 ≤ Q) (hD : 0 < D)
    (hzf : ∀ ρ : ℂ, d.entireCompletion ρ = 0 → ρ ∉ E →
      c₀ / (Q + D * Real.log (2 * |ρ.im| + H + 5)) ≤ 1 - ρ.re)
    {x : ℝ} (hx : 9 ≤ x)
    (hcond : Q + D * Real.log (H + 5) ≤ Real.sqrt (Real.log x) / 2) :
    ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, lamOf w.1 n) - (d.polarOrder 1 : ℂ) * x +
        ∑ ρ ∈ E, (zmult d ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)‖ ≤
      sharpConst * (lcond d H ((Module.finrank ℚ K : ℝ) * hlConst) + (Module.finrank ℚ K : ℝ) +
          (d.polarOrder 1 : ℝ) + excW d E) * x * Real.log x *
        Real.exp (-(min (1 / 2) (c₀ / (1 + 2 * D)) / 10) * Real.sqrt (Real.log x)) :=
  lamOf_sharp_sqrtLog01 w d hcoeff hd hH hH0 (fun p hp ↦ Or.inr (hpole p hp)) E hE hc₀ hQ hD hzf
    hx hcond

end ManinKP.Kai

end
