module

public import Mathproof.Manin72Full.Kai.TypeIIIdealFinal
public import Mathproof.Manin72Full.Kai.TypeIIIdealCover
public import Mathproof.Manin72Full.Kai.MinorArcBridge
public import Mathproof.Manin72Full.Kai.MinorTvec
public import Mathproof.Manin72Full.Kai.MinorTypeIWideMain

@[expose] public section

section
/-! # F13: Type II from Type I, one ideal class, one orientation, in closed form

`typeII_side_sq_le`: `typeII_block_sq_le` summed over the dyadic blocks `2^j D₁ ≤ N𝔪 < 2^{j+1} D₁`
with abstract second-moment hypotheses on the two coefficient sequences, a single Type I majorant
`T` at one radius `N' ≥ Cs R` and one constant `Cs`:
`|Σ_{𝔪∈M} Σ_{𝔢∈E} A(𝔪) B(𝔢) Σ_{v} e(⟨θ, v⟩)|² ≤ Cs (1+log R)^{2+2r} a₀ b₀ R^n (R^n / V + Σ T)`.
Either variable can be put in the `M` slot.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ManinKP.Kai.TypeII

open ManinKP.PrimeAP3 NumberField Module Finset

open scoped Classical

variable {K : Type*} [Field K] [NumberField K]
variable {κ μ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
  [Fintype ι] [DecidableEq ι]

lemma root_facts {n : ℕ} (hn : 0 < n) {P : ℝ} (hP : 1 ≤ P) :
    1 ≤ P ^ ((1 : ℝ) / n) ∧ (P ^ ((1 : ℝ) / n)) ^ n = P := by
  refine ⟨Real.one_le_rpow hP (by positivity), ?_⟩
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  have : (1 : ℝ) / n * n = 1 := by
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  rw [this, Real.rpow_one]

/-- The unit-fibre factor is `≪ (1 + log R)^r`. -/
lemma fibre_factor_le {C₂ C₃ G : ℝ} (hC₂ : 0 ≤ C₂) (hC₃ : 1 ≤ C₃) (hG : 1 ≤ G) (r : ℕ)
    {R x : ℝ} (hR : 1 ≤ R) (hx1 : 1 ≤ x) (hx : x ≤ 2 * G * R) :
    (2 * C₂ * Real.log (C₃ * x) + 1) ^ r ≤
      (2 * C₂ * Real.log (2 * C₃ * G) + 2 * C₂ + 1) ^ r * (1 + Real.log R) ^ r := by
  have hl0 : 0 ≤ Real.log R := Real.log_nonneg hR
  have hα0 : 0 ≤ Real.log (2 * C₃ * G) := Real.log_nonneg (by nlinarith)
  have h1 : 0 ≤ Real.log (C₃ * x) := Real.log_nonneg (by nlinarith)
  have h2 : Real.log (C₃ * x) ≤ Real.log (2 * C₃ * G) + Real.log R := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    apply Real.log_le_log (by positivity)
    nlinarith
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  have h3 : 0 ≤ C₂ * Real.log (2 * C₃ * G) * Real.log R := by positivity
  have h4 : C₂ * Real.log (C₃ * x) ≤ C₂ * (Real.log (2 * C₃ * G) + Real.log R) :=
    mul_le_mul_of_nonneg_left h2 hC₂
  nlinarith

lemma side_alg (a₀ P cL Q b₀ C₆ Rn c W : ℝ) (hP : P ≠ 0) :
    (a₀ * P) * (cL * Q * (b₀ * (C₆ * Rn / P))) * (c * Q * W) =
      cL * C₆ * c * Q ^ 2 * (a₀ * b₀ * Rn * W) := by
  field_simp

set_option maxHeartbeats 1600000 in
/-- **Type II from Type I: one ideal class, one orientation, closed form.** -/
theorem typeII_side_sq_le {a b c : Ideal (𝓞 K)} {g : 𝓞 K} (hg0 : g ≠ 0) (ha : a ≠ ⊥)
    (hbc : b * c = Ideal.span {g} * a) (hb : b ≠ ⊥) (hc : c ≠ ⊥)
    (γ : Basis κ ℤ b) (δ : Basis μ ℤ c) (β : Basis ι ℤ a)
    (m : (κ → ℤ) →ₗ[ℤ] (μ → ℤ) →ₗ[ℤ] (ι → ℤ))
    (hm : ∀ y z, g * pt β (m y z) = pt γ y * pt δ z)
    (hκ : Fintype.card κ = finrank ℚ K) {C₆ : ℝ} (hC₆ : 1 ≤ C₆)
    (hnormβ : ∀ R : ℤ, 0 ≤ R → ∀ v ∈ (boxZ R : Finset (ι → ℤ)),
      (Ideal.absNorm (Ideal.span {pt β v}) : ℝ) ≤ C₆ * (R : ℝ) ^ finrank ℚ K) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∀ R : ℤ, 1 ≤ R → ∀ D₁ : ℝ, 1 ≤ D₁ → D₁ ≤ (R : ℝ) ^ finrank ℚ K →
      ∀ V : ℝ, 1 ≤ V → ∀ N' : ℤ, Cs * R ≤ (N' : ℝ) →
      ∀ M : Finset (Ideal (𝓞 K)),
        (∀ 𝔪 ∈ M, 𝔪 ≠ ⊥ ∧ D₁ ≤ (Ideal.absNorm 𝔪 : ℝ) ∧
          (Ideal.absNorm 𝔪 : ℝ) ≤ C₆ * (R : ℝ) ^ finrank ℚ K ∧
          Submodule.IsPrincipal (𝔪 * b)) →
      ∀ E : Finset (Ideal (𝓞 K)), (∀ 𝔢 ∈ E, 𝔢 ≠ ⊥ ∧ V ≤ (Ideal.absNorm 𝔢 : ℝ)) →
      ∀ (A B : Ideal (𝓞 K) → ℂ) (a₀ b₀ : ℝ), 0 ≤ a₀ → 0 ≤ b₀ →
        (∀ P : ℝ, 1 ≤ P →
          ∑ 𝔪 ∈ M.filter (fun 𝔪 => (Ideal.absNorm 𝔪 : ℝ) ≤ 2 * P), ‖A 𝔪‖ ^ 2 ≤ a₀ * P) →
        (∀ Y : ℝ, 1 ≤ Y →
          ∑ 𝔢 ∈ E.filter (fun 𝔢 => (Ideal.absNorm 𝔢 : ℝ) ≤ Y), ‖B 𝔢‖ ^ 2 ≤ b₀ * Y) →
      ∀ S : Set (ι → ℝ), Convex ℝ S → ∀ (θ : ι → ℝ) (T : Ideal (𝓞 K) → ℝ), (∀ 𝔣, 0 ≤ T 𝔣) →
        (∀ 𝔣 : Ideal (𝓞 K), 𝔣 ≠ ⊥ → ∀ S'' : Set (ι → ℝ), Convex ℝ S'' →
          ‖∑ v ∈ (latticeIn S'' N').filter (fun v => pt β v ∈ 𝔣 * a), eK (ph θ v)‖ ≤ T 𝔣) →
      ∀ Ttot : ℝ,
        ∑ 𝔣 ∈ idealsNormLe K (Cs * (R : ℝ) ^ finrank ℚ K / D₁), T 𝔣 ≤ Ttot →
        ‖∑ 𝔪 ∈ M, ∑ 𝔢 ∈ E, A 𝔪 * B 𝔢 *
            ∑ v ∈ (latticeIn S R).filter (fun v => Ideal.span {pt β v} = a * 𝔪 * 𝔢),
              eK (ph θ v)‖ ^ 2 ≤
          Cs * (1 + Real.log R) ^ (2 + 2 * NumberField.Units.rank K) * a₀ * b₀ *
            (R : ℝ) ^ finrank ℚ K * ((R : ℝ) ^ finrank ℚ K / V + Ttot) := by
  obtain ⟨C₁, C₂, C₃, C₅, Cm, hC₁, hC₂, hC₃, hC₅, hCm, h⟩ :=
    typeII_block_sq_le hg0 hbc hb hc γ δ β m hm
  have hn : 0 < finrank ℚ K := finrank_pos
  have hCmR : (0 : ℝ) ≤ Cm := by exact_mod_cast hCm
  set w : ℝ := (Nat.card (NumberField.Units.torsion K) : ℝ) with hw
  have hw0 : 0 ≤ w := by rw [hw]; positivity
  set G : ℝ := C₁ + C₆ with hGdef
  have hG : 2 ≤ G := by linarith
  have hαpos : 0 ≤ Real.log (2 * C₃ * G) := Real.log_nonneg (by nlinarith)
  set cL : ℝ := w * (2 * C₂ * Real.log (2 * C₃ * G) + 2 * C₂ + 1) ^ NumberField.Units.rank K
    with hcL
  have hcL0 : 0 ≤ cL := by rw [hcL]; positivity
  have hlC₆ : 0 ≤ Real.log C₆ := Real.log_nonneg hC₆
  set cJ : ℝ := 1 + 2 * Real.log C₆ + 2 * (finrank ℚ K : ℝ) with hcJ
  have hcJ0 : 0 ≤ cJ := by rw [hcJ]; positivity
  set c₇ : ℝ := (7 * C₁) ^ finrank ℚ K with hc₇
  have hc₇0 : 0 ≤ c₇ := by rw [hc₇]; positivity
  set K₁ : ℝ := cL * C₆ * (c₇ * C₆ + cL) with hK₁
  have hK₁0 : 0 ≤ K₁ := by rw [hK₁]; positivity
  set Cs : ℝ := 1 + 6 * Cm * C₁ * G + C₅ * (2 * G) ^ finrank ℚ K + cJ ^ 2 * K₁ with hCs
  clear_value Cs K₁ c₇ cJ cL G w
  have hCs1 : 6 * Cm * C₁ * G ≤ Cs := by
    rw [hCs]; have : 0 ≤ C₅ * (2 * G) ^ finrank ℚ K := by positivity
    nlinarith [sq_nonneg cJ]
  have hCs2 : C₅ * (2 * G) ^ finrank ℚ K ≤ Cs := by
    rw [hCs]; have : 0 ≤ 6 * Cm * C₁ * G := by positivity
    nlinarith [sq_nonneg cJ]
  have hCs3 : cJ ^ 2 * K₁ ≤ Cs := by
    rw [hCs]; have : 0 ≤ 6 * Cm * C₁ * G := by positivity
    have : 0 ≤ C₅ * (2 * G) ^ finrank ℚ K := by positivity
    linarith
  have hCs0 : 1 ≤ Cs := by
    rw [hCs]; have : 0 ≤ 6 * Cm * C₁ * G := by positivity
    have : 0 ≤ C₅ * (2 * G) ^ finrank ℚ K := by positivity
    nlinarith [sq_nonneg cJ]
  refine ⟨Cs, hCs0, ?_⟩
  intro R hR D₁ hD₁ hD₁R V hV N' hN' M hM E hE A B a₀ b₀ ha₀ hb₀ hA hB S hS θ T hT0 hT Ttot hTtot
  have hR0 : 0 ≤ R := by omega
  have hRr : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hl0 : 0 ≤ Real.log R := Real.log_nonneg hRr
  set Rn : ℝ := (R : ℝ) ^ finrank ℚ K with hRn
  have hRn1 : 1 ≤ Rn := one_le_pow₀ hRr
  set Q : ℝ := (1 + Real.log R) ^ NumberField.Units.rank K with hQ
  have hQ1 : 1 ≤ Q := one_le_pow₀ (by linarith)
  have hTtot0 : 0 ≤ Ttot := le_trans (sum_nonneg fun 𝔣 _ => hT0 𝔣) hTtot
  set term : Ideal (𝓞 K) → Ideal (𝓞 K) → ℂ := fun 𝔪 𝔢 => A 𝔪 * B 𝔢 *
    ∑ v ∈ (latticeIn S R).filter (fun v => Ideal.span {pt β v} = a * 𝔪 * 𝔢), eK (ph θ v)
    with hterm
  set X : ℝ := a₀ * b₀ * Rn * (Rn / V + Ttot) with hX
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  -- one block
  have hblock : ∀ P : ℝ, 1 ≤ P → D₁ ≤ P → P ≤ C₆ * Rn → ∀ M' : Finset (Ideal (𝓞 K)),
      M' ⊆ M → (∀ 𝔪 ∈ M', P ≤ (Ideal.absNorm 𝔪 : ℝ) ∧ (Ideal.absNorm 𝔪 : ℝ) ≤ 2 * P) →
      ‖∑ 𝔪 ∈ M', ∑ 𝔢 ∈ E, term 𝔪 𝔢‖ ^ 2 ≤ K₁ * Q ^ 2 * X := by
    intro P hP hD₁P hPZ M' hM'M hM'
    have hP0 : 0 < P := by linarith
    obtain ⟨hp1, hpn⟩ := root_facts hn hP
    set p : ℝ := P ^ ((1 : ℝ) / finrank ℚ K) with hp
    have hp0 : 0 < p := by linarith
    have hpR : p ≤ C₆ * R := by
      have h1 : p ^ finrank ℚ K ≤ (C₆ * R) ^ finrank ℚ K := by
        rw [hpn, mul_pow]
        calc P ≤ C₆ * Rn := hPZ
          _ ≤ C₆ ^ finrank ℚ K * Rn :=
            mul_le_mul_of_nonneg_right (le_self_pow₀ hC₆ hn.ne') (by positivity)
      exact (pow_le_pow_iff_left₀ hp0.le (by positivity) hn.ne').mp h1
    set R₁ : ℤ := ⌈2 * C₁ * p⌉ with hR₁
    set R₂ : ℤ := ⌈C₁ * R / p⌉ with hR₂
    have hR₁ge : 2 * C₁ * p ≤ (R₁ : ℝ) := Int.le_ceil _
    have hR₂ge : C₁ * R / p ≤ (R₂ : ℝ) := Int.le_ceil _
    have hC₁p : 1 ≤ C₁ * p := one_le_mul_of_one_le_of_one_le hC₁ hp1
    have hR₁le : (R₁ : ℝ) ≤ 3 * C₁ * p := by
      have := Int.ceil_lt_add_one (2 * C₁ * p)
      linarith
    have hR₁0 : (0 : ℝ) ≤ R₁ := le_trans (by positivity) hR₁ge
    have hR₂le : (R₂ : ℝ) ≤ G * R / p := by
      have h1 := Int.ceil_lt_add_one (C₁ * R / p)
      have h2 : 1 ≤ C₆ * R / p := (one_le_div hp0).mpr hpR
      have h3 : G * R / p = C₁ * R / p + C₆ * R / p := by rw [hGdef]; ring
      rw [h3]; linarith
    have hR₂pos : (1 : ℝ) ≤ R₂ := by
      have : (1 : ℤ) ≤ R₂ := Int.one_le_ceil_iff.mpr (by positivity)
      exact_mod_cast this
    have hGR0 : 0 ≤ G * R := by positivity
    have hR₂leGR : (R₂ : ℝ) ≤ G * R := hR₂le.trans (div_le_self hGR0 hp1)
    -- radius
    have hrad : Cm * R₁ * (2 * R₂) ≤ N' := by
      have h1 : (Cm : ℝ) * R₁ * (2 * R₂) ≤ Cm * (3 * C₁ * p) * (2 * (G * R / p)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hR₁le hCmR)
          (mul_le_mul_of_nonneg_left hR₂le zero_le_two) (by linarith) (by positivity)
      have h2 : (Cm : ℝ) * (3 * C₁ * p) * (2 * (G * R / p)) = 6 * Cm * C₁ * G * R := by
        field_simp; ring
      have h3 : 6 * Cm * C₁ * G * R ≤ Cs * R := mul_le_mul_of_nonneg_right hCs1 (by linarith)
      have h4 : ((Cm * R₁ * (2 * R₂) : ℤ) : ℝ) ≤ (N' : ℝ) := by
        push_cast; linarith
      exact_mod_cast h4
    have hTj := typeI_radius_mono β θ hrad T hT
    have hM'full : ∀ 𝔪 ∈ M', 𝔪 ≠ ⊥ ∧ P ≤ (Ideal.absNorm 𝔪 : ℝ) ∧
        (Ideal.absNorm 𝔪 : ℝ) ≤ 2 * P ∧ Submodule.IsPrincipal (𝔪 * b) := fun 𝔪 h𝔪 =>
      ⟨(hM 𝔪 (hM'M h𝔪)).1, (hM' 𝔪 h𝔪).1, (hM' 𝔪 h𝔪).2, (hM 𝔪 (hM'M h𝔪)).2.2.2⟩
    set E' : Finset (Ideal (𝓞 K)) :=
      E.filter (fun 𝔢 => (Ideal.absNorm 𝔢 : ℝ) ≤ C₆ * (R : ℝ) ^ finrank ℚ K / P) with hE'
    have hFE : ∑ 𝔪 ∈ M', ∑ 𝔢 ∈ E, term 𝔪 𝔢 = ∑ 𝔪 ∈ M', ∑ 𝔢 ∈ E', term 𝔪 𝔢 := by
      refine sum_congr rfl fun 𝔪 h𝔪 => ?_
      symm
      refine sum_subset (filter_subset _ _) fun 𝔢 h𝔢 hnot => ?_
      have hne : ¬ (Ideal.absNorm 𝔢 : ℝ) ≤ C₆ * (R : ℝ) ^ finrank ℚ K / P :=
        fun h' => hnot (mem_filter.mpr ⟨h𝔢, h'⟩)
      show A 𝔪 * B 𝔢 * _ = 0
      rw [inner_eq_zero_of_norm ha β hnormβ S hR0 θ hP0 (hM' 𝔪 h𝔪).1 hne, mul_zero]
    rw [hFE]
    by_cases hVP : C₆ * Rn / P < V
    · have hempty : E' = ∅ := by
        rw [hE', filter_eq_empty_iff]
        intro 𝔢 h𝔢 hle
        have := (hE 𝔢 h𝔢).2
        rw [← hRn] at hle
        linarith
      rw [hempty]
      simp only [sum_empty, sum_const_zero, norm_zero]
      have : 0 ≤ K₁ * Q ^ 2 * X := by positivity
      simpa using this
    · have hY : V ≤ C₆ * Rn / P := not_lt.mp hVP
      have hV0 : 0 < V := by linarith
      have hPV : P ≤ C₆ * Rn / V := by
        rw [le_div_iff₀ hV0]
        have := (le_div_iff₀ hP0).mp hY
        linarith
      have hmain := h P hP R hR R₁ R₂ hR₁ge hR₂ge M' hM'full E'
        (fun 𝔢 h𝔢 => (hE 𝔢 (mem_filter.mp h𝔢).1).1) A B S hS θ T hTj
      -- the factors
      have f1 : ∑ 𝔪 ∈ M', ‖A 𝔪‖ ^ 2 ≤ a₀ * P := by
        refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity) (hA P hP)
        intro 𝔪 h𝔪
        exact mem_filter.mpr ⟨hM'M h𝔪, (hM' 𝔪 h𝔪).2⟩
      have f2 : ∑ 𝔢 ∈ E', ‖B 𝔢‖ ^ 2 ≤ b₀ * (C₆ * Rn / P) := hB _ (hV.trans hY)
      have f2' : 0 ≤ ∑ 𝔢 ∈ E', ‖B 𝔢‖ ^ 2 := sum_nonneg fun _ _ => by positivity
      have g1 : (2 * C₂ * Real.log (C₃ * (R₂ : ℝ)) + 1) ^ NumberField.Units.rank K ≤
          (2 * C₂ * Real.log (2 * C₃ * G) + 2 * C₂ + 1) ^ NumberField.Units.rank K * Q :=
        fibre_factor_le hC₂ hC₃ (by linarith) _ hRr hR₂pos (by linarith)
      have g2 : (2 * C₂ * Real.log (C₃ * ((2 * R₂ : ℤ) : ℝ)) + 1) ^ NumberField.Units.rank K ≤
          (2 * C₂ * Real.log (2 * C₃ * G) + 2 * C₂ + 1) ^ NumberField.Units.rank K * Q := by
        refine fibre_factor_le hC₂ hC₃ (by linarith) _ hRr ?_ ?_
        · push_cast; linarith
        · push_cast; linarith
      have L1 : w * (2 * C₂ * Real.log (C₃ * (R₂ : ℝ)) + 1) ^ NumberField.Units.rank K ≤
          cL * Q := by
        calc _ ≤ w * ((2 * C₂ * Real.log (2 * C₃ * G) + 2 * C₂ + 1) ^ NumberField.Units.rank K * Q) :=
              mul_le_mul_of_nonneg_left g1 hw0
          _ = cL * Q := by rw [hcL]; ring
      have L2 : w * (2 * C₂ * Real.log (C₃ * ((2 * R₂ : ℤ) : ℝ)) + 1) ^
          NumberField.Units.rank K ≤ cL * Q := by
        calc _ ≤ w * ((2 * C₂ * Real.log (2 * C₃ * G) + 2 * C₂ + 1) ^ NumberField.Units.rank K * Q) :=
              mul_le_mul_of_nonneg_left g2 hw0
          _ = cL * Q := by rw [hcL]; ring
      have hlog1 : 0 ≤ Real.log (C₃ * (R₂ : ℝ)) :=
        Real.log_nonneg (one_le_mul_of_one_le_of_one_le hC₃ hR₂pos)
      have hlog2 : 0 ≤ Real.log (C₃ * ((2 * R₂ : ℤ) : ℝ)) := by
        apply Real.log_nonneg; push_cast
        exact one_le_mul_of_one_le_of_one_le hC₃ (by linarith)
      have L1' : 0 ≤ w * (2 * C₂ * Real.log (C₃ * (R₂ : ℝ)) + 1) ^ NumberField.Units.rank K := by
        positivity
      have L2' : 0 ≤ w * (2 * C₂ * Real.log (C₃ * ((2 * R₂ : ℤ) : ℝ)) + 1) ^
          NumberField.Units.rank K := by positivity
      have f3 : (2 * (R₁ : ℝ) + 1) ^ Fintype.card κ ≤ c₇ * (C₆ * Rn / V) := by
        rw [hκ]
        calc (2 * (R₁ : ℝ) + 1) ^ finrank ℚ K ≤ (7 * C₁ * p) ^ finrank ℚ K :=
              pow_le_pow_left₀ (by linarith) (by linarith) _
          _ = c₇ * P := by rw [mul_pow, hpn, hc₇]
          _ ≤ c₇ * (C₆ * Rn / V) := mul_le_mul_of_nonneg_left hPV hc₇0
      have f4 : ∑ 𝔣 ∈ idealsNormLe K (C₅ * ((2 * R₂ : ℤ) : ℝ) ^ finrank ℚ K), T 𝔣 ≤ Ttot := by
        refine le_trans (sum_le_sum_of_subset_of_nonneg
          (idealsNormLe_mono (by positivity) ?_) fun 𝔣 _ _ => hT0 𝔣) hTtot
        have h1 : ((2 * R₂ : ℤ) : ℝ) ≤ 2 * G * R / p := by
          push_cast; rw [mul_assoc, mul_div_assoc]; linarith
        have h2 : ((2 * R₂ : ℤ) : ℝ) ^ finrank ℚ K ≤ (2 * G) ^ finrank ℚ K * Rn / P := by
          calc ((2 * R₂ : ℤ) : ℝ) ^ finrank ℚ K ≤ (2 * G * R / p) ^ finrank ℚ K :=
                pow_le_pow_left₀ (by push_cast; linarith) h1 _
            _ = (2 * G) ^ finrank ℚ K * Rn / P := by rw [div_pow, mul_pow, hpn]
        calc C₅ * ((2 * R₂ : ℤ) : ℝ) ^ finrank ℚ K
            ≤ C₅ * ((2 * G) ^ finrank ℚ K * Rn / P) :=
              mul_le_mul_of_nonneg_left h2 (by linarith)
          _ = C₅ * (2 * G) ^ finrank ℚ K * Rn / P := by ring
          _ ≤ Cs * Rn / D₁ :=
              div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hCs2 (by positivity))
                (by linarith) hD₁P
      have hRV0 : 0 ≤ Rn / V := by positivity
      have f5 : (2 * (R₁ : ℝ) + 1) ^ Fintype.card κ +
          w * (2 * C₂ * Real.log (C₃ * ((2 * R₂ : ℤ) : ℝ)) + 1) ^ NumberField.Units.rank K *
            ∑ 𝔣 ∈ idealsNormLe K (C₅ * ((2 * R₂ : ℤ) : ℝ) ^ finrank ℚ K), T 𝔣 ≤
          (c₇ * C₆ + cL) * Q * (Rn / V + Ttot) := by
        have h1 : w * (2 * C₂ * Real.log (C₃ * ((2 * R₂ : ℤ) : ℝ)) + 1) ^
            NumberField.Units.rank K *
            ∑ 𝔣 ∈ idealsNormLe K (C₅ * ((2 * R₂ : ℤ) : ℝ) ^ finrank ℚ K), T 𝔣 ≤
            cL * Q * Ttot :=
          mul_le_mul L2 f4 (sum_nonneg fun 𝔣 _ => hT0 𝔣) (by positivity)
        have h2 : c₇ * (C₆ * Rn / V) ≤ c₇ * C₆ * Q * (Rn / V) := by
          have : c₇ * (C₆ * Rn / V) = c₇ * C₆ * 1 * (Rn / V) := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hQ1 (by positivity)) hRV0
        have h3 : 0 ≤ c₇ * C₆ * Q * Ttot := by positivity
        have h4 : 0 ≤ cL * Q * (Rn / V) := by positivity
        have h5 : (c₇ * C₆ + cL) * Q * (Rn / V + Ttot) =
            c₇ * C₆ * Q * (Rn / V) + c₇ * C₆ * Q * Ttot + cL * Q * (Rn / V) + cL * Q * Ttot := by
          ring
        rw [h5]; linarith
      have f6 : w * (2 * C₂ * Real.log (C₃ * (R₂ : ℝ)) + 1) ^ NumberField.Units.rank K *
          ∑ 𝔢 ∈ E', ‖B 𝔢‖ ^ 2 ≤ cL * Q * (b₀ * (C₆ * Rn / P)) :=
        mul_le_mul L1 f2 f2' (by positivity)
      have hfin : (a₀ * P) * (cL * Q * (b₀ * (C₆ * Rn / P))) *
          ((c₇ * C₆ + cL) * Q * (Rn / V + Ttot)) = K₁ * Q ^ 2 * X := by
        rw [hK₁]; exact side_alg a₀ P cL Q b₀ C₆ Rn (c₇ * C₆ + cL) (Rn / V + Ttot) hP0.ne'
      rw [← hfin]
      refine le_trans hmain ?_
      refine mul_le_mul (mul_le_mul f1 f6 (by positivity) (by positivity)) f5 ?_ (by positivity)
      have : 0 ≤ ∑ 𝔣 ∈ idealsNormLe K (C₅ * ((2 * R₂ : ℤ) : ℝ) ^ finrank ℚ K), T 𝔣 :=
        sum_nonneg fun 𝔣 _ => hT0 𝔣
      positivity
  -- the dyadic decomposition
  set mm : ℕ := ⌊C₆ * Rn / D₁⌋₊ with hmm
  have hD₁0 : 0 < D₁ := by linarith
  have hratio : 1 ≤ C₆ * Rn / D₁ := by
    rw [one_le_div hD₁0]; nlinarith
  have hmm0 : mm ≠ 0 := (Nat.floor_pos.mpr hratio).ne'
  have hmmle : (mm : ℝ) ≤ C₆ * Rn / D₁ := Nat.floor_le (by linarith)
  set J : ℕ := Nat.log 2 mm + 1 with hJ
  have hJgt : C₆ * Rn < 2 ^ J * D₁ := by
    have h1 : mm < 2 ^ J := Nat.lt_pow_succ_log_self (by norm_num) mm
    have h2 : C₆ * Rn / D₁ < (mm : ℝ) + 1 := Nat.lt_floor_add_one _
    have h3 : (mm : ℝ) + 1 ≤ (2 : ℝ) ^ J := by exact_mod_cast h1
    have h4 : C₆ * Rn / D₁ < (2 : ℝ) ^ J := by linarith
    exact (div_lt_iff₀ hD₁0).mp h4
  have hpowle : ∀ j, j < J → (2 : ℝ) ^ j * D₁ ≤ C₆ * Rn := by
    intro j hj
    have h1 : 2 ^ j ≤ mm :=
      (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (Nat.pow_log_le_self 2 hmm0)
    have h2 : (2 : ℝ) ^ j ≤ (mm : ℝ) := by exact_mod_cast h1
    exact (le_div_iff₀ hD₁0).mp (h2.trans hmmle)
  have hJle : (J : ℝ) ≤ cJ * (1 + Real.log R) := by
    have h1 : (2 : ℝ) ^ Nat.log 2 mm ≤ C₆ * Rn := by
      have := hpowle (Nat.log 2 mm) (by omega)
      nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) (Nat.log 2 mm)]
    have h2 : Real.log ((2 : ℝ) ^ Nat.log 2 mm) ≤ Real.log (C₆ * Rn) :=
      Real.log_le_log (by positivity) h1
    rw [Real.log_pow, Real.log_mul (by linarith) (by linarith), hRn, Real.log_pow] at h2
    have h3 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have h4 : (0 : ℝ) ≤ (Nat.log 2 mm : ℝ) := Nat.cast_nonneg _
    have h5 : (Nat.log 2 mm : ℝ) ≤ 2 * (Real.log C₆ + (finrank ℚ K : ℝ) * Real.log R) := by
      nlinarith
    have h6 : (J : ℝ) = (Nat.log 2 mm : ℝ) + 1 := by rw [hJ]; push_cast; ring
    have h7 : (0 : ℝ) ≤ (finrank ℚ K : ℝ) := Nat.cast_nonneg _
    rw [h6, hcJ]
    nlinarith [mul_nonneg hlC₆ hl0]
  have hex : ∀ 𝔪 : Ideal (𝓞 K), ∃ j : ℕ, 𝔪 ∈ M →
      (j < J ∧ 2 ^ j * D₁ ≤ (Ideal.absNorm 𝔪 : ℝ) ∧
        (Ideal.absNorm 𝔪 : ℝ) < 2 ^ (j + 1) * D₁) := by
    intro 𝔪
    by_cases h𝔪 : 𝔪 ∈ M
    · obtain ⟨j, hj⟩ := exists_dyadic J (hM 𝔪 h𝔪).2.1 (lt_of_le_of_lt (hM 𝔪 h𝔪).2.2.1 hJgt)
      exact ⟨j, fun _ => hj⟩
    · exact ⟨0, fun h' => absurd h' h𝔪⟩
  choose idx hidx using hex
  set F : ℕ → ℂ := fun j => ∑ 𝔪 ∈ M.filter (fun 𝔪 => idx 𝔪 = j), ∑ 𝔢 ∈ E, term 𝔪 𝔢 with hF
  have hsplit : ∑ 𝔪 ∈ M, ∑ 𝔢 ∈ E, term 𝔪 𝔢 = ∑ j ∈ range J, F j :=
    (sum_fiberwise_of_maps_to (fun 𝔪 h𝔪 => mem_range.mpr (hidx 𝔪 h𝔪).1) _).symm
  have hFj : ∀ j, j < J → ‖F j‖ ^ 2 ≤ K₁ * Q ^ 2 * X := by
    intro j hj
    have hP : (1 : ℝ) ≤ 2 ^ j * D₁ :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) hD₁
    have hDP : D₁ ≤ 2 ^ j * D₁ := le_mul_of_one_le_left (by linarith) (one_le_pow₀ one_le_two)
    refine hblock (2 ^ j * D₁) hP hDP (hpowle j hj) _ (filter_subset _ _) ?_
    intro 𝔪 h𝔪
    obtain ⟨h𝔪M, hij⟩ := mem_filter.mp h𝔪
    have h1 := hidx 𝔪 h𝔪M
    rw [hij] at h1
    refine ⟨h1.2.1, ?_⟩
    have h2 : (2 : ℝ) ^ (j + 1) * D₁ = 2 * (2 ^ j * D₁) := by rw [pow_succ]; ring
    rw [h2] at h1
    exact h1.2.2.le
  show ‖∑ 𝔪 ∈ M, ∑ 𝔢 ∈ E, term 𝔪 𝔢‖ ^ 2 ≤ _
  rw [hsplit]
  have hKQX : 0 ≤ K₁ * Q ^ 2 * X := by positivity
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg _
  calc ‖∑ j ∈ range J, F j‖ ^ 2 ≤ (∑ j ∈ range J, ‖F j‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ ((range J).card : ℝ) * ∑ j ∈ range J, ‖F j‖ ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ (J : ℝ) * ∑ j ∈ range J, K₁ * Q ^ 2 * X := by
        rw [card_range]
        exact mul_le_mul_of_nonneg_left
          (sum_le_sum fun j hj => hFj j (mem_range.mp hj)) hJ0
    _ = (J : ℝ) ^ 2 * (K₁ * Q ^ 2 * X) := by
        rw [sum_const, card_range, nsmul_eq_mul]; ring
    _ ≤ (cJ * (1 + Real.log R)) ^ 2 * (K₁ * Q ^ 2 * X) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hJ0 hJle 2) hKQX
    _ = cJ ^ 2 * K₁ * ((1 + Real.log R) ^ (2 + 2 * NumberField.Units.rank K) * X) := by
        rw [hQ, pow_add, pow_mul']; ring
    _ ≤ Cs * ((1 + Real.log R) ^ (2 + 2 * NumberField.Units.rank K) * X) :=
        mul_le_mul_of_nonneg_right hCs3 (by positivity)
    _ = _ := by rw [hX]; ring

end ManinKP.Kai.TypeII

end


section
/-! # F13: the Type II bilinear sum, all classes, both orientations (non-asymptotic)

`typeII_total_le`: for coefficients `|A| ≤ τ_K` supported on `N𝔪 ≥ U` and `|B| ≤ Λ_K` supported on
`N𝔢 ≥ V`, a threshold `D₁`, and one Type I majorant `T` at radius `N' ≥ Ct R` with
`Σ_{N𝔣 ≤ Ct R^n / D₁} T ≤ Ttot`:
`|Σ_𝔪 Σ_𝔢 A B Σ_v e(⟨θ,v⟩)| ≤ Ct · Bd + Ct (1+log R)^{r+4} D₁²` whenever
`Ct (1+log R)^{8+2r} R^n (R^n/V + R^n/U + Ttot) ≤ Bd²`.
Pairs with `N𝔪 ≥ D₁`: `𝔪` in the `y` slot. Pairs with `N𝔪 < D₁ ≤ N𝔢`: `𝔢` in the `y` slot.
Pairs with both `< D₁`: trivial bound through the unit-fibre count.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ManinKP.Kai.TypeII

open ManinKP.PrimeAP3 NumberField Module Finset

open scoped Classical

variable {K : Type*} [Field K] [NumberField K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The conclusion of `typeII_side_sq_le` for the class datum `b`, with constant `Cs`. -/
def SideBound {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (b : Ideal (𝓞 K)) (C₆ Cs : ℝ) : Prop :=
  ∀ R : ℤ, 1 ≤ R → ∀ D₁ : ℝ, 1 ≤ D₁ → D₁ ≤ (R : ℝ) ^ finrank ℚ K →
      ∀ V : ℝ, 1 ≤ V → ∀ N' : ℤ, Cs * R ≤ (N' : ℝ) →
      ∀ M : Finset (Ideal (𝓞 K)),
        (∀ 𝔪 ∈ M, 𝔪 ≠ ⊥ ∧ D₁ ≤ (Ideal.absNorm 𝔪 : ℝ) ∧
          (Ideal.absNorm 𝔪 : ℝ) ≤ C₆ * (R : ℝ) ^ finrank ℚ K ∧
          Submodule.IsPrincipal (𝔪 * b)) →
      ∀ E : Finset (Ideal (𝓞 K)), (∀ 𝔢 ∈ E, 𝔢 ≠ ⊥ ∧ V ≤ (Ideal.absNorm 𝔢 : ℝ)) →
      ∀ (A B : Ideal (𝓞 K) → ℂ) (a₀ b₀ : ℝ), 0 ≤ a₀ → 0 ≤ b₀ →
        (∀ P : ℝ, 1 ≤ P →
          ∑ 𝔪 ∈ M.filter (fun 𝔪 => (Ideal.absNorm 𝔪 : ℝ) ≤ 2 * P), ‖A 𝔪‖ ^ 2 ≤ a₀ * P) →
        (∀ Y : ℝ, 1 ≤ Y →
          ∑ 𝔢 ∈ E.filter (fun 𝔢 => (Ideal.absNorm 𝔢 : ℝ) ≤ Y), ‖B 𝔢‖ ^ 2 ≤ b₀ * Y) →
      ∀ S : Set (ι → ℝ), Convex ℝ S → ∀ (θ : ι → ℝ) (T : Ideal (𝓞 K) → ℝ), (∀ 𝔣, 0 ≤ T 𝔣) →
        (∀ 𝔣 : Ideal (𝓞 K), 𝔣 ≠ ⊥ → ∀ S'' : Set (ι → ℝ), Convex ℝ S'' →
          ‖∑ v ∈ (latticeIn S'' N').filter (fun v => pt β v ∈ 𝔣 * a), eK (ph θ v)‖ ≤ T 𝔣) →
      ∀ Ttot : ℝ,
        ∑ 𝔣 ∈ idealsNormLe K (Cs * (R : ℝ) ^ finrank ℚ K / D₁), T 𝔣 ≤ Ttot →
        ‖∑ 𝔪 ∈ M, ∑ 𝔢 ∈ E, A 𝔪 * B 𝔢 *
            ∑ v ∈ (latticeIn S R).filter (fun v => Ideal.span {pt β v} = a * 𝔪 * 𝔢),
              eK (ph θ v)‖ ^ 2 ≤
          Cs * (1 + Real.log R) ^ (2 + 2 * NumberField.Units.rank K) * a₀ * b₀ *
            (R : ℝ) ^ finrank ℚ K * ((R : ℝ) ^ finrank ℚ K / V + Ttot)

lemma SideBound.mono {a : Ideal (𝓞 K)} {β : Basis ι ℤ a} {b : Ideal (𝓞 K)} {C₆ Cs Cs' : ℝ}
    (h1 : 1 ≤ Cs) (hle : Cs ≤ Cs') (H : SideBound β b C₆ Cs) : SideBound β b C₆ Cs' := by
  intro R hR D₁ hD₁ hD₁R V hV N' hN' M hM E hE A B a₀ b₀ ha₀ hb₀ hA hB S hS θ T hT0 hT Ttot hTtot
  have hRr : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hCs0 : 0 ≤ Cs := by linarith
  have hRn0 : (0 : ℝ) ≤ (R : ℝ) ^ finrank ℚ K := by positivity
  have hD0 : 0 < D₁ := by linarith
  have hV0 : 0 < V := by linarith
  have hsub : idealsNormLe K (Cs * (R : ℝ) ^ finrank ℚ K / D₁) ⊆
      idealsNormLe K (Cs' * (R : ℝ) ^ finrank ℚ K / D₁) :=
    idealsNormLe_mono (div_nonneg (mul_nonneg hCs0 hRn0) hD0.le)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle hRn0) hD0.le)
  have hT1 : ∑ 𝔣 ∈ idealsNormLe K (Cs * (R : ℝ) ^ finrank ℚ K / D₁), T 𝔣 ≤ Ttot :=
    le_trans (sum_le_sum_of_subset_of_nonneg hsub fun 𝔣 _ _ => hT0 𝔣) hTtot
  have hTtot0 : 0 ≤ Ttot := le_trans (sum_nonneg fun 𝔣 _ => hT0 𝔣) hT1
  have h2 := H R hR D₁ hD₁ hD₁R V hV N'
    (le_trans (mul_le_mul_of_nonneg_right hle (by linarith)) hN') M hM E hE A B a₀ b₀ ha₀ hb₀
    hA hB S hS θ T hT0 hT Ttot hT1
  refine h2.trans ?_
  have hl0 : 0 ≤ Real.log R := Real.log_nonneg hRr
  have hW : 0 ≤ (1 + Real.log R) ^ (2 + 2 * NumberField.Units.rank K) * a₀ * b₀ *
      (R : ℝ) ^ finrank ℚ K * ((R : ℝ) ^ finrank ℚ K / V + Ttot) := by positivity
  calc Cs * (1 + Real.log R) ^ (2 + 2 * NumberField.Units.rank K) * a₀ * b₀ *
        (R : ℝ) ^ finrank ℚ K * ((R : ℝ) ^ finrank ℚ K / V + Ttot)
      = Cs * ((1 + Real.log R) ^ (2 + 2 * NumberField.Units.rank K) * a₀ * b₀ *
        (R : ℝ) ^ finrank ℚ K * ((R : ℝ) ^ finrank ℚ K / V + Ttot)) := by ring
    _ ≤ Cs' * ((1 + Real.log R) ^ (2 + 2 * NumberField.Units.rank K) * a₀ * b₀ *
        (R : ℝ) ^ finrank ℚ K * ((R : ℝ) ^ finrank ℚ K / V + Ttot)) :=
        mul_le_mul_of_nonneg_right hle hW
    _ = _ := by ring

theorem exists_sideBound {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) {C₆ : ℝ}
    (hC₆ : 1 ≤ C₆)
    (hnormβ : ∀ R : ℤ, 0 ≤ R → ∀ v ∈ (boxZ R : Finset (ι → ℤ)),
      (Ideal.absNorm (Ideal.span {pt β v}) : ℝ) ≤ C₆ * (R : ℝ) ^ finrank ℚ K)
    {b : Ideal (𝓞 K)} (hb : b ≠ ⊥)
    (hcg : ∃ (c : Ideal (𝓞 K)) (g : 𝓞 K), c ≠ ⊥ ∧ g ≠ 0 ∧ b * c = Ideal.span {g} * a) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ SideBound β b C₆ Cs := by
  obtain ⟨c, g, hc, hg0, hbc⟩ := hcg
  let γ := Ideal.selfBasis (RingOfIntegers.basis K) b hb
  let δ := Ideal.selfBasis (RingOfIntegers.basis K) c hc
  obtain ⟨m, hm⟩ := exists_mulDivCoord hg0 hbc.le γ δ β
  have hκ : Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) = finrank ℚ K := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank]
  exact typeII_side_sq_le hg0 ha hbc hb hc γ δ β m hm hκ hC₆ hnormβ

lemma exists_uniform_const {α : Type*} (s : Finset α) (Pr : α → ℝ → Prop)
    (hmono : ∀ b C C', 1 ≤ C → C ≤ C' → Pr b C → Pr b C')
    (h : ∀ b ∈ s, ∃ C, 1 ≤ C ∧ Pr b C) : ∃ C, 1 ≤ C ∧ ∀ b ∈ s, Pr b C := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, le_rfl, fun b hb => by simp at hb⟩
  | insert x s hx ih =>
    obtain ⟨C₁, h1, hC₁⟩ := ih (fun b hb => h b (mem_insert_of_mem hb))
    obtain ⟨C₂, h2, hC₂⟩ := h x (mem_insert_self x s)
    refine ⟨max C₁ C₂, le_max_of_le_left h1, fun b hb => ?_⟩
    rcases mem_insert.mp hb with rfl | hb'
    · exact hmono _ _ _ h2 (le_max_right _ _) hC₂
    · exact hmono _ _ _ h1 (le_max_left _ _) (hC₁ b hb')

/-! ## Second moments -/

lemma moment_le {f : Ideal (𝓞 K) → ℝ} {C : ℝ}
    (hf : ∀ X : ℝ, 1 ≤ X → ∑ 𝔪 ∈ idealsNormLe K X, f 𝔪 ^ 2 ≤ C * X * (1 + Real.log X) ^ 3)
    {Z : ℝ} (hZ : 1 ≤ Z) (M : Finset (Ideal (𝓞 K)))
    (hM : ∀ 𝔪 ∈ M, 𝔪 ≠ ⊥ ∧ (Ideal.absNorm 𝔪 : ℝ) ≤ Z)
    (A : Ideal (𝓞 K) → ℂ) (hA : ∀ 𝔪 ∈ M, ‖A 𝔪‖ ≤ f 𝔪) :
    ∑ 𝔪 ∈ M, ‖A 𝔪‖ ^ 2 ≤ C * Z * (1 + Real.log Z) ^ 3 := by
  calc ∑ 𝔪 ∈ M, ‖A 𝔪‖ ^ 2 ≤ ∑ 𝔪 ∈ M, f 𝔪 ^ 2 :=
        sum_le_sum fun 𝔪 h𝔪 => pow_le_pow_left₀ (norm_nonneg _) (hA 𝔪 h𝔪) 2
    _ ≤ ∑ 𝔪 ∈ idealsNormLe K Z, f 𝔪 ^ 2 :=
        sum_le_sum_of_subset_of_nonneg
          (fun 𝔪 h𝔪 => (mem_idealsNormLe (by linarith)).mpr (hM 𝔪 h𝔪))
          fun _ _ _ => sq_nonneg _
    _ ≤ _ := hf Z hZ

lemma moment_filter {f : Ideal (𝓞 K) → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ X : ℝ, 1 ≤ X → ∑ 𝔪 ∈ idealsNormLe K X, f 𝔪 ^ 2 ≤ C * X * (1 + Real.log X) ^ 3)
    {Z : ℝ} (hZ : 1 ≤ Z) (M : Finset (Ideal (𝓞 K)))
    (hM : ∀ 𝔪 ∈ M, 𝔪 ≠ ⊥ ∧ (Ideal.absNorm 𝔪 : ℝ) ≤ Z)
    (A : Ideal (𝓞 K) → ℂ) (hA : ∀ 𝔪 ∈ M, ‖A 𝔪‖ ≤ f 𝔪) {Y : ℝ} (hY : 1 ≤ Y) :
    ∑ 𝔪 ∈ M.filter (fun 𝔪 => (Ideal.absNorm 𝔪 : ℝ) ≤ Y), ‖A 𝔪‖ ^ 2 ≤
      C * (1 + Real.log Z) ^ 3 * Y := by
  have hX : 1 ≤ min Y Z := le_min hY hZ
  have h1 := moment_le hf hX (M.filter (fun 𝔪 => (Ideal.absNorm 𝔪 : ℝ) ≤ Y))
    (fun 𝔪 h𝔪 => ⟨(hM 𝔪 (mem_filter.mp h𝔪).1).1,
      le_min (mem_filter.mp h𝔪).2 (hM 𝔪 (mem_filter.mp h𝔪).1).2⟩) A
    (fun 𝔪 h𝔪 => hA 𝔪 (mem_filter.mp h𝔪).1)
  refine h1.trans ?_
  have hl0 : 0 ≤ Real.log (min Y Z) := Real.log_nonneg hX
  have hl1 : Real.log (min Y Z) ≤ Real.log Z :=
    Real.log_le_log (by linarith) (min_le_right _ _)
  have h2 : (1 + Real.log (min Y Z)) ^ 3 ≤ (1 + Real.log Z) ^ 3 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 3
  have h3 : C * min Y Z ≤ C * Y := mul_le_mul_of_nonneg_left (min_le_left _ _) hC
  calc C * min Y Z * (1 + Real.log (min Y Z)) ^ 3 ≤ C * Y * (1 + Real.log Z) ^ 3 :=
        mul_le_mul h3 h2 (by positivity) (by nlinarith)
    _ = _ := by ring

lemma log_sq_le_cube {l : ℝ} (hl : 0 ≤ l) : l ^ 2 ≤ (1 + l) ^ 3 := by
  nlinarith [pow_nonneg hl 3, pow_nonneg hl 2]

/-! ## The inner sum -/

lemma absNorm_mul_le_of_inner {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) {C : ℝ}
    (hnorm : ∀ R : ℤ, 0 ≤ R → ∀ v ∈ (boxZ R : Finset (ι → ℤ)),
      (Ideal.absNorm (Ideal.span {pt β v}) : ℝ) ≤ C * (R : ℝ) ^ finrank ℚ K)
    (S : Set (ι → ℝ)) {R : ℤ} (hR : 0 ≤ R) {𝔪 𝔢 : Ideal (𝓞 K)} {v : ι → ℤ}
    (hv : v ∈ (latticeIn S R).filter (fun v => Ideal.span {pt β v} = a * 𝔪 * 𝔢)) :
    (Ideal.absNorm 𝔪 : ℝ) * (Ideal.absNorm 𝔢 : ℝ) ≤ C * (R : ℝ) ^ finrank ℚ K := by
  obtain ⟨hvl, hvs⟩ := mem_filter.mp hv
  calc (Ideal.absNorm 𝔪 : ℝ) * (Ideal.absNorm 𝔢 : ℝ)
      ≤ (Ideal.absNorm a : ℝ) * ((Ideal.absNorm 𝔪 : ℝ) * (Ideal.absNorm 𝔢 : ℝ)) :=
        le_mul_of_one_le_left (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (one_le_absNorm ha)
    _ = (Ideal.absNorm (a * 𝔪 * 𝔢) : ℝ) := by
        rw [map_mul, map_mul]; push_cast; ring
    _ = (Ideal.absNorm (Ideal.span {pt β v}) : ℝ) := by rw [hvs]
    _ ≤ C * (R : ℝ) ^ finrank ℚ K := hnorm R hR v (mem_boxZ.mpr (mem_latticeIn.mp hvl).1)

lemma inner_eq_zero_of_big {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) {C : ℝ}
    (hnorm : ∀ R : ℤ, 0 ≤ R → ∀ v ∈ (boxZ R : Finset (ι → ℤ)),
      (Ideal.absNorm (Ideal.span {pt β v}) : ℝ) ≤ C * (R : ℝ) ^ finrank ℚ K)
    (S : Set (ι → ℝ)) {R : ℤ} (hR : 0 ≤ R) (θ : ι → ℝ) {𝔪 𝔢 : Ideal (𝓞 K)}
    (h : C * (R : ℝ) ^ finrank ℚ K < (Ideal.absNorm 𝔪 : ℝ) * (Ideal.absNorm 𝔢 : ℝ)) :
    ∑ v ∈ (latticeIn S R).filter (fun v => Ideal.span {pt β v} = a * 𝔪 * 𝔢), eK (ph θ v) = 0 :=
  sum_eq_zero fun v hv => absurd (absNorm_mul_le_of_inner ha β hnorm S hR hv) (not_le.mpr h)

lemma sum_sum_add {α γ : Type*} (s : Finset α) (t : Finset γ) (x : α → ℝ) (y : γ → ℝ) :
    ∑ i ∈ s, ∑ j ∈ t, (x i + y j) = t.card * ∑ i ∈ s, x i + s.card * ∑ j ∈ t, y j := by
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, mul_sum]

/-! ## All classes, one orientation -/

theorem typeII_classes_le {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) {C₆ Cs : ℝ}
    (s : Finset (Ideal (𝓞 K)))
    (hcover : ∀ 𝔪 : Ideal (𝓞 K), 𝔪 ≠ ⊥ → ∃ b ∈ s, Submodule.IsPrincipal (𝔪 * b))
    (hSide : ∀ b ∈ s, SideBound β b C₆ Cs)
    {R : ℤ} (hR : 1 ≤ R) {D₁ : ℝ} (hD₁ : 1 ≤ D₁) (hD₁R : D₁ ≤ (R : ℝ) ^ finrank ℚ K)
    {V : ℝ} (hV : 1 ≤ V) {N' : ℤ} (hN' : Cs * R ≤ (N' : ℝ))
    (M : Finset (Ideal (𝓞 K)))
    (hM : ∀ 𝔪 ∈ M, 𝔪 ≠ ⊥ ∧ D₁ ≤ (Ideal.absNorm 𝔪 : ℝ) ∧
      (Ideal.absNorm 𝔪 : ℝ) ≤ C₆ * (R : ℝ) ^ finrank ℚ K)
    (E : Finset (Ideal (𝓞 K))) (hE : ∀ 𝔢 ∈ E, 𝔢 ≠ ⊥ ∧ V ≤ (Ideal.absNorm 𝔢 : ℝ))
    (A B : Ideal (𝓞 K) → ℂ) {a₀ b₀ : ℝ} (ha₀ : 0 ≤ a₀) (hb₀ : 0 ≤ b₀)
    (hA : ∀ P : ℝ, 1 ≤ P →
      ∑ 𝔪 ∈ M.filter (fun 𝔪 => (Ideal.absNorm 𝔪 : ℝ) ≤ 2 * P), ‖A 𝔪‖ ^ 2 ≤ a₀ * P)
    (hB : ∀ Y : ℝ, 1 ≤ Y →
      ∑ 𝔢 ∈ E.filter (fun 𝔢 => (Ideal.absNorm 𝔢 : ℝ) ≤ Y), ‖B 𝔢‖ ^ 2 ≤ b₀ * Y)
    {S : Set (ι → ℝ)} (hS : Convex ℝ S) (θ : ι → ℝ) (T : Ideal (𝓞 K) → ℝ)
    (hT0 : ∀ 𝔣, 0 ≤ T 𝔣)
    (hT : ∀ 𝔣 : Ideal (𝓞 K), 𝔣 ≠ ⊥ → ∀ S'' : Set (ι → ℝ), Convex ℝ S'' →
      ‖∑ v ∈ (latticeIn S'' N').filter (fun v => pt β v ∈ 𝔣 * a), eK (ph θ v)‖ ≤ T 𝔣)
    {Ttot : ℝ} (hTtot : ∑ 𝔣 ∈ idealsNormLe K (Cs * (R : ℝ) ^ finrank ℚ K / D₁), T 𝔣 ≤ Ttot)
    {Bd : ℝ} (hBd : 0 ≤ Bd)
    (hBd2 : Cs * (1 + Real.log R) ^ (2 + 2 * NumberField.Units.rank K) * a₀ * b₀ *
      (R : ℝ) ^ finrank ℚ K * ((R : ℝ) ^ finrank ℚ K / V + Ttot) ≤ Bd ^ 2) :
    ‖∑ 𝔪 ∈ M, ∑ 𝔢 ∈ E, A 𝔪 * B 𝔢 *
        ∑ v ∈ (latticeIn S R).filter (fun v => Ideal.span {pt β v} = a * 𝔪 * 𝔢),
          eK (ph θ v)‖ ≤ s.card * Bd := by
  have hex : ∀ 𝔪 : Ideal (𝓞 K), ∃ b, 𝔪 ∈ M → (b ∈ s ∧ Submodule.IsPrincipal (𝔪 * b)) := by
    intro 𝔪
    by_cases h𝔪 : 𝔪 ∈ M
    · obtain ⟨b, hb, hp⟩ := hcover 𝔪 (hM 𝔪 h𝔪).1
      exact ⟨b, fun _ => ⟨hb, hp⟩⟩
    · exact ⟨⊥, fun h' => absurd h' h𝔪⟩
  choose cls hcls using hex
  rw [← sum_fiberwise_of_maps_to (g := cls) (t := s) (fun 𝔪 h => (hcls 𝔪 h).1)]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ b ∈ s, ‖∑ 𝔪 ∈ M.filter (fun 𝔪 => cls 𝔪 = b), ∑ 𝔢 ∈ E, A 𝔪 * B 𝔢 *
          ∑ v ∈ (latticeIn S R).filter (fun v => Ideal.span {pt β v} = a * 𝔪 * 𝔢),
            eK (ph θ v)‖ ≤ ∑ b ∈ s, Bd := by
        refine sum_le_sum fun b hb => ?_
        have h2 := hSide b hb R hR D₁ hD₁ hD₁R V hV N' hN' (M.filter (fun 𝔪 => cls 𝔪 = b))
          (fun 𝔪 h𝔪 => by
            obtain ⟨h1, h2⟩ := mem_filter.mp h𝔪
            refine ⟨(hM 𝔪 h1).1, (hM 𝔪 h1).2.1, (hM 𝔪 h1).2.2, ?_⟩
            rw [← h2]; exact (hcls 𝔪 h1).2)
          E hE A B a₀ b₀ ha₀ hb₀
          (fun P hP => le_trans (sum_le_sum_of_subset_of_nonneg
            (filter_subset_filter _ (filter_subset _ _)) fun _ _ _ => by positivity) (hA P hP))
          hB S hS θ T hT0 hT Ttot hTtot
        exact (pow_le_pow_iff_left₀ (norm_nonneg _) hBd two_ne_zero).mp (h2.trans hBd2)
    _ = s.card * Bd := by rw [sum_const, nsmul_eq_mul]

lemma bd_bridge {Cs Ct c Lr mm W1 W2 Bd2 : ℝ} {k : ℕ} (hCs : 0 ≤ Cs) (hLr : 0 ≤ Lr)
    (hmm0 : 0 ≤ mm) (hmm : mm ≤ c * Lr ^ 6) (hW1 : 0 ≤ W1) (hW : W1 ≤ W2)
    (hCt : Cs * (2 * c) ≤ Ct) (h : Ct * Lr ^ (8 + k) * W2 ≤ Bd2) :
    Cs * Lr ^ (2 + k) * 2 * mm * W1 ≤ Bd2 := by
  have h0 : 0 ≤ Cs * Lr ^ (2 + k) * 2 := by positivity
  have h1 : Cs * Lr ^ (2 + k) * 2 * mm * W1 ≤ Cs * Lr ^ (2 + k) * 2 * (c * Lr ^ 6) * W2 :=
    mul_le_mul (mul_le_mul_of_nonneg_left hmm h0) hW hW1
      (mul_nonneg h0 (hmm0.trans hmm))
  have h2 : Cs * Lr ^ (2 + k) * 2 * (c * Lr ^ 6) * W2 = Cs * (2 * c) * (Lr ^ (8 + k) * W2) := by
    ring
  have h3 : Cs * (2 * c) * (Lr ^ (8 + k) * W2) ≤ Ct * (Lr ^ (8 + k) * W2) :=
    mul_le_mul_of_nonneg_right hCt (mul_nonneg (pow_nonneg hLr _) (hW1.trans hW))
  calc _ ≤ _ := h1
    _ = _ := h2
    _ ≤ _ := h3
    _ = Ct * Lr ^ (8 + k) * W2 := by ring
    _ ≤ _ := h

lemma lin_aux {x c n l : ℝ} (hc : 0 ≤ c) (hn : 0 ≤ n) (hl : 0 ≤ l) (hx : x ≤ c + n * l) :
    1 + x ≤ (1 + c + n) * (1 + l) := by
  nlinarith [mul_nonneg hc hl]

lemma ab_le (x y : ℝ) : x * y ≤ (x ^ 2 + y ^ 2) / 2 := by nlinarith [sq_nonneg (x - y)]

/-! ## The total -/

lemma reassoc_bd (Cs L a b R W : ℝ) (k : ℕ) :
    Cs * L ^ (2 + k) * (2 * a) * b * R * W = Cs * L ^ (2 + k) * 2 * (a * b) * (R * W) := by
  ring

lemma reassoc_bd' (Cs L a b R W : ℝ) (k : ℕ) :
    Cs * L ^ (2 + k) * (2 * b) * a * R * W = Cs * L ^ (2 + k) * 2 * (a * b) * (R * W) := by
  ring

set_option maxHeartbeats 1600000 in
/-- **The Type II bilinear sum, non-asymptotic form.** -/
theorem typeII_total_le {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (β : Basis ι ℤ a) :
    ∃ Ct : ℝ, 1 ≤ Ct ∧ ∀ R : ℤ, 1 ≤ R → ∀ D₁ : ℝ, 1 ≤ D₁ → D₁ ≤ (R : ℝ) ^ finrank ℚ K →
      ∀ U V : ℝ, 1 ≤ U → 1 ≤ V → ∀ N' : ℤ, Ct * R ≤ (N' : ℝ) →
      ∀ M : Finset (Ideal (𝓞 K)), (∀ 𝔪 ∈ M, 𝔪 ≠ ⊥ ∧ U ≤ (Ideal.absNorm 𝔪 : ℝ)) →
      ∀ E : Finset (Ideal (𝓞 K)), (∀ 𝔢 ∈ E, 𝔢 ≠ ⊥ ∧ V ≤ (Ideal.absNorm 𝔢 : ℝ)) →
      ∀ A B : Ideal (𝓞 K) → ℂ, (∀ 𝔪 ∈ M, ‖A 𝔪‖ ≤ tauK 𝔪) →
        (∀ 𝔢 ∈ E, ‖B 𝔢‖ ≤ vonMangoldtK 𝔢) →
      ∀ S : Set (ι → ℝ), Convex ℝ S → ∀ (θ : ι → ℝ) (T : Ideal (𝓞 K) → ℝ), (∀ 𝔣, 0 ≤ T 𝔣) →
        (∀ 𝔣 : Ideal (𝓞 K), 𝔣 ≠ ⊥ → ∀ S'' : Set (ι → ℝ), Convex ℝ S'' →
          ‖∑ v ∈ (latticeIn S'' N').filter (fun v => pt β v ∈ 𝔣 * a), eK (ph θ v)‖ ≤ T 𝔣) →
      ∀ Ttot : ℝ,
        ∑ 𝔣 ∈ idealsNormLe K (Ct * (R : ℝ) ^ finrank ℚ K / D₁), T 𝔣 ≤ Ttot →
      ∀ Bd : ℝ, 0 ≤ Bd →
        Ct * (1 + Real.log R) ^ (8 + 2 * NumberField.Units.rank K) * (R : ℝ) ^ finrank ℚ K *
          ((R : ℝ) ^ finrank ℚ K / V + (R : ℝ) ^ finrank ℚ K / U + Ttot) ≤ Bd ^ 2 →
        ‖∑ 𝔪 ∈ M, ∑ 𝔢 ∈ E, A 𝔪 * B 𝔢 *
            ∑ v ∈ (latticeIn S R).filter (fun v => Ideal.span {pt β v} = a * 𝔪 * 𝔢),
              eK (ph θ v)‖ ≤
          Ct * Bd + Ct * (1 + Real.log R) ^ (NumberField.Units.rank K + 4) * D₁ ^ 2 := by
  obtain ⟨C₆, hC₆, hnormβ⟩ := exists_absNorm_pt_le β
  obtain ⟨s, hs, hcover⟩ := exists_class_data ha
  obtain ⟨Cs, hCs1, hSide⟩ := exists_uniform_const s (fun b C => SideBound β b C₆ C)
    (fun b C C' h1 hle H => SideBound.mono h1 hle H)
    (fun b hb => exists_sideBound ha β hC₆ hnormβ (hs b hb).1 (hs b hb).2)
  obtain ⟨Cτ, hCτ, hτ⟩ := exists_sum_tauK_sq_le K
  obtain ⟨CΛ, hCΛ, hΛ0⟩ := exists_sum_vonMangoldtK_sq_le K
  have hΛ : ∀ X : ℝ, 1 ≤ X →
      ∑ 𝔢 ∈ idealsNormLe K X, vonMangoldtK 𝔢 ^ 2 ≤ CΛ * X * (1 + Real.log X) ^ 3 := by
    intro X hX
    refine (hΛ0 X hX).trans ?_
    exact mul_le_mul_of_nonneg_left (log_sq_le_cube (Real.log_nonneg hX)) (by positivity)
  obtain ⟨Cc, hCc, hcard⟩ := exists_card_idealsNormLe_le K
  obtain ⟨Cf, Cf', hCf, hCf', hfib⟩ := exists_typeII_fibre β
  have hlC₆ : 0 ≤ Real.log C₆ := Real.log_nonneg hC₆
  set w : ℝ := (Nat.card (NumberField.Units.torsion K) : ℝ) with hw
  clear_value w
  have hw0 : 0 ≤ w := by rw [hw]; positivity
  set cZ : ℝ := 1 + Real.log C₆ + (finrank ℚ K : ℝ) with hcZ
  clear_value cZ
  have hnn : (0 : ℝ) ≤ (finrank ℚ K : ℝ) := Nat.cast_nonneg _
  have hcZ1 : 1 ≤ cZ := by rw [hcZ]; linarith
  have hlf : 0 ≤ Real.log (2 * Cf') := Real.log_nonneg (by linarith)
  set cW : ℝ := w * (2 * Cf * Real.log (2 * Cf') + 2 * Cf + 1) ^ NumberField.Units.rank K
    with hcW
  clear_value cW
  have hcW0 : 0 ≤ cW := by rw [hcW]; positivity
  set c₁ : ℝ := Cs * (2 * (Cτ * CΛ * cZ ^ 6)) with hc₁
  clear_value c₁
  have hc₁0 : 0 ≤ c₁ := by rw [hc₁]; positivity
  set c₃ : ℝ := cW * Cc * (Cτ + CΛ) * cZ ^ 3 with hc₃
  clear_value c₃
  have hc₃0 : 0 ≤ c₃ := by rw [hc₃]; positivity
  set Ct : ℝ := 1 + Cs + c₁ + c₃ + 2 * (s.card : ℝ) with hCt
  clear_value Ct
  have hsc : (0 : ℝ) ≤ (s.card : ℝ) := Nat.cast_nonneg _
  have hCt1 : 1 ≤ Ct := by rw [hCt]; linarith
  have hCtCs : Cs ≤ Ct := by rw [hCt]; linarith
  have hCtc₁ : c₁ ≤ Ct := by rw [hCt]; linarith
  have hCtc₃ : c₃ ≤ Ct := by rw [hCt]; linarith
  have hCts : 2 * (s.card : ℝ) ≤ Ct := by rw [hCt]; linarith
  refine ⟨Ct, hCt1, ?_⟩
  intro R hR D₁ hD₁ hD₁R U V hU hV N' hN' M hM E hE A B hA hB S hS θ T hT0 hT Ttot hTtot Bd hBd
    hBd2
  have hR0 : 0 ≤ R := by omega
  have hRr : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hl0 : 0 ≤ Real.log R := Real.log_nonneg hRr
  set Rn : ℝ := (R : ℝ) ^ finrank ℚ K with hRn
  have hRn1 : 1 ≤ Rn := one_le_pow₀ hRr
  set Lr : ℝ := 1 + Real.log R with hLr
  clear_value Lr
  have hLr1 : 1 ≤ Lr := by rw [hLr]; linarith
  set Z : ℝ := C₆ * Rn with hZ
  have hZ1 : 1 ≤ Z := one_le_mul_of_one_le_of_one_le hC₆ hRn1
  have hD0 : 0 < D₁ := by linarith
  have hU0 : 0 < U := by linarith
  have hV0 : 0 < V := by linarith
  have hlogZ : 1 + Real.log Z ≤ cZ * Lr := by
    rw [hZ, Real.log_mul (by linarith) (by linarith), hRn, Real.log_pow, hcZ, hLr]
    exact lin_aux hlC₆ hnn hl0 le_rfl
  have hlogZ0 : 0 ≤ 1 + Real.log Z := by have := Real.log_nonneg hZ1; linarith
  set mτ : ℝ := Cτ * (1 + Real.log Z) ^ 3 with hmτ
  set mΛ : ℝ := CΛ * (1 + Real.log Z) ^ 3 with hmΛ
  clear_value mτ mΛ
  have hmτ0 : 0 ≤ mτ := by rw [hmτ]; positivity
  have hmΛ0 : 0 ≤ mΛ := by rw [hmΛ]; positivity
  have hmm : mτ * mΛ ≤ Cτ * CΛ * cZ ^ 6 * Lr ^ 6 := by
    have h1 : (1 + Real.log Z) ^ 6 ≤ (cZ * Lr) ^ 6 := pow_le_pow_left₀ hlogZ0 hlogZ 6
    have h2 : mτ * mΛ = Cτ * CΛ * (1 + Real.log Z) ^ 6 := by rw [hmτ, hmΛ]; ring
    rw [h2]
    calc Cτ * CΛ * (1 + Real.log Z) ^ 6 ≤ Cτ * CΛ * (cZ * Lr) ^ 6 :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  have hTsub : ∑ 𝔣 ∈ idealsNormLe K (Cs * Rn / D₁), T 𝔣 ≤ Ttot := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (idealsNormLe_mono (by positivity) ?_)
      fun 𝔣 _ _ => hT0 𝔣) hTtot
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCtCs (by positivity)) hD0.le
  have hTtot0 : 0 ≤ Ttot := le_trans (sum_nonneg fun 𝔣 _ => hT0 𝔣) hTtot
  have hN's : Cs * R ≤ (N' : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right hCtCs (by linarith)) hN'
  have hBd2' : Ct * Lr ^ (8 + 2 * NumberField.Units.rank K) * (Rn * (Rn / V + Rn / U + Ttot)) ≤
      Bd ^ 2 := by
    calc _ = Ct * Lr ^ (8 + 2 * NumberField.Units.rank K) * Rn * (Rn / V + Rn / U + Ttot) := by
          ring
      _ ≤ _ := hBd2
  set I : Ideal (𝓞 K) → Ideal (𝓞 K) → ℂ := fun 𝔪 𝔢 =>
    ∑ v ∈ (latticeIn S R).filter (fun v => Ideal.span {pt β v} = a * 𝔪 * 𝔢), eK (ph θ v) with hI
  set term : Ideal (𝓞 K) → Ideal (𝓞 K) → ℂ := fun 𝔪 𝔢 => A 𝔪 * B 𝔢 * I 𝔪 𝔢 with hterm
  show ‖∑ 𝔪 ∈ M, ∑ 𝔢 ∈ E, term 𝔪 𝔢‖ ≤ _
  -- cut both variables to norm ≤ Z
  have hzero : ∀ 𝔪 𝔢 : Ideal (𝓞 K), 𝔪 ≠ ⊥ → 𝔢 ≠ ⊥ →
      ¬ ((Ideal.absNorm 𝔪 : ℝ) ≤ Z ∧ (Ideal.absNorm 𝔢 : ℝ) ≤ Z) → term 𝔪 𝔢 = 0 := by
    intro 𝔪 𝔢 h𝔪 h𝔢 hnot
    have h1 := one_le_absNorm h𝔪
    have h2 := one_le_absNorm h𝔢
    have hbig : C₆ * (R : ℝ) ^ finrank ℚ K <
        (Ideal.absNorm 𝔪 : ℝ) * (Ideal.absNorm 𝔢 : ℝ) := by
      by_contra hcon
      replace hcon := not_lt.mp hcon
      apply hnot
      constructor
      · calc (Ideal.absNorm 𝔪 : ℝ) ≤ (Ideal.absNorm 𝔪 : ℝ) * (Ideal.absNorm 𝔢 : ℝ) :=
              le_mul_of_one_le_right (by linarith) h2
          _ ≤ Z := hcon
      · calc (Ideal.absNorm 𝔢 : ℝ) ≤ (Ideal.absNorm 𝔪 : ℝ) * (Ideal.absNorm 𝔢 : ℝ) :=
              le_mul_of_one_le_left (by linarith) h1
          _ ≤ Z := hcon
    show A 𝔪 * B 𝔢 * I 𝔪 𝔢 = 0
    have : I 𝔪 𝔢 = 0 := inner_eq_zero_of_big ha β hnormβ S hR0 θ hbig
    rw [this, mul_zero]
  set M0 : Finset (Ideal (𝓞 K)) := M.filter (fun 𝔪 => (Ideal.absNorm 𝔪 : ℝ) ≤ Z) with hM0
  set E0 : Finset (Ideal (𝓞 K)) := E.filter (fun 𝔢 => (Ideal.absNorm 𝔢 : ℝ) ≤ Z) with hE0
  have hcut : ∑ 𝔪 ∈ M, ∑ 𝔢 ∈ E, term 𝔪 𝔢 = ∑ 𝔪 ∈ M0, ∑ 𝔢 ∈ E0, term 𝔪 𝔢 := by
    have h1 : ∀ 𝔪 ∈ M, ∑ 𝔢 ∈ E, term 𝔪 𝔢 = ∑ 𝔢 ∈ E0, term 𝔪 𝔢 := by
      intro 𝔪 h𝔪
      symm
      refine sum_subset (filter_subset _ _) fun 𝔢 h𝔢 hnot => ?_
      exact hzero 𝔪 𝔢 (hM 𝔪 h𝔪).1 (hE 𝔢 h𝔢).1 fun hh => hnot (mem_filter.mpr ⟨h𝔢, hh.2⟩)
    rw [sum_congr rfl h1]
    symm
    refine sum_subset (filter_subset _ _) fun 𝔪 h𝔪 hnot => ?_
    refine sum_eq_zero fun 𝔢 h𝔢 => ?_
    exact hzero 𝔪 𝔢 (hM 𝔪 h𝔪).1 (hE 𝔢 (mem_filter.mp h𝔢).1).1
      fun hh => hnot (mem_filter.mpr ⟨h𝔪, hh.1⟩)
  set Mb : Finset (Ideal (𝓞 K)) := M0.filter (fun 𝔪 => D₁ ≤ (Ideal.absNorm 𝔪 : ℝ)) with hMb
  set Ms : Finset (Ideal (𝓞 K)) := M0.filter (fun 𝔪 => ¬ D₁ ≤ (Ideal.absNorm 𝔪 : ℝ)) with hMs
  set Eb : Finset (Ideal (𝓞 K)) := E0.filter (fun 𝔢 => D₁ ≤ (Ideal.absNorm 𝔢 : ℝ)) with hEb
  set Es : Finset (Ideal (𝓞 K)) := E0.filter (fun 𝔢 => ¬ D₁ ≤ (Ideal.absNorm 𝔢 : ℝ)) with hEs
  have hsplit : ∑ 𝔪 ∈ M0, ∑ 𝔢 ∈ E0, term 𝔪 𝔢 =
      ∑ 𝔪 ∈ Mb, ∑ 𝔢 ∈ E0, term 𝔪 𝔢 + (∑ 𝔪 ∈ Ms, ∑ 𝔢 ∈ Eb, term 𝔪 𝔢 +
        ∑ 𝔪 ∈ Ms, ∑ 𝔢 ∈ Es, term 𝔪 𝔢) := by
    rw [← sum_add_distrib,
      ← sum_filter_add_sum_filter_not M0 (fun 𝔪 => D₁ ≤ (Ideal.absNorm 𝔪 : ℝ))]
    congr 1
    refine sum_congr rfl fun 𝔪 _ => ?_
    exact (sum_filter_add_sum_filter_not E0 (fun 𝔢 => D₁ ≤ (Ideal.absNorm 𝔢 : ℝ)) _).symm
  -- membership facts
  have hM0mem : ∀ 𝔪 ∈ M0, 𝔪 ≠ ⊥ ∧ U ≤ (Ideal.absNorm 𝔪 : ℝ) ∧ (Ideal.absNorm 𝔪 : ℝ) ≤ Z ∧
      ‖A 𝔪‖ ≤ tauK 𝔪 := fun 𝔪 h =>
    ⟨(hM 𝔪 (mem_filter.mp h).1).1, (hM 𝔪 (mem_filter.mp h).1).2, (mem_filter.mp h).2,
      hA 𝔪 (mem_filter.mp h).1⟩
  have hE0mem : ∀ 𝔢 ∈ E0, 𝔢 ≠ ⊥ ∧ V ≤ (Ideal.absNorm 𝔢 : ℝ) ∧ (Ideal.absNorm 𝔢 : ℝ) ≤ Z ∧
      ‖B 𝔢‖ ≤ vonMangoldtK 𝔢 := fun 𝔢 h =>
    ⟨(hE 𝔢 (mem_filter.mp h).1).1, (hE 𝔢 (mem_filter.mp h).1).2, (mem_filter.mp h).2,
      hB 𝔢 (mem_filter.mp h).1⟩
  have hW1 : 0 ≤ Rn * (Rn / V + Ttot) := by positivity
  have hW2 : 0 ≤ Rn * (Rn / U + Ttot) := by positivity
  have hRU : 0 ≤ Rn / U := by positivity
  have hRV : 0 ≤ Rn / V := by positivity
  -- part 1
  have hP1 : ‖∑ 𝔪 ∈ Mb, ∑ 𝔢 ∈ E0, term 𝔪 𝔢‖ ≤ s.card * Bd := by
    refine typeII_classes_le β s hcover hSide hR hD₁ hD₁R hV hN's Mb
      (fun 𝔪 h => ⟨(hM0mem 𝔪 (mem_filter.mp h).1).1, (mem_filter.mp h).2,
        (hM0mem 𝔪 (mem_filter.mp h).1).2.2.1⟩)
      E0 (fun 𝔢 h => ⟨(hE0mem 𝔢 h).1, (hE0mem 𝔢 h).2.1⟩) A B
      (a₀ := 2 * mτ) (b₀ := mΛ) (by positivity) hmΛ0 ?_ ?_ hS θ T hT0 hT hTsub hBd ?_
    · intro P hP
      have := moment_filter hCτ.le hτ hZ1 Mb
        (fun 𝔪 h => ⟨(hM0mem 𝔪 (mem_filter.mp h).1).1, (hM0mem 𝔪 (mem_filter.mp h).1).2.2.1⟩)
        A (fun 𝔪 h => (hM0mem 𝔪 (mem_filter.mp h).1).2.2.2) (Y := 2 * P) (by linarith)
      calc _ ≤ _ := this
        _ = 2 * mτ * P := by rw [hmτ]; ring
    · intro Y hY
      rw [hmΛ]; exact moment_filter hCΛ.le hΛ hZ1 E0
        (fun 𝔢 h => ⟨(hE0mem 𝔢 h).1, (hE0mem 𝔢 h).2.2.1⟩)
        B (fun 𝔢 h => (hE0mem 𝔢 h).2.2.2) hY
    · have := bd_bridge (k := 2 * NumberField.Units.rank K) (by linarith : (0 : ℝ) ≤ Cs)
        (by linarith : (0 : ℝ) ≤ Lr) (mul_nonneg hmτ0 hmΛ0) hmm hW1
        (mul_le_mul_of_nonneg_left (by linarith) (by linarith) :
          Rn * (Rn / V + Ttot) ≤ Rn * (Rn / V + Rn / U + Ttot))
        (by rw [← hc₁]; exact hCtc₁) hBd2'
      calc _ = Cs * Lr ^ (2 + 2 * NumberField.Units.rank K) * 2 * (mτ * mΛ) *
            (Rn * (Rn / V + Ttot)) := by rw [hLr]; exact reassoc_bd _ _ _ _ _ _ _
        _ ≤ _ := this
  -- part 2
  have hP2 : ‖∑ 𝔪 ∈ Ms, ∑ 𝔢 ∈ Eb, term 𝔪 𝔢‖ ≤ s.card * Bd := by
    have hswap : ∑ 𝔪 ∈ Ms, ∑ 𝔢 ∈ Eb, term 𝔪 𝔢 = ∑ 𝔢 ∈ Eb, ∑ 𝔪 ∈ Ms, B 𝔢 * A 𝔪 *
        ∑ v ∈ (latticeIn S R).filter (fun v => Ideal.span {pt β v} = a * 𝔢 * 𝔪),
          eK (ph θ v) := by
      rw [sum_comm]
      refine sum_congr rfl fun 𝔢 _ => sum_congr rfl fun 𝔪 _ => ?_
      show A 𝔪 * B 𝔢 * ∑ v ∈ (latticeIn S R).filter
        (fun v => Ideal.span {pt β v} = a * 𝔪 * 𝔢), eK (ph θ v) = _
      rw [mul_right_comm a 𝔪 𝔢, mul_comm (A 𝔪) (B 𝔢)]
    rw [hswap]
    refine typeII_classes_le β s hcover hSide hR hD₁ hD₁R hU hN's Eb
      (fun 𝔢 h => ⟨(hE0mem 𝔢 (mem_filter.mp h).1).1, (mem_filter.mp h).2,
        (hE0mem 𝔢 (mem_filter.mp h).1).2.2.1⟩)
      Ms (fun 𝔪 h => ⟨(hM0mem 𝔪 (mem_filter.mp h).1).1, (hM0mem 𝔪 (mem_filter.mp h).1).2.1⟩)
      B A (a₀ := 2 * mΛ) (b₀ := mτ) (by positivity) hmτ0 ?_ ?_ hS θ T hT0 hT hTsub hBd ?_
    · intro P hP
      have := moment_filter hCΛ.le hΛ hZ1 Eb
        (fun 𝔢 h => ⟨(hE0mem 𝔢 (mem_filter.mp h).1).1, (hE0mem 𝔢 (mem_filter.mp h).1).2.2.1⟩)
        B (fun 𝔢 h => (hE0mem 𝔢 (mem_filter.mp h).1).2.2.2) (Y := 2 * P) (by linarith)
      calc _ ≤ _ := this
        _ = 2 * mΛ * P := by rw [hmΛ]; ring
    · intro Y hY
      rw [hmτ]; exact moment_filter hCτ.le hτ hZ1 Ms
        (fun 𝔪 h => ⟨(hM0mem 𝔪 (mem_filter.mp h).1).1, (hM0mem 𝔪 (mem_filter.mp h).1).2.2.1⟩)
        A (fun 𝔪 h => (hM0mem 𝔪 (mem_filter.mp h).1).2.2.2) hY
    · have := bd_bridge (k := 2 * NumberField.Units.rank K) (by linarith : (0 : ℝ) ≤ Cs)
        (by linarith : (0 : ℝ) ≤ Lr) (mul_nonneg hmτ0 hmΛ0) hmm hW2
        (mul_le_mul_of_nonneg_left (by linarith) (by linarith) :
          Rn * (Rn / U + Ttot) ≤ Rn * (Rn / V + Rn / U + Ttot))
        (by rw [← hc₁]; exact hCtc₁) hBd2'
      calc _ = Cs * Lr ^ (2 + 2 * NumberField.Units.rank K) * 2 * (mτ * mΛ) *
            (Rn * (Rn / U + Ttot)) := by rw [hLr]; exact reassoc_bd' _ _ _ _ _ _ _
        _ ≤ _ := this
  -- part 3: the trivial bound
  set Wf : ℝ := w * (2 * Cf * Real.log (Cf' * (R : ℝ)) + 1) ^ NumberField.Units.rank K with hWf
  clear_value Wf
  have hWf0 : 0 ≤ Wf := by
    have : 0 ≤ Real.log (Cf' * (R : ℝ)) :=
      Real.log_nonneg (one_le_mul_of_one_le_of_one_le hCf' hRr)
    rw [hWf]; positivity
  have hWfle : Wf ≤ cW * Lr ^ NumberField.Units.rank K := by
    have := fibre_factor_le hCf hCf' (le_refl (1 : ℝ)) (NumberField.Units.rank K) hRr hRr
      (by linarith : (R : ℝ) ≤ 2 * 1 * R)
    have h9 : (2 * Cf * Real.log (Cf' * (R : ℝ)) + 1) ^ NumberField.Units.rank K ≤
        (2 * Cf * Real.log (2 * Cf') + 2 * Cf + 1) ^ NumberField.Units.rank K *
          Lr ^ NumberField.Units.rank K := by rw [hLr]; simpa using this
    calc Wf ≤ w * ((2 * Cf * Real.log (2 * Cf') + 2 * Cf + 1) ^ NumberField.Units.rank K *
          Lr ^ NumberField.Units.rank K) := by rw [hWf]; exact mul_le_mul_of_nonneg_left h9 hw0
      _ = _ := by rw [hcW]; ring
  have hIle : ∀ 𝔪 𝔢 : Ideal (𝓞 K), 𝔪 ≠ ⊥ → 𝔢 ≠ ⊥ → ‖I 𝔪 𝔢‖ ≤ Wf := by
    intro 𝔪 𝔢 h𝔪 h𝔢
    have h1 : ‖I 𝔪 𝔢‖ ≤ (((latticeIn S R).filter
        (fun v => Ideal.span {pt β v} = a * 𝔪 * 𝔢)).card : ℝ) := by
      refine (norm_sum_le _ _).trans ?_
      simp [norm_eK]
    have h2 : (((latticeIn S R).filter
        (fun v => Ideal.span {pt β v} = a * 𝔪 * 𝔢)).card : ℝ) ≤
        (((boxZ R : Finset (ι → ℤ)).filter
          (fun v => Ideal.span {pt β v} = a * 𝔪 * 𝔢)).card : ℝ) := by
      exact_mod_cast card_le_card (filter_subset_filter _
        (fun v hv => mem_boxZ.mpr (mem_latticeIn.mp hv).1))
    rw [hWf]; exact h1.trans (h2.trans (hfib R hR (a * 𝔪 * 𝔢) (mul_ne_zero (mul_ne_zero ha h𝔪) h𝔢)))
  have hMsmem : ∀ 𝔪 ∈ Ms, 𝔪 ≠ ⊥ ∧ (Ideal.absNorm 𝔪 : ℝ) ≤ D₁ ∧ ‖A 𝔪‖ ≤ tauK 𝔪 := fun 𝔪 h =>
    ⟨(hM0mem 𝔪 (mem_filter.mp h).1).1, (not_le.mp (mem_filter.mp h).2).le,
      (hM0mem 𝔪 (mem_filter.mp h).1).2.2.2⟩
  have hEsmem : ∀ 𝔢 ∈ Es, 𝔢 ≠ ⊥ ∧ (Ideal.absNorm 𝔢 : ℝ) ≤ D₁ ∧ ‖B 𝔢‖ ≤ vonMangoldtK 𝔢 :=
    fun 𝔢 h => ⟨(hE0mem 𝔢 (mem_filter.mp h).1).1, (not_le.mp (mem_filter.mp h).2).le,
      (hE0mem 𝔢 (mem_filter.mp h).1).2.2.2⟩
  have hlD0 : 0 ≤ Real.log D₁ := Real.log_nonneg hD₁
  set L3 : ℝ := (1 + Real.log D₁) ^ 3 with hL3
  clear_value L3
  have hL3le : L3 ≤ cZ ^ 3 * Lr ^ 3 := by
    have h1 : Real.log D₁ ≤ (finrank ℚ K : ℝ) * Real.log R := by
      have := Real.log_le_log hD0 hD₁R
      rwa [Real.log_pow] at this
    have h2 : 1 + Real.log D₁ ≤ cZ * Lr := by
      rw [hcZ, hLr]; exact lin_aux hlC₆ hnn hl0 (by linarith)
    rw [hL3, ← mul_pow]
    exact pow_le_pow_left₀ (by linarith) h2 3
  have hL30 : 0 ≤ L3 := by rw [hL3]; positivity
  have hAs : ∑ 𝔪 ∈ Ms, ‖A 𝔪‖ ^ 2 ≤ Cτ * D₁ * L3 := by
    rw [hL3]; exact moment_le hτ hD₁ Ms (fun 𝔪 h => ⟨(hMsmem 𝔪 h).1, (hMsmem 𝔪 h).2.1⟩) A
      (fun 𝔪 h => (hMsmem 𝔪 h).2.2)
  have hBs : ∑ 𝔢 ∈ Es, ‖B 𝔢‖ ^ 2 ≤ CΛ * D₁ * L3 := by
    rw [hL3]; exact moment_le hΛ hD₁ Es (fun 𝔢 h => ⟨(hEsmem 𝔢 h).1, (hEsmem 𝔢 h).2.1⟩) B
      (fun 𝔢 h => (hEsmem 𝔢 h).2.2)
  have hcardM : (Ms.card : ℝ) ≤ Cc * D₁ := by
    refine le_trans ?_ (hcard D₁ hD0.le)
    exact_mod_cast card_le_card (fun 𝔪 h =>
      (mem_idealsNormLe hD0.le).mpr ⟨(hMsmem 𝔪 h).1, (hMsmem 𝔪 h).2.1⟩)
  have hcardE : (Es.card : ℝ) ≤ Cc * D₁ := by
    refine le_trans ?_ (hcard D₁ hD0.le)
    exact_mod_cast card_le_card (fun 𝔢 h =>
      (mem_idealsNormLe hD0.le).mpr ⟨(hEsmem 𝔢 h).1, (hEsmem 𝔢 h).2.1⟩)
  have hAs0 : 0 ≤ ∑ 𝔪 ∈ Ms, ‖A 𝔪‖ ^ 2 := sum_nonneg fun _ _ => by positivity
  have hBs0 : 0 ≤ ∑ 𝔢 ∈ Es, ‖B 𝔢‖ ^ 2 := sum_nonneg fun _ _ => by positivity
  have hP3 : ‖∑ 𝔪 ∈ Ms, ∑ 𝔢 ∈ Es, term 𝔪 𝔢‖ ≤
      c₃ * Lr ^ (NumberField.Units.rank K + 4) * D₁ ^ 2 := by
    have h1 : ‖∑ 𝔪 ∈ Ms, ∑ 𝔢 ∈ Es, term 𝔪 𝔢‖ ≤
        ∑ 𝔪 ∈ Ms, ∑ 𝔢 ∈ Es, Wf / 2 * (‖A 𝔪‖ ^ 2 + ‖B 𝔢‖ ^ 2) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun 𝔪 h𝔪 => ?_)
      refine (norm_sum_le _ _).trans (sum_le_sum fun 𝔢 h𝔢 => ?_)
      show ‖A 𝔪 * B 𝔢 * I 𝔪 𝔢‖ ≤ _
      rw [norm_mul, norm_mul]
      have hi := hIle 𝔪 𝔢 (hMsmem 𝔪 h𝔪).1 (hEsmem 𝔢 h𝔢).1
      have h3 : ‖A 𝔪‖ * ‖B 𝔢‖ ≤ (‖A 𝔪‖ ^ 2 + ‖B 𝔢‖ ^ 2) / 2 := by
        exact ab_le _ _
      calc ‖A 𝔪‖ * ‖B 𝔢‖ * ‖I 𝔪 𝔢‖ ≤ (‖A 𝔪‖ ^ 2 + ‖B 𝔢‖ ^ 2) / 2 * Wf :=
            mul_le_mul h3 hi (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have h2 : ∑ 𝔪 ∈ Ms, ∑ 𝔢 ∈ Es, Wf / 2 * (‖A 𝔪‖ ^ 2 + ‖B 𝔢‖ ^ 2) =
        Wf / 2 * ((Es.card : ℝ) * ∑ 𝔪 ∈ Ms, ‖A 𝔪‖ ^ 2 +
          (Ms.card : ℝ) * ∑ 𝔢 ∈ Es, ‖B 𝔢‖ ^ 2) := by
      rw [← sum_sum_add, mul_sum]
      refine sum_congr rfl fun 𝔪 _ => ?_
      rw [mul_sum]
    have h4 : (Es.card : ℝ) * ∑ 𝔪 ∈ Ms, ‖A 𝔪‖ ^ 2 + (Ms.card : ℝ) * ∑ 𝔢 ∈ Es, ‖B 𝔢‖ ^ 2 ≤
        Cc * D₁ * (Cτ * D₁ * L3) + Cc * D₁ * (CΛ * D₁ * L3) :=
      add_le_add (mul_le_mul hcardE hAs hAs0 (by positivity))
        (mul_le_mul hcardM hBs hBs0 (by positivity))
    have hr3 : Lr ^ NumberField.Units.rank K * Lr ^ 3 ≤ Lr ^ (NumberField.Units.rank K + 4) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ hLr1 (by omega)
    calc ‖∑ 𝔪 ∈ Ms, ∑ 𝔢 ∈ Es, term 𝔪 𝔢‖
        ≤ Wf / 2 * ((Es.card : ℝ) * ∑ 𝔪 ∈ Ms, ‖A 𝔪‖ ^ 2 +
          (Ms.card : ℝ) * ∑ 𝔢 ∈ Es, ‖B 𝔢‖ ^ 2) := h1.trans h2.le
      _ ≤ Wf / 2 * (Cc * D₁ * (Cτ * D₁ * L3) + Cc * D₁ * (CΛ * D₁ * L3)) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = Wf * (Cc * (Cτ + CΛ) / 2 * D₁ ^ 2 * L3) := by ring
      _ ≤ cW * Lr ^ NumberField.Units.rank K * (Cc * (Cτ + CΛ) / 2 * D₁ ^ 2 * L3) :=
          mul_le_mul_of_nonneg_right hWfle (by positivity)
      _ ≤ cW * Lr ^ NumberField.Units.rank K *
            (Cc * (Cτ + CΛ) * D₁ ^ 2 * (cZ ^ 3 * Lr ^ 3)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h5 : Cc * (Cτ + CΛ) / 2 * D₁ ^ 2 ≤ Cc * (Cτ + CΛ) * D₁ ^ 2 := by
            have : 0 ≤ Cc * (Cτ + CΛ) * D₁ ^ 2 := by positivity
            linarith
          exact mul_le_mul h5 hL3le hL30 (by positivity)
      _ = c₃ * (Lr ^ NumberField.Units.rank K * Lr ^ 3) * D₁ ^ 2 := by rw [hc₃]; ring
      _ ≤ c₃ * Lr ^ (NumberField.Units.rank K + 4) * D₁ ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr3 hc₃0) (by positivity)
  rw [hcut, hsplit]
  have hfin1 : (s.card : ℝ) * Bd + (s.card : ℝ) * Bd ≤ Ct * Bd := by
    have := mul_le_mul_of_nonneg_right hCts hBd
    linarith
  have hfin2 : c₃ * Lr ^ (NumberField.Units.rank K + 4) * D₁ ^ 2 ≤
      Ct * Lr ^ (NumberField.Units.rank K + 4) * D₁ ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCtc₃ (by positivity))
      (by positivity)
  calc _ ≤ ‖∑ 𝔪 ∈ Mb, ∑ 𝔢 ∈ E0, term 𝔪 𝔢‖ + (‖∑ 𝔪 ∈ Ms, ∑ 𝔢 ∈ Eb, term 𝔪 𝔢‖ +
        ‖∑ 𝔪 ∈ Ms, ∑ 𝔢 ∈ Es, term 𝔪 𝔢‖) :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ ≤ _ := by linarith

end ManinKP.Kai.TypeII

end


section
/-! # F13: `typeIIFinal : TypeIIFinal`

Scale matching and asymptotics on top of `typeII_total_le` (F13) and `typeICountWide` (F12).

With `ℓ = log N`, `R = ⌊N⌋`, `r` the unit rank, `e₁ = 8 + 2r`, `e₃ = r + 4`:
* Type I is used at the single scale `N' = k R` (`k = ⌈Ct⌉`), with `A₁ = 2A + e₁`, range exponent
  `c₁ = A + e₃ + 2`, and `U_w = Ct R^n / D₁`, `D₁² = R^n ℓ^{-(A + e₃)}`.
* Off the major arcs at level `ℓ^{B₁+1}` and scale `N`, `θ` is off the major arcs at level
  `(log N')^{B₁}` and scale `N'`.
* `B = B₁ + 1`, `c = A₁`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ManinKP.Kai.TypeII

open ManinKP.PrimeAP3 NumberField Module Finset

open scoped Classical

lemma majorArc_rescale {ι : Type*} [Fintype ι] {L L' N N' : ℝ} {θ : ι → ℝ} (hL : L' ≤ L)
    (hLN : L' / N' ≤ L / N) (h : MajorArc L' N' θ) : MajorArc L N θ := by
  obtain ⟨q, hq1, hqL, r, hr⟩ := h
  exact ⟨q, hq1, hqL.trans hL, r, fun i => (hr i).trans hLN⟩

lemma exists_log_rpow_le (g : ℝ) : ∃ N₂ : ℝ, ∀ N, N₂ ≤ N → Real.log N ^ g ≤ N / 2 := by
  have h := (isLittleO_log_rpow_rpow_atTop g zero_lt_one).bound (half_pos one_pos)
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp h
  refine ⟨max N₂ 1, fun N hN => ?_⟩
  have h1 := hN₂ N (le_trans (le_max_left _ _) hN)
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  rw [Real.rpow_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by linarith : (0 : ℝ) < N)]
    at h1
  have := le_abs_self (Real.log N ^ g)
  linarith

lemma rpow_fact1 {l : ℝ} (hl : 0 < l) (A : ℝ) (e : ℕ) :
    l ^ e * l ^ (-(2 * A + (e : ℝ))) = (l ^ (-A)) ^ 2 := by
  rw [← Real.rpow_natCast l e, ← Real.rpow_add hl, ← Real.rpow_natCast (l ^ (-A)) 2,
    ← Real.rpow_mul hl.le]
  congr 1
  push_cast
  ring

lemma rpow_fact2 {l : ℝ} (hl : 0 < l) (A : ℝ) (e : ℕ) :
    l ^ e * l ^ (-(A + (e : ℝ))) = l ^ (-A) := by
  rw [← Real.rpow_natCast l e, ← Real.rpow_add hl]
  congr 1
  ring

section Majorant

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- K3/F12's Type I majorant on `idealsNormLe K Uw`, extended by the trivial bound, in F2's
`latticeIn`/`eK` form. -/
lemma exists_typeI_majorant {a : Ideal (𝓞 K)} (β : Basis ι ℤ a) (θ : ι → ℝ) (N' : ℤ) (Uw : ℝ)
    (T₀ : Ideal (𝓞 K) → ℝ)
    (h₀ : ∀ d ∈ idealsNormLe K Uw, ∀ S : Set (ι → ℝ), Convex ℝ S →
      ‖∑ v ∈ (boxPts (N' : ℝ) S 1 0).filter (fun v => pt β v ∈ d * a), eC (dot θ v)‖ ≤ T₀ d) :
    ∃ T : Ideal (𝓞 K) → ℝ, (∀ 𝔣, 0 ≤ T 𝔣) ∧
      (∀ 𝔣 : Ideal (𝓞 K), 𝔣 ≠ ⊥ → ∀ S'' : Set (ι → ℝ), Convex ℝ S'' →
        ‖∑ v ∈ (latticeIn S'' N').filter (fun v => pt β v ∈ 𝔣 * a), eK (ph θ v)‖ ≤ T 𝔣) ∧
      ∑ 𝔣 ∈ idealsNormLe K Uw, T 𝔣 = ∑ 𝔣 ∈ idealsNormLe K Uw, T₀ 𝔣 := by
  have key : ∀ d ∈ idealsNormLe K Uw, ∀ S : Set (ι → ℝ), Convex ℝ S →
      ‖∑ v ∈ (latticeIn S N').filter (fun v => pt β v ∈ d * a), eK (ph θ v)‖ ≤ T₀ d := by
    intro d hd S hS
    have := h₀ d hd S hS
    rw [boxPts_one_zero, Int.floor_intCast] at this
    simpa only [eK_eq_eC, ph_eq_dot] using this
  refine ⟨fun 𝔣 => if 𝔣 ∈ idealsNormLe K Uw then T₀ 𝔣 else
    ((latticeIn (Set.univ : Set (ι → ℝ)) N').card : ℝ), ?_, ?_, ?_⟩
  · intro 𝔣
    show 0 ≤ if 𝔣 ∈ idealsNormLe K Uw then T₀ 𝔣 else _
    split_ifs with h
    · exact le_trans (norm_nonneg _) (key 𝔣 h Set.univ convex_univ)
    · positivity
  · intro 𝔣 h𝔣 S'' hS''
    show _ ≤ if 𝔣 ∈ idealsNormLe K Uw then T₀ 𝔣 else _
    split_ifs with h
    · exact key 𝔣 h S'' hS''
    · refine (norm_sum_le _ _).trans ?_
      have h1 : ∑ v ∈ (latticeIn S'' N').filter (fun v => pt β v ∈ 𝔣 * a), ‖eK (ph θ v)‖ =
          (((latticeIn S'' N').filter (fun v => pt β v ∈ 𝔣 * a)).card : ℝ) := by
        simp [norm_eK]
      rw [h1]
      have h2 : (latticeIn S'' N').filter (fun v => pt β v ∈ 𝔣 * a) ⊆
          latticeIn (Set.univ : Set (ι → ℝ)) N' := fun v hv =>
        mem_latticeIn.mpr ⟨(mem_latticeIn.mp (mem_filter.mp hv).1).1, Set.mem_univ _⟩
      exact_mod_cast card_le_card h2
  · exact sum_congr rfl fun 𝔣 h => by simp [h]

end Majorant

set_option maxHeartbeats 1600000 in
/-- **The final Type II estimate**, from the wide Type I count. -/
theorem typeIIFinal_of_wide (hW : TypeICountWide) : TypeIIFinal := by
  intro K _ _ ι _ _ CK hCK a ha β hβ A hA
  have hn : Fintype.card ι = finrank ℚ K := card_eq_finrank_Q β ha
  have hn0 : 0 < finrank ℚ K := finrank_pos
  obtain ⟨Ct, hCt1, hTot⟩ := typeII_total_le ha β
  have hCt0 : 0 ≤ Ct := by linarith only [hCt1]
  set e₁ : ℕ := 8 + 2 * NumberField.Units.rank K with he₁
  set e₃ : ℕ := NumberField.Units.rank K + 4 with he₃
  have he₁0 : (0 : ℝ) ≤ (e₁ : ℝ) := Nat.cast_nonneg _
  have he₃0 : (0 : ℝ) ≤ (e₃ : ℝ) := Nat.cast_nonneg _
  set A₁ : ℝ := 2 * A + (e₁ : ℝ) with hA₁def
  set g : ℝ := A + (e₃ : ℝ) with hgdef
  have hA₁ : 0 < A₁ := by rw [hA₁def]; linarith only [hA, he₁0]
  have hg : 0 < g := by rw [hgdef]; linarith only [hA, he₃0]
  obtain ⟨B₁, C₁, N₁, hB₁, H⟩ := hW K CK hCK a ha β hβ A₁ hA₁ (g + 2) (by linarith only [hg])
  obtain ⟨N₂, hN₂⟩ := exists_log_rpow_le g
  set k : ℕ := ⌈Ct⌉₊ with hkdef
  have hk : Ct ≤ (k : ℝ) := Nat.le_ceil Ct
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := hCt1.trans hk
  have h2A : (0 : ℝ) < (2 : ℝ) ^ A₁ := Real.rpow_pos_of_pos two_pos _
  have h2B : (0 : ℝ) < (2 : ℝ) ^ B₁ := Real.rpow_pos_of_pos two_pos _
  have h2g : (1 : ℝ) ≤ (2 : ℝ) ^ g := Real.one_le_rpow one_le_two hg.le
  set τ₁ : ℝ := |C₁| * (k : ℝ) ^ finrank ℚ K * (2 : ℝ) ^ A₁ with hτ₁
  have hτ₁0 : 0 ≤ τ₁ := by rw [hτ₁]; positivity
  set Kb : ℝ := Ct * 2 ^ e₁ * (2 + τ₁) with hKb
  have hKb0 : 0 ≤ Kb := by rw [hKb]; positivity
  set q : ℝ := (2 : ℝ) ^ g * Ct ^ 2 with hq
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  set L₀ : ℝ := 2 + 2 * (2 : ℝ) ^ B₁ + 4 * q with hL₀
  refine ⟨B₁ + 1, A₁, Ct * Real.sqrt Kb + Ct * 2 ^ e₃,
    max (max 4 (k : ℝ)) (max (2 * N₁) (max (Real.exp L₀) N₂)), by linarith only [hB₁], hA₁, ?_⟩
  intro N hN U V hU hV X S hS θ hθ
  have hN4 : 4 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNk : (k : ℝ) ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNN₁ : 2 * N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNexp : Real.exp L₀ ≤ N :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hN
  have hNN₂ : N₂ ≤ N :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hN
  have hN0 : 0 < N := by linarith only [hN4]
  set l : ℝ := Real.log N with hl
  have hlL : L₀ ≤ l := (Real.le_log_iff_exp_le hN0).mpr hNexp
  have hl2 : 2 ≤ l := by rw [hL₀] at hlL; linarith only [hlL, h2B, hq0]
  have hlB : 2 * (2 : ℝ) ^ B₁ ≤ l := by rw [hL₀] at hlL; linarith only [hlL, hq0]
  have hlq : 4 * q ≤ l := by rw [hL₀] at hlL; linarith only [hlL, h2B]
  have hl0 : 0 < l := by linarith only [hl2]
  have hlogg : l ^ g ≤ N / 2 := hN₂ N hNN₂
  set R : ℤ := ⌊N⌋ with hRdef
  have hRle : (R : ℝ) ≤ N := Int.floor_le N
  have hRgt : N - 1 < (R : ℝ) := Int.sub_one_lt_floor N
  have hRhalf : N / 2 ≤ (R : ℝ) := by linarith only [hRgt, hN4]
  have hRr1 : (1 : ℝ) ≤ (R : ℝ) := by linarith only [hRhalf, hN4]
  have hR : 1 ≤ R := by exact_mod_cast hRr1
  have hlR_le : Real.log R ≤ l := Real.log_le_log (by linarith only [hRr1]) hRle
  have hlR_ge : l / 2 ≤ Real.log R := by
    have h1 : Real.log (N / 2) ≤ Real.log R := Real.log_le_log (by linarith only [hN0]) hRhalf
    rw [Real.log_div (by linarith only [hN0]) (by norm_num)] at h1
    have h2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    linarith only [h1, h2, hl2, hl]
  set N' : ℤ := (k : ℤ) * R with hN'def
  have hN'eq : (N' : ℝ) = (k : ℝ) * (R : ℝ) := by rw [hN'def]; push_cast; ring
  have hN'ge : (R : ℝ) ≤ (N' : ℝ) := by rw [hN'eq]; nlinarith only [hk1, hRr1]
  have hN'le : (N' : ℝ) ≤ N * N := by
    rw [hN'eq]; exact mul_le_mul hNk hRle (by linarith only [hRr1, hN0]) (by linarith only [hRr1, hN0])
  have hN'0 : (0 : ℝ) < (N' : ℝ) := by linarith only [hRr1, hN'ge]
  set y : ℝ := Real.log (N' : ℝ) with hy
  have hy_ge : l / 2 ≤ y := hlR_ge.trans (Real.log_le_log (by linarith only [hRr1]) hN'ge)
  have hy_le : y ≤ 2 * l := by
    have := Real.log_le_log hN'0 hN'le
    rw [Real.log_mul hN0.ne' hN0.ne'] at this
    linarith only [this, hy, hl]
  have hy0 : 0 < y := by linarith only [hy_ge, hl0]
  -- the minor arc at scale N'
  have hminor : ¬ MajorArc (y ^ B₁) (N' : ℝ) θ := by
    intro hmaj
    apply hθ
    have hyB : y ^ B₁ ≤ (2 : ℝ) ^ B₁ * l ^ B₁ := by
      rw [← Real.mul_rpow (by norm_num) hl0.le]
      exact Real.rpow_le_rpow hy0.le hy_le hB₁.le
    have hlB1 : l ^ (B₁ + 1) = l ^ B₁ * l := by rw [Real.rpow_add hl0, Real.rpow_one]
    have hlB0 : 0 ≤ l ^ B₁ := Real.rpow_nonneg hl0.le _
    refine majorArc_rescale ?_ ?_ hmaj
    · rw [hlB1]
      calc y ^ B₁ ≤ (2 : ℝ) ^ B₁ * l ^ B₁ := hyB
        _ = l ^ B₁ * (2 : ℝ) ^ B₁ := by ring
        _ ≤ l ^ B₁ * l := mul_le_mul_of_nonneg_left (by linarith only [hlB, h2B]) hlB0
    · rw [div_le_div_iff₀ hN'0 hN0]
      calc y ^ B₁ * N ≤ (2 : ℝ) ^ B₁ * l ^ B₁ * N := mul_le_mul_of_nonneg_right hyB hN0.le
        _ = l ^ B₁ * (2 * (2 : ℝ) ^ B₁) * (N / 2) := by ring
        _ ≤ l ^ B₁ * l * (N' : ℝ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hlB hlB0) (hRhalf.trans hN'ge)
              (by linarith only [hN0]) (mul_nonneg hlB0 hl0.le)
        _ = l ^ (B₁ + 1) * (N' : ℝ) := by rw [hlB1]
  -- sizes
  set Rn : ℝ := (R : ℝ) ^ finrank ℚ K with hRn
  set Nn : ℝ := N ^ finrank ℚ K with hNn
  have hRn0 : 0 < Rn := by rw [hRn]; positivity
  have hNn0 : 0 ≤ Nn := by rw [hNn]; positivity
  have hRnR : (R : ℝ) ≤ Rn := le_self_pow₀ hRr1 hn0.ne'
  have hRnN : Rn ≤ Nn := pow_le_pow_left₀ (by linarith only [hRr1]) hRle _
  have hlg1 : 1 ≤ l ^ g := Real.one_le_rpow (by linarith only [hl2]) hg.le
  have hlg0 : 0 < l ^ g := by linarith only [hlg1]
  have hgRn : l ^ g ≤ Rn := by linarith only [hlogg, hRhalf, hRnR]
  set D2 : ℝ := Rn * l ^ (-g) with hD2
  have hD2eq : D2 = Rn / l ^ g := by rw [hD2, Real.rpow_neg hl0.le, div_eq_mul_inv]
  have hD2ge : 1 ≤ D2 := by rw [hD2eq, one_le_div hlg0]; exact hgRn
  have hD2le : D2 ≤ Rn := by rw [hD2eq]; exact div_le_self hRn0.le hlg1
  set D₁ : ℝ := Real.sqrt D2 with hD₁def
  have hD₁ : 1 ≤ D₁ := by
    rw [hD₁def, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt hD2ge
  have hD₁sq : D₁ ^ 2 = D2 := Real.sq_sqrt (by linarith only [hD2ge])
  have hD₁R : D₁ ≤ Rn := by nlinarith only [hD₁sq, hD₁, hD2le]
  have hD₁0 : 0 < D₁ := by linarith only [hD₁]
  -- Type I at scale N'
  set Uw : ℝ := Ct * Rn / D₁ with hUwdef
  have hUw : Uw ^ 2 ≤ (N' : ℝ) ^ Fintype.card ι * y ^ (g + 2) := by
    rw [hn]
    have h1 : Uw ^ 2 = Rn * (Ct ^ 2 * l ^ g) := by
      rw [hUwdef, div_pow, hD₁sq, hD2eq]
      field_simp
    have h2 : Rn ≤ (N' : ℝ) ^ finrank ℚ K := pow_le_pow_left₀ (by linarith only [hRr1]) hN'ge _
    have h3 : Ct ^ 2 * l ^ g ≤ y ^ (g + 2) := by
      rw [Real.rpow_add hy0, Real.rpow_two]
      have h4 : (l / 2) ^ g ≤ y ^ g := Real.rpow_le_rpow (by linarith only [hl0]) hy_ge hg.le
      rw [Real.div_rpow hl0.le (by norm_num)] at h4
      have a1 : (l / 2) ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (by linarith only [hl0]) hy_ge 2
      have a2 : q ≤ (l / 2) ^ 2 := by nlinarith only [hlq, hl2]
      have h5 : (2 : ℝ) ^ g * Ct ^ 2 ≤ y ^ 2 := a2.trans a1
      have h2g0 : (0 : ℝ) < (2 : ℝ) ^ g := by linarith only [h2g]
      calc Ct ^ 2 * l ^ g = l ^ g / (2 : ℝ) ^ g * ((2 : ℝ) ^ g * Ct ^ 2) := by field_simp
        _ ≤ y ^ g * y ^ 2 := mul_le_mul h4 h5 hq0 (Real.rpow_nonneg hy0.le _)
    rw [h1]
    exact mul_le_mul h2 h3 (mul_nonneg (sq_nonneg _) hlg0.le) (by positivity)
  have hN₁N' : N₁ ≤ (N' : ℝ) := by linarith only [hNN₁, hRhalf, hN'ge]
  obtain ⟨T₀, h₀, hsum⟩ := H (N' : ℝ) hN₁N' Uw hUw θ hminor
  obtain ⟨T, hT0, hT, hTsum⟩ := exists_typeI_majorant β θ N' Uw T₀ h₀
  set Ttot : ℝ := ∑ 𝔣 ∈ idealsNormLe K Uw, T 𝔣 with hTtot
  have hTtot0 : 0 ≤ Ttot := sum_nonneg fun 𝔣 _ => hT0 𝔣
  have hlA₁0 : 0 < l ^ (-A₁) := Real.rpow_pos_of_pos hl0 _
  have hlA0 : 0 < l ^ (-A) := Real.rpow_pos_of_pos hl0 _
  have hTtotle : Ttot ≤ τ₁ * Nn * l ^ (-A₁) := by
    rw [hTsum]
    refine hsum.trans ?_
    rw [hn]
    have h1 : (N' : ℝ) ^ finrank ℚ K ≤ (k : ℝ) ^ finrank ℚ K * Nn := by
      rw [hNn, ← mul_pow]
      refine pow_le_pow_left₀ hN'0.le ?_ _
      rw [hN'eq]; exact mul_le_mul_of_nonneg_left hRle (by linarith only [hk1])
    have h2 : y ^ (-A₁) ≤ (2 : ℝ) ^ A₁ * l ^ (-A₁) := by
      have h3 := Real.rpow_le_rpow_of_nonpos (by linarith only [hl0] : (0 : ℝ) < l / 2) hy_ge
        (by linarith only [hA₁] : -A₁ ≤ 0)
      rw [Real.div_rpow hl0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) A₁,
        div_inv_eq_mul] at h3
      linarith only [h3]
    have hy1 : 0 ≤ y ^ (-A₁) := Real.rpow_nonneg hy0.le _
    have hN'n : 0 ≤ (N' : ℝ) ^ finrank ℚ K := by positivity
    calc C₁ * (N' : ℝ) ^ finrank ℚ K * y ^ (-A₁)
        ≤ |C₁| * (N' : ℝ) ^ finrank ℚ K * y ^ (-A₁) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hN'n) hy1
      _ ≤ |C₁| * ((k : ℝ) ^ finrank ℚ K * Nn) * ((2 : ℝ) ^ A₁ * l ^ (-A₁)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) h2 hy1 (by positivity)
      _ = τ₁ * Nn * l ^ (-A₁) := by rw [hτ₁]; ring
  -- the hypotheses of `typeII_total_le`
  have hU1 : 1 ≤ U := (Real.one_le_rpow (by linarith only [hl2]) hA₁.le).trans hU
  have hV1 : 1 ≤ V := (Real.one_le_rpow (by linarith only [hl2]) hA₁.le).trans hV
  set Bd : ℝ := Real.sqrt Kb * (Nn * l ^ (-A)) with hBd
  have hBd0 : 0 ≤ Bd := by rw [hBd]; positivity
  have hBdsq : Bd ^ 2 = Kb * Nn ^ 2 * (l ^ (-A)) ^ 2 := by
    rw [hBd, mul_pow, Real.sq_sqrt hKb0, mul_pow]; ring
  have hLr : 1 + Real.log R ≤ 2 * l := by linarith only [hlR_le, hl2]
  have hLr0 : 0 ≤ 1 + Real.log R := by linarith only [hlR_ge, hl0]
  have hpow : ∀ e : ℕ, (1 + Real.log R) ^ e ≤ 2 ^ e * l ^ e := fun e => by
    rw [← mul_pow]; exact pow_le_pow_left₀ hLr0 hLr _
  have hBd2 : Ct * (1 + Real.log R) ^ e₁ * Rn * (Rn / V + Rn / U + Ttot) ≤ Bd ^ 2 := by
    have hV' : Rn / V ≤ Nn * l ^ (-A₁) := by
      rw [Real.rpow_neg hl0.le, ← div_eq_mul_inv]
      exact div_le_div₀ hNn0 hRnN (Real.rpow_pos_of_pos hl0 _) hV
    have hU' : Rn / U ≤ Nn * l ^ (-A₁) := by
      rw [Real.rpow_neg hl0.le, ← div_eq_mul_inv]
      exact div_le_div₀ hNn0 hRnN (Real.rpow_pos_of_pos hl0 _) hU
    have h2 : Rn / V + Rn / U + Ttot ≤ (2 + τ₁) * (Nn * l ^ (-A₁)) := by
      have : (2 + τ₁) * (Nn * l ^ (-A₁)) =
          Nn * l ^ (-A₁) + Nn * l ^ (-A₁) + τ₁ * Nn * l ^ (-A₁) := by ring
      rw [this]; linarith only [hV', hU', hTtotle]
    have h3 : 0 ≤ Rn / V + Rn / U + Ttot := by
      have hv : 0 ≤ Rn / V := div_nonneg hRn0.le (by linarith only [hV1])
      have : 0 ≤ Rn / U := div_nonneg hRn0.le (by linarith only [hU1])
      exact add_nonneg (add_nonneg hv this) hTtot0
    have hpw : l ^ e₁ * l ^ (-A₁) = (l ^ (-A)) ^ 2 := rpow_fact1 hl0 A e₁
    have hle1 : 0 ≤ l ^ e₁ := pow_nonneg hl0.le _
    calc Ct * (1 + Real.log R) ^ e₁ * Rn * (Rn / V + Rn / U + Ttot)
        ≤ Ct * (2 ^ e₁ * l ^ e₁) * Nn * ((2 + τ₁) * (Nn * l ^ (-A₁))) :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hpow e₁) hCt0) hRnN hRn0.le
            (by positivity)) h2 h3 (by positivity)
      _ = Kb * Nn ^ 2 * (l ^ e₁ * l ^ (-A₁)) := by rw [hKb]; ring
      _ = Kb * Nn ^ 2 * (l ^ (-A)) ^ 2 := by rw [hpw]
      _ = Bd ^ 2 := hBdsq.symm
  have hmain := hTot R hR D₁ hD₁ hD₁R U V hU1 hV1 N'
    (by rw [hN'eq]; exact mul_le_mul_of_nonneg_right hk (by linarith only [hRr1]))
    ((idealsNormLe K X).filter (fun 𝔪 => U < (Ideal.absNorm 𝔪 : ℝ)))
    (fun 𝔪 h => ⟨by
      have h1 := (mem_filter.mp h).1
      unfold idealsNormLe at h1
      exact (mem_filter.mp h1).2, (mem_filter.mp h).2.le⟩)
    ((idealsNormLe K X).filter (fun 𝔢 => V < (Ideal.absNorm 𝔢 : ℝ)))
    (fun 𝔢 h => ⟨by
      have h1 := (mem_filter.mp h).1
      unfold idealsNormLe at h1
      exact (mem_filter.mp h1).2, (mem_filter.mp h).2.le⟩)
    (fun 𝔪 => ((∑ d ∈ idealDivs 𝔪, truncGt U mobiusK d : ℝ) : ℂ))
    (fun 𝔢 => ((truncGt V vonMangoldtK 𝔢 : ℝ) : ℂ))
    (fun 𝔪 h => typeII_coeff_A_le U (by
      have h1 := (mem_filter.mp h).1
      unfold idealsNormLe at h1
      exact (mem_filter.mp h1).2))
    (fun 𝔢 h => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (typeII_coeff_B_nonneg V 𝔢)]
      exact typeII_coeff_B_le V 𝔢)
    S hS θ T hT0 hT Ttot le_rfl Bd hBd0 hBd2
  refine hmain.trans ?_
  have htriv : Ct * (1 + Real.log R) ^ e₃ * D₁ ^ 2 ≤ Ct * 2 ^ e₃ * (Nn * l ^ (-A)) := by
    rw [hD₁sq]
    have hpw : l ^ e₃ * l ^ (-g) = l ^ (-A) := rpow_fact2 hl0 A e₃
    have hlg' : 0 ≤ l ^ (-g) := Real.rpow_nonneg hl0.le _
    have hle3 : 0 ≤ l ^ e₃ := pow_nonneg hl0.le _
    calc Ct * (1 + Real.log R) ^ e₃ * D2 ≤ Ct * (2 ^ e₃ * l ^ e₃) * (Nn * l ^ (-g)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hpow e₃) hCt0)
            (mul_le_mul_of_nonneg_right hRnN hlg') (by rw [hD2]; exact mul_nonneg hRn0.le hlg') (by positivity)
      _ = Ct * 2 ^ e₃ * (Nn * (l ^ e₃ * l ^ (-g))) := by ring
      _ = _ := by rw [hpw]
  rw [hn]
  calc Ct * Bd + Ct * (1 + Real.log R) ^ e₃ * D₁ ^ 2
      ≤ Ct * Bd + Ct * 2 ^ e₃ * (Nn * l ^ (-A)) := add_le_add le_rfl htriv
    _ = (Ct * Real.sqrt Kb + Ct * 2 ^ e₃) * N ^ finrank ℚ K * l ^ (-A) := by rw [hBd]; ring

/-- **The final Type II estimate** (F2-3's `TypeIIFinal`), unconditionally. -/
theorem typeIIFinal : TypeIIFinal := typeIIFinal_of_wide typeICountWide

end ManinKP.Kai.TypeII

end
