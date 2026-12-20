module

public import Mathproof.Manin72Full.DischargePrimeAP3Transfer
public import Mathproof.Manin72Full.DischargePrimeAP3Trilinear
public import Mathproof.Manin72Full.DischargePrimeAP3PrimePow
public import Mathproof.Manin72Full.DischargePrimeAP3CramerBounds

@[expose] public section

section

/-! # Circle-method transference estimates
The bounds below feed the strong transference argument in DischargePrimeAP3StrongCore.
-/

namespace ManinKP.PrimeAP3

open NumberField Module Finset

section Pointwise

variable {K : Type*} [Field K] [NumberField K]

lemma one_le_absNorm_of_ne_bot {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) : 1 ≤ Ideal.absNorm I := by
  have : Ideal.absNorm I ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
  omega

lemma vonMangoldtK_nonneg (c : Ideal (𝓞 K)) : 0 ≤ vonMangoldtK c := by
  unfold vonMangoldtK
  split_ifs with h
  · exact Real.log_natCast_nonneg _
  · exact le_rfl

lemma vonMangoldtA_nonneg (a : Ideal (𝓞 K)) (x : 𝓞 K) : 0 ≤ vonMangoldtA a x := by
  unfold vonMangoldtA
  split_ifs with h
  · exact vonMangoldtK_nonneg _
  · exact le_rfl

/-- Structure of the support of `Λ^a`: `(x) = a 𝔭^m` with `𝔭` a nonzero prime, `m ≥ 1`, and the
value is `log N𝔭`. -/
lemma vonMangoldtA_spec {a : Ideal (𝓞 K)} {x : 𝓞 K} (h : vonMangoldtA a x ≠ 0) :
    ∃ p : Ideal (𝓞 K), p.IsPrime ∧ p ≠ ⊥ ∧ ∃ m : ℕ, 1 ≤ m ∧ Ideal.span {x} = a * p ^ m ∧
      vonMangoldtA a x = Real.log (Ideal.absNorm p) := by
  unfold vonMangoldtA at h ⊢
  split_ifs at h ⊢ with hJ
  · unfold vonMangoldtK at h ⊢
    split_ifs at h ⊢ with hp
    · obtain ⟨h1, h2, m, hm, hJm⟩ := hp.choose_spec
      exact ⟨hp.choose, h1, h2, m, hm, by rw [← hJm]; exact hJ.choose_spec, rfl⟩
    · exact absurd rfl h
  · exact absurd rfl h

/-- If `Λ^a(x) ≠ 0` and `x` is not a proper prime-power generator, the prime weight is positive. -/
theorem primeWeight_pos_of_vonMangoldtA {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) {x : 𝓞 K}
    (h : vonMangoldtA a x ≠ 0) (hpp : ¬ IsPrimePowGen a x) : 0 < primeWeight a x := by
  obtain ⟨p, hp, hp0, m, hm, hspan, -⟩ := vonMangoldtA_spec h
  have hm1 : m = 1 := by
    by_contra hne
    exact hpp ⟨p, hp, hp0, m, by omega, hspan⟩
  subst hm1
  rw [pow_one] at hspan
  unfold primeWeight
  rw [if_pos ⟨p, hp, hp0, hspan⟩, hspan, map_mul]
  have hN : (1 : ℝ) ≤ Ideal.absNorm a := by exact_mod_cast one_le_absNorm_of_ne_bot ha
  have hP : (2 : ℝ) ≤ Ideal.absNorm p := by exact_mod_cast two_le_absNorm_prime hp hp0
  push_cast
  rw [mul_div_cancel_left₀ _ (by positivity)]
  exact Real.log_pos (by linarith)

/-- `Λ^a(x) ≤ log N(x)` for `a ≠ ⊥`. -/
theorem vonMangoldtA_le_log_norm {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) (x : 𝓞 K) :
    vonMangoldtA a x ≤ Real.log (Ideal.absNorm (Ideal.span {x})) := by
  by_cases h : vonMangoldtA a x = 0
  · rw [h]; exact Real.log_natCast_nonneg _
  obtain ⟨p, hp, hp0, m, hm, hspan, heq⟩ := vonMangoldtA_spec h
  rw [heq, hspan, map_mul, map_pow]
  have h1 : 1 ≤ Ideal.absNorm a := one_le_absNorm_of_ne_bot ha
  have h2 : 1 ≤ Ideal.absNorm p := one_le_absNorm_of_ne_bot hp0
  apply Real.log_le_log (by exact_mod_cast h2)
  have : Ideal.absNorm p ≤ Ideal.absNorm a * Ideal.absNorm p ^ m := by
    calc Ideal.absNorm p = 1 * Ideal.absNorm p ^ 1 := by ring
      _ ≤ Ideal.absNorm a * Ideal.absNorm p ^ m :=
        Nat.mul_le_mul h1 (Nat.pow_le_pow_right h2 hm)
  exact_mod_cast this

end Pointwise

end ManinKP.PrimeAP3

namespace ManinKP.PrimeAP3

open NumberField Module Finset

section Coords

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The element of `𝓞 K` with `b`-coordinates `w`. -/
noncomputable def el (b : Basis ι ℤ (𝓞 K)) (w : ι → ℤ) : 𝓞 K := b.equivFun.symm w

lemma repr_el (b : Basis ι ℤ (𝓞 K)) (w : ι → ℤ) (i : ι) : b.repr (el b w) i = w i := by
  unfold el
  rw [← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]

lemma el_injective (b : Basis ι ℤ (𝓞 K)) : Function.Injective (el b) :=
  b.equivFun.symm.injective

lemma el_add_two (b : Basis ι ℤ (𝓞 K)) (w₁ w₂ : ι → ℤ) :
    el b (w₁ + (2 : ℤ) • w₂) = el b w₁ + 2 * el b w₂ := by
  unfold el
  rw [map_add, map_zsmul, zsmul_eq_mul]
  push_cast; ring

/-- Triangle inequality for the canonical norm in `b`-coordinates. -/
lemma canNorm_el_le (b : Basis ι ℤ (𝓞 K)) (w : ι → ℤ) (R : ℝ) (hw : ∀ i, |(w i : ℝ)| ≤ R) :
    canNorm ((el b w : 𝓞 K) : K) ≤ (∑ i, canNorm ((b i : 𝓞 K) : K)) * R := by
  rw [canNorm_eq_norm]
  have he : ((el b w : 𝓞 K) : K) = ∑ i, (w i : K) * ((b i : 𝓞 K) : K) := by
    unfold el
    rw [Basis.equivFun_symm_apply]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [zsmul_eq_mul] <;> (try push_cast) <;> (try ring)
  refine (NumberField.canonicalEmbedding.norm_le_iff _ _).2 fun σ => ?_
  rw [he, map_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_mul, norm_mul, map_intCast, Complex.norm_intCast]
  have hσ : ‖σ ((b i : 𝓞 K) : K)‖ ≤ canNorm ((b i : 𝓞 K) : K) := by
    rw [canNorm_eq_norm]
    exact norm_le_pi_norm (canonicalEmbedding K ((b i : 𝓞 K) : K)) σ
  have := mul_le_mul hσ (hw i) (abs_nonneg _) (canNorm_nonneg _)
  linarith [mul_comm |(w i : ℝ)| ‖σ ((b i : 𝓞 K) : K)‖]

/-- Lower corner of the integer box `|w - c| ≤ r`. -/
noncomputable def lowB (c : ι → ℝ) (r : ℝ) (i : ι) : ℤ := ⌈c i - r⌉

/-- Upper (exclusive) corner of the integer box `|w - c| ≤ r`. -/
noncomputable def upB (c : ι → ℝ) (r : ℝ) (i : ι) : ℤ := ⌊c i + r⌋ + 1

/-- The integer points `w` with `|w i - c i| ≤ r` for all `i`. -/
noncomputable def ibox (c : ι → ℝ) (r : ℝ) : Finset (ι → ℤ) :=
  Fintype.piFinset fun i => Finset.Ico (lowB c r i) (upB c r i)

lemma mem_ibox (c : ι → ℝ) (r : ℝ) (w : ι → ℤ) :
    w ∈ ibox c r ↔ ∀ i, |(w i : ℝ) - c i| ≤ r := by
  unfold ibox lowB upB
  simp only [Fintype.mem_piFinset, Finset.mem_Ico]
  refine forall_congr' fun i => ?_
  rw [abs_le, Int.ceil_le, Int.lt_add_one_iff, Int.le_floor]
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> linarith
  · rintro ⟨h1, h2⟩; constructor <;> linarith

lemma card_ibox_le (c : ι → ℝ) (r : ℝ) (hr : 0 ≤ r) :
    ((ibox c r).card : ℝ) ≤ (2 * r + 1) ^ Fintype.card ι := by
  unfold ibox
  rw [Fintype.card_piFinset]
  push_cast
  have : ∀ i, (((Finset.Ico (lowB c r i) (upB c r i)).card : ℕ) : ℝ) ≤ 2 * r + 1 := by
    intro i
    rw [Int.card_Ico]
    unfold lowB upB
    have h1 := Int.floor_le (c i + r)
    have h2 := Int.le_ceil (c i - r)
    rcases le_or_gt (⌊c i + r⌋ + 1 - ⌈c i - r⌉) 0 with h | h
    · rw [Int.toNat_of_nonpos h]; push_cast; linarith
    · have e : (((⌊c i + r⌋ + 1 - ⌈c i - r⌉).toNat : ℕ) : ℝ) =
          (((⌊c i + r⌋ + 1 - ⌈c i - r⌉ : ℤ)) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg h.le
      rw [e]; push_cast; linarith
  calc ∏ i : ι, (((Finset.Ico (lowB c r i) (upB c r i)).card : ℕ) : ℝ)
      ≤ ∏ _i : ι, (2 * r + 1) := Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => this i
    _ = _ := by rw [Finset.prod_const, Finset.card_univ]

end Coords

end ManinKP.PrimeAP3

namespace ManinKP.PrimeAP3

open NumberField Module Finset

section Fourier

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma lowB_le_upB (c : ι → ℝ) (r : ℝ) (hr : 0 ≤ r) (i : ι) : lowB c r i ≤ upB c r i := by
  unfold lowB upB
  have h1 := Int.ceil_lt_add_one (c i - r)
  have h2 := Int.lt_floor_add_one (c i + r)
  have : ((⌈c i - r⌉ : ℤ) : ℝ) < ((⌊c i + r⌋ + 2 : ℤ) : ℝ) := by push_cast; linarith
  have := Int.cast_lt.1 this
  omega

lemma boxIn_ibox (c : ι → ℝ) (r N : ℝ) (hr : 0 ≤ r) (hN : ∀ i, |c i| + r + 1 ≤ N) :
    BoxIn N (lowB c r) (upB c r) := by
  intro i
  have hc := abs_le.1 (le_refl |c i|)
  have hNi := hN i
  refine ⟨?_, lowB_le_upB c r hr i, ?_⟩
  · unfold lowB
    have := Int.le_ceil (c i - r)
    have := neg_abs_le (c i)
    linarith
  · unfold upB
    push_cast
    have := Int.floor_le (c i + r)
    have := le_abs_self (c i)
    linarith

lemma boxFinset_eq_map (b : Basis ι ℤ (𝓞 K)) (c : ι → ℝ) (r : ℝ) :
    boxFinset b (lowB c r) (upB c r) =
      (ibox c r).map b.equivFun.symm.toEquiv.toEmbedding := rfl

/-- The Fourier coefficient of a class-restricted coordinate function is Kai's twisted sum. -/
lemma FT_eq_kaiSum (b : Basis ι ℤ (𝓞 K)) (M : ℕ) (hM : 0 < M) (c : ι → ℝ) (r : ℝ)
    (P : 𝓞 K → Prop) [DecidablePred P] (G : 𝓞 K → ℝ) (k : ℤ) (ξ : ι → ℕ) :
    FT M (ibox c r) (fun w => if P (el b w) then G (el b w) else 0) k ξ =
      ∑ x ∈ (boxFinset b (lowB c r) (upB c r)).filter P,
        (G x : ℂ) * eC (∑ i, (k * ξ i / M : ℝ) * (b.repr x i : ℝ)) := by
  rw [boxFinset_eq_map, Finset.sum_filter, Finset.sum_map]
  unfold FT
  refine Finset.sum_congr rfl fun w _ => ?_
  have hel : (b.equivFun.symm.toEquiv.toEmbedding w : 𝓞 K) = el b w := rfl
  rw [hel]
  have hph : ((k : ℝ) * ph M ξ w) = ∑ i, (k * ξ i / M : ℝ) * (b.repr (el b w) i : ℝ) := by
    unfold ph
    simp only [repr_el]
    rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hph]
  by_cases hP : P (el b w) <;> simp [hP]

/-- An odd modulus exceeding `4R` separates `x + 2y = z` on `[-R, R]^ι`. -/
lemma separated_of_odd (M : ℕ) (hModd : Odd M) (R : ℝ) (hMR : 4 * R < M)
    (A₁ A₂ A₃ : Finset (ι → ℤ)) (hA : ∀ A ∈ ({A₁, A₂, A₃} : Set (Finset (ι → ℤ))),
      ∀ w ∈ A, ∀ i, |(w i : ℝ)| ≤ R) :
    Separated M A₁ A₂ A₃ ∧ SepMul M 1 A₁ ∧ SepMul M 2 A₂ ∧ SepMul M (-1) A₃ := by
  have hb : ∀ (d : ℤ), |(d : ℝ)| ≤ 4 * R → (M : ℤ) ∣ d → d = 0 := by
    intro d hd hdvd
    apply Int.eq_zero_of_abs_lt_dvd hdvd
    have : (|d| : ℝ) < M := by push_cast; linarith
    exact_mod_cast this
  have h1 := hA A₁ (by simp)
  have h2 := hA A₂ (by simp)
  have h3 := hA A₃ (by simp)
  have hcop : IsCoprime (M : ℤ) 2 := by
    obtain ⟨t, ht⟩ := hModd
    exact ⟨1, -(t : ℤ), by rw [ht]; push_cast; ring⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx y hy z hz hd
    funext i
    have := hb ((x + (2 : ℤ) • y - z) i) ?_ (hd i)
    · simpa [sub_eq_zero] using this
    · simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast
      have a1 := abs_le.1 (h1 x hx i); have a2 := abs_le.1 (h2 y hy i)
      have a3 := abs_le.1 (h3 z hz i)
      rw [abs_le]; constructor <;> linarith
  · intro x hx x' hx' hd
    funext i
    have := hb ((x - x') i) ?_ (by simpa using hd i)
    · simpa [sub_eq_zero] using this
    · simp only [Pi.sub_apply]; push_cast
      have a1 := abs_le.1 (h1 x hx i); have a2 := abs_le.1 (h1 x' hx' i)
      rw [abs_le]; constructor <;> linarith
  · intro x hx x' hx' hd
    funext i
    have hd' : (M : ℤ) ∣ (x - x') i := by
      have := hd i
      simp only [Pi.smul_apply, smul_eq_mul] at this
      exact hcop.dvd_of_dvd_mul_left this
    have := hb ((x - x') i) ?_ hd'
    · simpa [sub_eq_zero] using this
    · simp only [Pi.sub_apply]; push_cast
      have a1 := abs_le.1 (h2 x hx i); have a2 := abs_le.1 (h2 x' hx' i)
      rw [abs_le]; constructor <;> linarith
  · intro x hx x' hx' hd
    funext i
    have hd' : (M : ℤ) ∣ (x - x') i := by
      have := hd i
      simp only [Pi.smul_apply, smul_eq_mul, neg_one_mul, dvd_neg] at this
      exact this
    have := hb ((x - x') i) ?_ hd'
    · simpa [sub_eq_zero] using this
    · simp only [Pi.sub_apply]; push_cast
      have a1 := abs_le.1 (h3 x hx i); have a2 := abs_le.1 (h3 x' hx' i)
      rw [abs_le]; constructor <;> linarith

/-- `‖f‖₂ ≤ √#A · B` when `|f| ≤ B` on `A`. -/
lemma l2_le (A : Finset (ι → ℤ)) (f : (ι → ℤ) → ℝ) (B : ℝ) (hB : ∀ w ∈ A, |f w| ≤ B) :
    l2 A f ≤ Real.sqrt A.card * B := by
  have hB0 : ∀ w ∈ A, 0 ≤ B := fun w hw => (abs_nonneg _).trans (hB w hw)
  rcases A.eq_empty_or_nonempty with rfl | ⟨w0, hw0⟩
  · simp [l2]
  have hB0' := hB0 w0 hw0
  unfold l2
  rw [← Real.sqrt_sq hB0', ← Real.sqrt_mul (Nat.cast_nonneg _)]
  apply Real.sqrt_le_sqrt
  calc ∑ x ∈ A, f x ^ 2 ≤ ∑ _x ∈ A, B ^ 2 := Finset.sum_le_sum fun x hx => by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hB x hx) 2
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

end Fourier

end ManinKP.PrimeAP3

namespace ManinKP.PrimeAP3

open NumberField Module Finset

section Count

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `tcount` as a double sum when `A₃` contains every `x + 2y`. -/
lemma tcount_eq_double (A₁ A₂ A₃ : Finset (ι → ℤ)) (f₁ f₂ f₃ : (ι → ℤ) → ℝ)
    (h : ∀ x ∈ A₁, ∀ y ∈ A₂, x + (2 : ℤ) • y ∈ A₃) :
    tcount A₁ A₂ A₃ f₁ f₂ f₃ = ∑ x ∈ A₁, ∑ y ∈ A₂, f₁ x * f₂ y * f₃ (x + (2 : ℤ) • y) := by
  unfold tcount
  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
  rw [Finset.sum_ite_eq A₃ (x + (2 : ℤ) • y), if_pos (h x hx y hy)]

/-- If every nonzero term has a "bad" coordinate, the count is bounded by the bad sets. -/
lemma tcount_le_bad (A₁ A₂ A₃ : Finset (ι → ℤ)) (f₁ f₂ f₃ : (ι → ℤ) → ℝ)
    (h : ∀ x ∈ A₁, ∀ y ∈ A₂, x + (2 : ℤ) • y ∈ A₃) (B : ℝ) (hB : 0 ≤ B)
    (hf₁ : ∀ x ∈ A₁, 0 ≤ f₁ x ∧ f₁ x ≤ B) (hf₂ : ∀ x ∈ A₂, 0 ≤ f₂ x ∧ f₂ x ≤ B)
    (hf₃ : ∀ x ∈ A₃, 0 ≤ f₃ x ∧ f₃ x ≤ B)
    (P₁ P₂ P₃ : (ι → ℤ) → Prop) [DecidablePred P₁] [DecidablePred P₂] [DecidablePred P₃]
    (hbad : ∀ x ∈ A₁, ∀ y ∈ A₂, f₁ x * f₂ y * f₃ (x + (2 : ℤ) • y) ≠ 0 →
      P₁ x ∨ P₂ y ∨ P₃ (x + (2 : ℤ) • y)) :
    tcount A₁ A₂ A₃ f₁ f₂ f₃ ≤
      B ^ 3 * (((A₁.filter P₁).card * A₂.card + A₁.card * (A₂.filter P₂).card +
        (A₃.filter P₃).card * A₂.card : ℕ) : ℝ) := by
  rw [tcount_eq_double A₁ A₂ A₃ f₁ f₂ f₃ h]
  have hpt : ∀ x ∈ A₁, ∀ y ∈ A₂, f₁ x * f₂ y * f₃ (x + (2 : ℤ) • y) ≤
      B ^ 3 * ((if P₁ x then 1 else 0) + (if P₂ y then 1 else 0) +
        (if P₃ (x + (2 : ℤ) • y) then 1 else 0)) := by
    intro x hx y hy
    by_cases h0 : f₁ x * f₂ y * f₃ (x + (2 : ℤ) • y) = 0
    · rw [h0]; positivity
    have hle : f₁ x * f₂ y * f₃ (x + (2 : ℤ) • y) ≤ B ^ 3 := by
      have h3 := h x hx y hy
      have := mul_le_mul (mul_le_mul (hf₁ x hx).2 (hf₂ y hy).2 (hf₂ y hy).1 hB) (hf₃ _ h3).2
        (hf₃ _ h3).1
        (by positivity)
      linarith [show B * B * B = B ^ 3 by ring]
    have h1 : (1 : ℝ) ≤ (if P₁ x then 1 else 0) + (if P₂ y then 1 else 0) +
        (if P₃ (x + (2 : ℤ) • y) then 1 else 0) := by
      rcases hbad x hx y hy h0 with h | h | h <;> simp only [h, if_true] <;> split_ifs <;> norm_num
    nlinarith [pow_nonneg hB 3]
  calc ∑ x ∈ A₁, ∑ y ∈ A₂, f₁ x * f₂ y * f₃ (x + (2 : ℤ) • y)
      ≤ ∑ x ∈ A₁, ∑ y ∈ A₂, B ^ 3 * ((if P₁ x then 1 else 0) + (if P₂ y then 1 else 0) +
        (if P₃ (x + (2 : ℤ) • y) then (1 : ℝ) else 0)) :=
        Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => hpt x hx y hy
    _ = B ^ 3 * (∑ x ∈ A₁, ∑ y ∈ A₂, (if P₁ x then (1 : ℝ) else 0) +
          ∑ x ∈ A₁, ∑ y ∈ A₂, (if P₂ y then (1 : ℝ) else 0) +
          ∑ y ∈ A₂, ∑ x ∈ A₁, (if P₃ (x + (2 : ℤ) • y) then (1 : ℝ) else 0)) := by
        rw [Finset.sum_comm (s := A₂) (t := A₁)
          (f := fun y x => if P₃ (x + (2 : ℤ) • y) then (1 : ℝ) else 0)]
        simp only [← Finset.sum_add_distrib]
        simp only [Finset.mul_sum]
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hB 3)
        push_cast
        have e1 : ∑ x ∈ A₁, ∑ y ∈ A₂, (if P₁ x then (1 : ℝ) else 0) =
            ((A₁.filter P₁).card : ℝ) * A₂.card := by
          simp only [Finset.sum_const, nsmul_eq_mul, Finset.sum_boole]
          rw [← Finset.mul_sum, Finset.sum_boole, mul_comm]
        have e2 : ∑ x ∈ A₁, ∑ y ∈ A₂, (if P₂ y then (1 : ℝ) else 0) =
            (A₁.card : ℝ) * (A₂.filter P₂).card := by
          rw [Finset.sum_const, Finset.sum_boole, nsmul_eq_mul]
        have e3 : ∑ y ∈ A₂, ∑ x ∈ A₁, (if P₃ (x + (2 : ℤ) • y) then (1 : ℝ) else 0) ≤
            ((A₃.filter P₃).card : ℝ) * A₂.card := by
          rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
          refine Finset.sum_le_sum fun y hy => ?_
          rw [Finset.sum_boole]
          have : ((A₁.filter fun x => P₃ (x + (2 : ℤ) • y)).card : ℝ) ≤ (A₃.filter P₃).card := by
            exact_mod_cast Finset.card_le_card_of_injOn (fun x => x + (2 : ℤ) • y)
              (fun x hx => by
                obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
                exact Finset.mem_filter.2 ⟨h x hx1 y hy, hx2⟩)
              (fun x _ x' _ hxx' => by simpa using hxx')
          simpa using this
        linarith

end Count

end ManinKP.PrimeAP3

namespace ManinKP.PrimeAP3

open NumberField Module Finset

section Weights

variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]

open Classical in
/-- Class-restricted coordinate weight `w ↦ 1_{InClass}(el w) · F(el w)`. -/
noncomputable def clsW (b : Basis ι ℤ (𝓞 K)) (I 𝔮 : Ideal (𝓞 K)) (c : 𝓞 K) (F : 𝓞 K → ℝ)
    (w : ι → ℤ) : ℝ :=
  if InClass I 𝔮 c (el b w) then F (el b w) else 0

lemma clsW_sub (b : Basis ι ℤ (𝓞 K)) (I 𝔮 : Ideal (𝓞 K)) (c : 𝓞 K) (F G : 𝓞 K → ℝ) :
    (fun w => clsW b I 𝔮 c F w - clsW b I 𝔮 c G w) =
      fun w => open Classical in
        if InClass I 𝔮 c (el b w) then (F (el b w) - G (el b w)) else 0 := by
  funext w; unfold clsW; split_ifs <;> ring

/-- **Kai's bound for every Fourier coefficient of a class-restricted coordinate box.** -/
theorem kai_FT_bound (hK : KaiCor92U2) (b : Basis ι ℤ (𝓞 K)) (I 𝔪 : Ideal (𝓞 K))
    (hI : I ≠ ⊥) (h𝔪 : 𝔪 ≠ ⊥) (A : ℝ) (hA : 1 < A) :
    ∃ C₀ C N₀ : ℝ, 0 < C₀ ∧ 0 ≤ C ∧ ∀ Nb N' : ℝ, 0 ≤ Nb → C₀ * Nb ≤ N' → N₀ ≤ N' →
      ∀ Q : ℝ, Real.exp (Real.log N' ^ ((1 : ℝ) / 100)) < Q →
        Q < Real.exp (Real.log N' ^ ((1 : ℝ) / 3)) →
      ∀ (c : 𝓞 K) (cen : ι → ℝ) (r : ℝ), 0 ≤ r → (∀ i, |cen i| + r + 1 ≤ Nb) →
      ∀ (M : ℕ), 0 < M → ∀ (k : ℤ) (ξ : ι → ℕ),
        ‖FT M (ibox cen r)
            (fun w => clsW b I 𝔪 c (vonMangoldtA I) w - clsW b I 𝔪 c (cramerA Q I) w) k ξ‖ ≤
          C * N' ^ Fintype.card ι * Real.log N' ^ (-A) := by
  classical
  obtain ⟨C₀, C, N₀, hC₀, hC, hmain⟩ := kai_phase_class hK b I 𝔪 hI h𝔪 A hA
  refine ⟨C₀, C, N₀, hC₀, hC, fun Nb N' hNb hNN' hN₀ Q hQ1 hQ2 c cen r hr hcen M hM k ξ => ?_⟩
  rw [clsW_sub, FT_eq_kaiSum b M hM cen r (InClass I 𝔪 c)
    (fun x => vonMangoldtA I x - cramerA Q I x) k ξ]
  exact hmain Nb N' hNb hNN' hN₀ Q hQ1 hQ2 c (lowB cen r) (upB cen r)
    (boxIn_ibox cen r Nb hr hcen) (fun i => (k * ξ i / M : ℝ))

open Classical in
/-- Proper prime powers in a coordinate box. -/
theorem card_primePow_coord (b : Basis ι ℤ (𝓞 K)) (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 2 ≤ (∑ i, canNorm ((b i : 𝓞 K) : K)) * R →
      ∀ A : Finset (ι → ℤ), (∀ w ∈ A, ∀ i, |(w i : ℝ)| ≤ R) →
      ((A.filter fun w => IsPrimePowGen I (el b w)).card : ℝ) ≤
        C * ((∑ i, canNorm ((b i : 𝓞 K) : K)) * R) ^ ((finrank ℚ K : ℝ) / 2) *
          Real.log ((∑ i, canNorm ((b i : 𝓞 K) : K)) * R) ^ (NumberField.Units.rank K + 1) := by
  classical
  obtain ⟨C, hC, h⟩ := card_primePow_le I hI
  refine ⟨C, hC, fun R hR A hA => ?_⟩
  have himg := h _ hR (A.image (el b)) (fun x hx => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hx
    exact canNorm_el_le b w R (hA w hw))
  refine le_trans ?_ himg
  rw [Finset.filter_image]
  rw [Finset.card_image_of_injective _ (el_injective b)]

/-- `0 ≤ Λ^I(x) ≤ n log(Cb R)` on a coordinate box of radius `R`. -/
lemma clsW_vonMangoldt_bound (b : Basis ι ℤ (𝓞 K)) (I 𝔮 : Ideal (𝓞 K)) (hI : I ≠ ⊥) (c : 𝓞 K)
    (R : ℝ) (hR : 1 ≤ (∑ i, canNorm ((b i : 𝓞 K) : K)) * R) (w : ι → ℤ)
    (hw : ∀ i, |(w i : ℝ)| ≤ R) :
    0 ≤ clsW b I 𝔮 c (vonMangoldtA I) w ∧
      clsW b I 𝔮 c (vonMangoldtA I) w ≤
        finrank ℚ K * Real.log ((∑ i, canNorm ((b i : 𝓞 K) : K)) * R) := by
  have hlog0 : 0 ≤ Real.log ((∑ i, canNorm ((b i : 𝓞 K) : K)) * R) := Real.log_nonneg hR
  unfold clsW
  split_ifs
  · refine ⟨vonMangoldtA_nonneg _ _, (vonMangoldtA_le_log_norm hI _).trans ?_⟩
    have hN := absNorm_span_le (el b w) _ (canNorm_el_le b w R hw)
    rcases Nat.eq_zero_or_pos (Ideal.absNorm (Ideal.span {el b w})) with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]; positivity
    · rw [← Real.log_pow]
      exact Real.log_le_log (by exact_mod_cast h0) hN
  · exact ⟨le_rfl, by positivity⟩

lemma clsW_cramer_bound (b : Basis ι ℤ (𝓞 K)) (hn : 1 ≤ Fintype.card ι) (I 𝔮 : Ideal (𝓞 K))
    (c : 𝓞 K) (K₀ : ℕ) (Q : ℝ) (hQ : Q ≤ 2 ^ K₀) (w : ι → ℤ) :
    0 ≤ clsW b I 𝔮 c (cramerA Q I) w ∧
      clsW b I 𝔮 c (cramerA Q I) w ≤ (dedekindZeta_residue K)⁻¹ *
        (((2 * Fintype.card ι : ℝ) ^ Fintype.card ι) ^ (2 * Fintype.card ι) *
          Real.exp (Fintype.card ι * (8 * (1 + Real.log K₀)))) := by
  have hres := dedekindZeta_residue_pos K
  unfold clsW
  split_ifs
  · exact ⟨cramerA_nonneg _ _ _, cramerA_le b hn K₀ Q hQ _ _⟩
  · exact ⟨le_rfl, by positivity⟩

end Weights

end ManinKP.PrimeAP3

namespace ManinKP.PrimeAP3

open NumberField Module Finset Filter

section Asymp

/-- `K₁ (log N)^e / N^{n/2} + K₂ / log N → 0`. -/
lemma eventually_small (n : ℕ) (hn : 1 ≤ n) (K₁ K₂ c₀ e : ℝ) (hc₀ : 0 < c₀) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      K₁ * (Real.log N ^ e / N ^ ((n : ℝ) / 2)) + K₂ / Real.log N < c₀ := by
  have h1 : Tendsto (fun N : ℝ => Real.log N ^ e / N ^ ((n : ℝ) / 2)) atTop (nhds 0) :=
    (isLittleO_log_rpow_rpow_atTop e (by positivity : (0 : ℝ) < (n : ℝ) / 2)).tendsto_div_nhds_zero
  have h2 : Tendsto (fun N : ℝ => (Real.log N)⁻¹) atTop (nhds 0) :=
    Real.tendsto_log_atTop.inv_tendsto_atTop
  have h3 : Tendsto (fun N : ℝ => K₁ * (Real.log N ^ e / N ^ ((n : ℝ) / 2)) + K₂ / Real.log N)
      atTop (nhds 0) := by
    have := (h1.const_mul K₁).add (h2.const_mul K₂)
    simpa [div_eq_mul_inv] using this
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (h3.eventually (gt_mem_nhds hc₀))
  exact ⟨N₀, hN₀⟩

lemma one_lt_log_eventually : ∀ N : ℝ, Real.exp 2 ≤ N → 1 < Real.log N := by
  intro N hN
  have := Real.log_le_log (Real.exp_pos 2) hN
  rw [Real.log_exp] at this; linarith

/-- The final comparison of the main term with the two error terms. -/
lemma eventually_final (n : ℕ) (hn : 1 ≤ n) (K₁ K₂ c₀ C' : ℝ) (e : ℕ) (hc₀ : 0 < c₀) :
    ∃ N₀ : ℝ, 1 ≤ N₀ ∧ ∀ N : ℝ, N₀ ≤ N →
      K₁ * (N ^ ((n : ℝ) / 2) * N ^ n) * Real.log N ^ e +
          K₂ * N ^ (2 * n) * Real.log N ^ (-C' - 1) <
        c₀ * N ^ (2 * n) * Real.log N ^ (-C') := by
  obtain ⟨N₀, hN₀⟩ := eventually_small n hn K₁ K₂ c₀ ((e : ℝ) + C') hc₀
  refine ⟨max N₀ (Real.exp 2), le_trans (by linarith [Real.add_one_le_exp (2 : ℝ)]) (le_max_right _ _),
    fun N hN => ?_⟩
  have hS := hN₀ N (le_trans (le_max_left _ _) hN)
  have hL := one_lt_log_eventually N (le_trans (le_max_right _ _) hN)
  have hNpos : 0 < N := lt_of_lt_of_le (Real.exp_pos 2) (le_trans (le_max_right _ _) hN)
  set L := Real.log N with hLdef
  have hLpos : 0 < L := by linarith
  have hP : 0 < N ^ (2 * n) * L ^ (-C') := by positivity
  have hsq : N ^ (2 * n) = (N ^ ((n : ℝ) / 2) * N ^ n) * N ^ ((n : ℝ) / 2) := by
    rw [mul_comm (N ^ ((n : ℝ) / 2) * N ^ n), ← mul_assoc, ← Real.rpow_add hNpos,
      add_halves, Real.rpow_natCast, ← pow_add]
    ring_nf
  have hLe : L ^ ((e : ℝ) + C') = L ^ e * L ^ C' := by
    rw [Real.rpow_add hLpos, Real.rpow_natCast]
  have hLn : L ^ (-C') = (L ^ C')⁻¹ := Real.rpow_neg hLpos.le _
  have hL1 : L ^ (-C' - 1) = (L ^ C')⁻¹ / L := by
    rw [Real.rpow_sub hLpos, Real.rpow_one, hLn]
  have key : K₁ * (N ^ ((n : ℝ) / 2) * N ^ n) * L ^ e + K₂ * N ^ (2 * n) * L ^ (-C' - 1) =
      (N ^ (2 * n) * L ^ (-C')) *
        (K₁ * (L ^ ((e : ℝ) + C') / N ^ ((n : ℝ) / 2)) + K₂ / L) := by
    have ha : 0 < N ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos hNpos _
    have hl : 0 < L ^ C' := Real.rpow_pos_of_pos hLpos _
    rw [hL1, hLe, hLn, hsq]
    field_simp
  rw [key]
  calc _ < (N ^ (2 * n) * L ^ (-C')) * c₀ := mul_lt_mul_of_pos_left hS hP
    _ = _ := by ring

end Asymp

end ManinKP.PrimeAP3

namespace ManinKP.PrimeAP3

open NumberField Module Finset Filter

/-- **(T4) The Cramér-model count of the pattern `x, y, x + 2y`**: in the boxes around `N u`,
`N v` (half-width `δ N`) and the prescribed classes, the Cramér-weighted count is at least
`c₀ N^{2n} (log N)^{-C}` for `2 ≤ Q ≤ exp((log N)^{1/2})`. (Brun's pure sieve with odd
Bonferroni truncation, lattice-point counts in boxes, local densities via CRT.) -/
def CramerTripleLower : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℤ (𝓞 K)) (D 𝔪 : Ideal (𝓞 K)) (k : ℕ) (I 𝔪c : Fin 3 → Ideal (𝓞 K))
    (c : Fin 3 → 𝓞 K), D ≠ ⊥ → 𝔪 ≠ ⊥ →
    (∀ j, I j ≠ ⊥ ∧ D * 𝔪 ^ k ≤ I j ∧ 𝔪 ^ k * I j ≤ D) →
    (∀ j, 𝔪c j ≤ 𝔪 ∧ 𝔪 ^ k ≤ 𝔪c j) →
    (∀ j, c j ∈ I j ∧ IsGenerator (I j) (𝔪c j) (c j)) →
    (∀ x y : 𝓞 K, InClass (I 0) (𝔪c 0) (c 0) x → InClass (I 1) (𝔪c 1) (c 1) y →
      InClass (I 2) (𝔪c 2) (c 2) (x + 2 * y)) →
    ∀ (u v : ι → ℝ) (δ : ℝ), 0 < δ → ∃ c₀ C N₀ : ℝ, 0 < c₀ ∧ ∀ N : ℝ, N₀ ≤ N →
      ∀ Q : ℝ, 2 ≤ Q → Q ≤ Real.exp (Real.log N ^ ((1 : ℝ) / 2)) →
      c₀ * N ^ (2 * Fintype.card ι) * Real.log N ^ (-C) ≤
        tcount (ibox (N • u) (δ * N)) (ibox (N • v) (δ * N))
          (ibox (N • (u + (2 : ℝ) • v)) (3 * δ * N))
          (clsW b (I 0) (𝔪c 0) (c 0) (cramerA Q (I 0)))
          (clsW b (I 1) (𝔪c 1) (c 1) (cramerA Q (I 1)))
          (clsW b (I 2) (𝔪c 2) (c 2) (cramerA Q (I 2)))

end ManinKP.PrimeAP3

namespace ManinKP.PrimeAP3

open NumberField Module Finset Filter

section Geometry

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma abs_le_of_mem_ibox {cen : ι → ℝ} {r : ℝ} {w : ι → ℤ} (hw : w ∈ ibox cen r) (R : ℝ)
    (hR : ∀ i, |cen i| + r + 1 ≤ R) (i : ι) : |(w i : ℝ)| ≤ R := by
  have h := (mem_ibox cen r w).1 hw i
  have := abs_sub_abs_le_abs_sub (w i : ℝ) (cen i)
  linarith [hR i]

lemma add_two_mem_ibox (N δ : ℝ) (u v : ι → ℝ) (x y : ι → ℤ) (hx : x ∈ ibox (N • u) (δ * N))
    (hy : y ∈ ibox (N • v) (δ * N)) :
    x + (2 : ℤ) • y ∈ ibox (N • (u + (2 : ℝ) • v)) (3 * δ * N) := by
  rw [mem_ibox] at *
  intro i
  have h1 := hx i; have h2 := hy i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
  push_cast
  have : (x i : ℝ) + 2 * y i - N * (u i + 2 * v i) = ((x i : ℝ) - N * u i) + 2 * ((y i : ℝ) - N * v i) := by
    ring
  rw [this]
  calc _ ≤ |(x i : ℝ) - N * u i| + |2 * ((y i : ℝ) - N * v i)| := abs_add_le _ _
    _ ≤ δ * N + 2 * (δ * N) := by
        rw [abs_mul, abs_two]; linarith
    _ = 3 * δ * N := by ring

/-- The coordinate radius bounding all three boxes. -/
noncomputable def radK (u v : ι → ℝ) (δ : ℝ) : ℝ := ∑ i, (|u i| + 2 * |v i|) + 3 * δ + 1

lemma radK_bounds (u v : ι → ℝ) (δ N : ℝ) (hδ : 0 < δ) (hN : 1 ≤ N) (i : ι) :
    |(N • u) i| + δ * N + 1 ≤ radK u v δ * N ∧ |(N • v) i| + δ * N + 1 ≤ radK u v δ * N ∧
      |(N • (u + (2 : ℝ) • v)) i| + 3 * δ * N + 1 ≤ radK u v δ * N := by
  have hS : |u i| + 2 * |v i| ≤ ∑ j, (|u j| + 2 * |v j|) :=
    Finset.single_le_sum (f := fun j => |u j| + 2 * |v j|) (fun j _ => by positivity)
      (Finset.mem_univ i)
  have hN0 : 0 ≤ N := by linarith
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, abs_mul, abs_of_nonneg hN0]
  unfold radK
  have hv := abs_nonneg (v i); have hu := abs_nonneg (u i)
  have h2 : |u i + 2 * v i| ≤ |u i| + 2 * |v i| := by
    calc _ ≤ |u i| + |2 * v i| := abs_add_le _ _
      _ = _ := by rw [abs_mul, abs_two]
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

lemma one_le_radK (u v : ι → ℝ) (δ : ℝ) (hδ : 0 < δ) : 1 ≤ radK u v δ := by
  unfold radK
  have : 0 ≤ ∑ i, (|u i| + 2 * |v i|) := Finset.sum_nonneg fun i _ => by positivity
  linarith

end Geometry

section Qfacts

lemma rpow_tenth_facts (L' L : ℝ) (hL'1 : 1 < L') (hLL' : L ≤ L') (hL'2 : L' ≤ 2 * L)
    (hL2 : 2 ≤ L) :
    L' ^ ((1 : ℝ) / 100) < L' ^ ((1 : ℝ) / 10) ∧ L' ^ ((1 : ℝ) / 10) < L' ^ ((1 : ℝ) / 3) ∧
      1 ≤ L' ^ ((1 : ℝ) / 10) ∧ L' ^ ((1 : ℝ) / 10) ≤ L ^ ((1 : ℝ) / 2) ∧
      L' ^ ((1 : ℝ) / 10) ≤ L' := by
  have hL0 : 0 < L := by linarith
  refine ⟨Real.rpow_lt_rpow_of_exponent_lt hL'1 (by norm_num),
    Real.rpow_lt_rpow_of_exponent_lt hL'1 (by norm_num),
    Real.one_le_rpow hL'1.le (by norm_num), ?_, ?_⟩
  · calc L' ^ ((1 : ℝ) / 10) ≤ (L * L) ^ ((1 : ℝ) / 10) :=
          Real.rpow_le_rpow (by linarith) (by nlinarith) (by norm_num)
      _ = L ^ ((1 : ℝ) / 5) := by
          rw [← sq, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; norm_num
      _ ≤ L ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  · calc L' ^ ((1 : ℝ) / 10) ≤ L' ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hL'1.le (by norm_num)
      _ = L' := Real.rpow_one _

end Qfacts

end ManinKP.PrimeAP3
namespace ManinKP.PrimeAP3

open NumberField Module Finset Filter

section Main

lemma canNorm_basis_sum_pos {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : Basis ι ℤ (𝓞 K)) (hn : 1 ≤ Fintype.card ι) :
    0 < ∑ i, canNorm ((b i : 𝓞 K) : K) := by
  obtain ⟨i⟩ : Nonempty ι := Fintype.card_pos_iff.1 hn
  have hpos : 0 < canNorm ((b i : 𝓞 K) : K) := by
    obtain ⟨w⟩ : Nonempty (InfinitePlace K) := inferInstance
    have h1 := place_le_canNorm w ((b i : 𝓞 K) : K)
    have h2 : ((b i : 𝓞 K) : K) ≠ 0 := by
      have := b.ne_zero i
      exact_mod_cast this
    exact lt_of_lt_of_le (w.pos_iff.2 h2) h1
  exact lt_of_lt_of_le hpos (Finset.single_le_sum (f := fun j => canNorm ((b j : 𝓞 K) : K))
    (fun j _ => canNorm_nonneg _) (Finset.mem_univ i))

end Main

end ManinKP.PrimeAP3

end

section

/-! # Lane P4f-2: T4 from the unweighted sieve count

`cramerTripleLower_of_count`: the P4f-2 T4 INTERFACE count (`SieveTripleLower`, stated inline)
implies `CramerTripleLower`, since `cramerA ≥ (res ζ_K)⁻¹` on its support. No sorry, no new axioms.
-/

namespace ManinKP.PrimeAP3

open NumberField Module Finset

section Glue

open Classical in
/-- **T4 from the unweighted sieve count.** The hypothesis is `SieveTripleLower` of the
P4f-2 T4 INTERFACE (with `SieveAdm` inlined): on its support `cramerA` is at least
`(res ζ_K)⁻¹`, so the Cramér-weighted count dominates `(res ζ_K)⁻³` times the number of
admissible pairs. -/
theorem cramerTripleLower_of_count
    (hS : ∀ (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
      (b : Basis ι ℤ (𝓞 K)) (D 𝔪 : Ideal (𝓞 K)) (k : ℕ) (I 𝔪c : Fin 3 → Ideal (𝓞 K))
      (c : Fin 3 → 𝓞 K), D ≠ ⊥ → 𝔪 ≠ ⊥ →
      (∀ j, I j ≠ ⊥ ∧ D * 𝔪 ^ k ≤ I j ∧ 𝔪 ^ k * I j ≤ D) →
      (∀ j, 𝔪c j ≤ 𝔪 ∧ 𝔪 ^ k ≤ 𝔪c j) →
      (∀ j, c j ∈ I j ∧ IsGenerator (I j) (𝔪c j) (c j)) →
      (∀ x y : 𝓞 K, InClass (I 0) (𝔪c 0) (c 0) x → InClass (I 1) (𝔪c 1) (c 1) y →
        InClass (I 2) (𝔪c 2) (c 2) (x + 2 * y)) →
      ∀ (u v : ι → ℝ) (δ : ℝ), 0 < δ → ∃ c₀ C N₀ : ℝ, 0 < c₀ ∧ ∀ N : ℝ, N₀ ≤ N →
        ∀ Q : ℝ, 2 ≤ Q → Q ≤ Real.exp (Real.log N ^ ((1 : ℝ) / 2)) →
        c₀ * N ^ (2 * Fintype.card ι) * Real.log N ^ (-C) ≤
          (((ibox (N • u) (δ * N) ×ˢ ibox (N • v) (δ * N)).filter fun p : (ι → ℤ) × (ι → ℤ) =>
            (InClass (I 0) (𝔪c 0) (c 0) (el b p.1) ∧ Ideal.span {el b p.1} ⊔
              Ideal.span {((primorialLt Q : ℕ) : 𝓞 K)} * I 0 = I 0) ∧
            (InClass (I 1) (𝔪c 1) (c 1) (el b p.2) ∧ Ideal.span {el b p.2} ⊔
              Ideal.span {((primorialLt Q : ℕ) : 𝓞 K)} * I 1 = I 1) ∧
            (InClass (I 2) (𝔪c 2) (c 2) (el b p.1 + 2 * el b p.2) ∧
              Ideal.span {el b p.1 + 2 * el b p.2} ⊔
              Ideal.span {((primorialLt Q : ℕ) : 𝓞 K)} * I 2 = I 2)).card : ℝ)) :
    CramerTripleLower := by
  classical
  intro K _ _ ι _ _ b D 𝔪 k I 𝔪c c hD h𝔪 hI h𝔪c hc hcls u v δ hδ
  obtain ⟨c₀, C, N₀, hc₀, h⟩ := hS K b D 𝔪 k I 𝔪c c hD h𝔪 hI h𝔪c hc hcls u v δ hδ
  set r := (dedekindZeta_residue K)⁻¹ with hrdef
  have hr : 0 < r := inv_pos.2 (dedekindZeta_residue_pos K)
  refine ⟨r ^ 3 * c₀, C, N₀, by positivity, fun N hN Q hQ2 hQ => ?_⟩
  have hcnt := h N hN Q hQ2 hQ
  have hlow : ∀ (j : Fin 3) (w : ι → ℤ),
      0 ≤ clsW b (I j) (𝔪c j) (c j) (cramerA Q (I j)) w ∧
      (InClass (I j) (𝔪c j) (c j) (el b w) ∧ Ideal.span {el b w} ⊔
          Ideal.span {((primorialLt Q : ℕ) : 𝓞 K)} * I j = I j →
        r ≤ clsW b (I j) (𝔪c j) (c j) (cramerA Q (I j)) w) := by
    intro j w
    unfold clsW
    split_ifs with h1
    · exact ⟨cramerA_nonneg _ _ _, fun h2 => res_inv_le_cramerA b Q _ _ h2.2⟩
    · exact ⟨le_rfl, fun h2 => absurd h2.1 h1⟩
  rw [tcount_eq_double _ _ _ _ _ _ (fun x hx y hy => add_two_mem_ibox N δ u v x y hx hy)]
  calc r ^ 3 * c₀ * N ^ (2 * Fintype.card ι) * Real.log N ^ (-C)
      = r ^ 3 * (c₀ * N ^ (2 * Fintype.card ι) * Real.log N ^ (-C)) := by ring
    _ ≤ ∑ _p ∈ ((ibox (N • u) (δ * N) ×ˢ ibox (N • v) (δ * N)).filter fun p : (ι → ℤ) × (ι → ℤ) =>
            (InClass (I 0) (𝔪c 0) (c 0) (el b p.1) ∧ Ideal.span {el b p.1} ⊔
              Ideal.span {((primorialLt Q : ℕ) : 𝓞 K)} * I 0 = I 0) ∧
            (InClass (I 1) (𝔪c 1) (c 1) (el b p.2) ∧ Ideal.span {el b p.2} ⊔
              Ideal.span {((primorialLt Q : ℕ) : 𝓞 K)} * I 1 = I 1) ∧
            (InClass (I 2) (𝔪c 2) (c 2) (el b p.1 + 2 * el b p.2) ∧
              Ideal.span {el b p.1 + 2 * el b p.2} ⊔
              Ideal.span {((primorialLt Q : ℕ) : 𝓞 K)} * I 2 = I 2)), r ^ 3 := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have := mul_le_mul_of_nonneg_left hcnt (le_of_lt (pow_pos hr 3)); linarith
    _ ≤ ∑ p ∈ ibox (N • u) (δ * N) ×ˢ ibox (N • v) (δ * N),
          clsW b (I 0) (𝔪c 0) (c 0) (cramerA Q (I 0)) p.1 *
            clsW b (I 1) (𝔪c 1) (c 1) (cramerA Q (I 1)) p.2 *
            clsW b (I 2) (𝔪c 2) (c 2) (cramerA Q (I 2)) (p.1 + (2 : ℤ) • p.2) := by
        rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun p _ => ?_
        split_ifs with hadm
        · obtain ⟨a0, a1, a2⟩ := hadm
          have e0 := (hlow 0 p.1).2 a0
          have e1 := (hlow 1 p.2).2 a1
          have e2 := (hlow 2 (p.1 + (2 : ℤ) • p.2)).2 (by rw [el_add_two]; exact a2)
          calc r ^ 3 = r * r * r := by ring
            _ ≤ _ := mul_le_mul (mul_le_mul e0 e1 hr.le (le_trans hr.le e0)) e2 hr.le
                (mul_nonneg (le_trans hr.le e0) (le_trans hr.le e1))
        · exact mul_nonneg (mul_nonneg (hlow 0 _).1 (hlow 1 _).1) (hlow 2 _).1
    _ = _ := by rw [Finset.sum_product]

end Glue

end ManinKP.PrimeAP3

end
