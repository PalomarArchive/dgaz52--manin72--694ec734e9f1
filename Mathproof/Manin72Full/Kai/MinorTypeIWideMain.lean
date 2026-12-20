module

public import Mathproof.Manin72Full.Kai.MinorTypeIBad
public import Mathproof.Manin72Full.Kai.TypeIIIdealFinal

@[expose] public section

namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField Module Finset
open scoped nonZeroDivisors

open Classical in
/-- **Type I count, `N^{n/2}` range.** -/
def TypeICountHalf : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (CK : ℝ), 1 < CK → ∀ (a : Ideal (𝓞 K)), a ≠ ⊥ → ∀ (β : Basis ι ℤ a),
    NormLengthCompatible CK β → ∀ A : ℝ, 0 < A → ∃ B C N₀ : ℝ, 0 < B ∧ ∀ N : ℝ, N₀ ≤ N →
      ∀ U : ℝ, U ^ 2 ≤ (N * Real.log N ^ (-B)) ^ Fintype.card ι →
      ∀ θ : ι → ℝ, ¬ MajorArc (Real.log N ^ B) N θ →
      ∃ T : Ideal (𝓞 K) → ℝ,
        (∀ d ∈ idealsNormLe K U, ∀ S : Set (ι → ℝ), Convex ℝ S →
          ‖∑ v ∈ (boxPts N S 1 0).filter (fun v => pt β v ∈ d * a), eC (dot θ v)‖ ≤ T d) ∧
        ∑ d ∈ idealsNormLe K U, T d ≤ C * N ^ Fintype.card ι * Real.log N ^ (-A)

section Aux

variable {K : Type*} [Field K] [NumberField K]

/-- `x_𝔡^n = κ^n F^n / N𝔡`. -/
lemma xd_pow {a d : Ideal (𝓞 K)} (ha : a ≠ ⊥) (hd : d ≠ ⊥) (κ F : ℝ) :
    (κ * F * ((Ideal.absNorm a : ℝ) ^ ((1 : ℝ) / finrank ℚ K) /
      (Ideal.absNorm (d * a) : ℝ) ^ ((1 : ℝ) / finrank ℚ K))) ^ finrank ℚ K =
      κ ^ finrank ℚ K * F ^ finrank ℚ K / Ideal.absNorm d := by
  have hn : finrank ℚ K ≠ 0 := Module.finrank_pos.ne'
  have hNa : (0 : ℝ) < Ideal.absNorm a := by exact_mod_cast absNorm_pos ha
  have hNd : (0 : ℝ) < Ideal.absNorm d := by exact_mod_cast absNorm_pos hd
  rw [mul_pow, div_pow, one_div, Real.rpow_inv_natCast_pow hNa.le hn,
    Real.rpow_inv_natCast_pow (by positivity) hn, map_mul, Nat.cast_mul, mul_pow]
  field_simp

lemma two_ceil_add_one_le {x : ℝ} (hx : 1 ≤ x) : 2 * (⌈x⌉ : ℝ) + 1 ≤ 5 * x := by
  have := Int.ceil_lt_add_one x
  linarith

lemma le_two_ceil_add_one {x : ℝ} (hx : 0 ≤ x) : x ≤ 2 * (⌈x⌉ : ℝ) + 1 := by
  have := Int.le_ceil x
  have h0 : (0 : ℝ) ≤ ⌈x⌉ := by exact_mod_cast Int.ceil_nonneg hx
  linarith

open Classical in
lemma abs_le_floor_of_mem_boxPts {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℝ}
    {S : Set (ι → ℝ)} {v : ι → ℤ} (hv : v ∈ boxPts N S 1 0) (i : ι) : |v i| ≤ ⌊N⌋ := by
  unfold boxPts at hv
  rw [mem_filter, Fintype.mem_piFinset] at hv
  have := hv.1 i
  rw [Finset.mem_Icc] at this
  exact abs_le.mpr this



/-- The colon ideal `{x : x ζ ∈ J}`. -/
noncomputable def colonIdeal (J : Submodule (𝓞 K) K) (ζ : K) : Ideal (𝓞 K) :=
  J.comap (LinearMap.toSpanSingleton (𝓞 K) K ζ)

lemma mem_colonIdeal {J : Submodule (𝓞 K) K} {ζ : K} {x : 𝓞 K} :
    x ∈ colonIdeal J ζ ↔ (x : K) * ζ ∈ J := by
  unfold colonIdeal
  rw [Submodule.mem_comap, LinearMap.toSpanSingleton_apply, Algebra.smul_def]

end Aux

end ManinKP.Kai

/-! # Type I auxiliary inequalities -/

namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField Module Finset

section Aux2

variable {K : Type*} [Field K] [NumberField K]

lemma mem_idealsNormLe' {U : ℝ} {d : Ideal (𝓞 K)} (hd : d ∈ idealsNormLe K U) :
    d ≠ ⊥ ∧ (Ideal.absNorm d : ℝ) ≤ U ∧ 1 ≤ U := by
  unfold idealsNormLe at hd
  rw [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq] at hd
  have h1 : 1 ≤ Ideal.absNorm d := by
    rw [Nat.one_le_iff_ne_zero, Ne, Ideal.absNorm_eq_zero_iff]; exact hd.2
  have hU1 : 1 ≤ ⌊U⌋₊ := h1.trans hd.1
  have hU : 1 ≤ U := by
    have := Nat.floor_pos.mp hU1
    exact this
  exact ⟨hd.2, (Nat.le_floor_iff (by linarith)).mp hd.1, hU⟩

lemma mul_rpow_neg_succ {ℓ : ℝ} (hℓ : 0 < ℓ) (A : ℝ) :
    ℓ * ℓ ^ (-(A + 1)) = ℓ ^ (-A) := by
  rw [show ℓ ^ (-A) = ℓ ^ ((1 : ℝ) + -(A + 1)) by congr 1; ring, Real.rpow_add hℓ, Real.rpow_one]

end Aux2

end ManinKP.Kai


/-! # F12: the Type I count in the range `U² ≤ N^n (log N)^c` — statement and the packing step

`TypeICountWide` is `TypeICountHalf` (K3) with the range of moduli widened by a log power:
`U² ≤ N^n (log N)^c` for an arbitrary fixed `c ≥ 0`, with `B = B(A, c)`.

In K3's range all bad ideals share ONE dual approximant. In the wide range there may be several,
but they are `s`-separated with `s ≍ 1/(N (log N)^c)` and all lie within `E ≍ (log N)^{A+1}/N` of
`θ`, so there are at most `(2E/s+1)^n`, a power of `log N`, of them (`card_le_of_separated`, F2).
Each approximant `x` has its own denominator ideal `𝔮_x` (`approx_denominator`), which contains
every bad `𝔡` with that approximant, and `N𝔮_x · x ∈ ℤ^n`.

* `approx_denominator`: the colon ideal of one approximant.
* `bad_harmonic_le`: `Σ_{bad 𝔡} 1/N𝔡 ≤ (2E/s+1)^n · Q⁻¹ · Σ_{N𝔢 ≤ U} 1/N𝔢`, where `Q` is a lower
  bound for the norm of any denominator ideal of a rational point within `E` of `θ`.
-/

namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField Module Finset
open scoped nonZeroDivisors

open Classical in
/-- **Type I count, range `U² ≤ N^n (log N)^c`.** -/
def TypeICountWide : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (CK : ℝ), 1 < CK → ∀ (a : Ideal (𝓞 K)), a ≠ ⊥ → ∀ (β : Basis ι ℤ a),
    NormLengthCompatible CK β → ∀ A : ℝ, 0 < A → ∀ c : ℝ, 0 ≤ c →
    ∃ B C N₀ : ℝ, 0 < B ∧ ∀ N : ℝ, N₀ ≤ N →
      ∀ U : ℝ, U ^ 2 ≤ N ^ Fintype.card ι * Real.log N ^ c →
      ∀ θ : ι → ℝ, ¬ MajorArc (Real.log N ^ B) N θ →
      ∃ T : Ideal (𝓞 K) → ℝ,
        (∀ d ∈ idealsNormLe K U, ∀ S : Set (ι → ℝ), Convex ℝ S →
          ‖∑ v ∈ (boxPts N S 1 0).filter (fun v => pt β v ∈ d * a), eC (dot θ v)‖ ≤ T d) ∧
        ∑ d ∈ idealsNormLe K U, T d ≤ C * N ^ Fintype.card ι * Real.log N ^ (-A)

section Wide

variable {K : Type*} [Field K] [NumberField K]

local notation "FI" => FractionalIdeal (𝓞 K)⁰ K

/-- **Denominator ideal of one approximant.** For `x0 ∈ ℚ^ι` there is an ideal `𝔮` containing
every `𝔡 ≠ 0` such that `x0` pairs integrally with `𝔡a`, and `N𝔮 · x0 ∈ ℤ^ι`. -/
theorem approx_denominator {ι : Type*} [Fintype ι] [DecidableEq ι] {a : Ideal (𝓞 K)}
    (ha : a ≠ ⊥) (β : Basis ι ℤ a) (x0 : ι → ℚ) :
    ∃ q : Ideal (𝓞 K),
      (∀ d : Ideal (𝓞 K), d ≠ ⊥ →
        (∀ v : ι → ℤ, pt β v ∈ d * a → ∃ z : ℤ, ∑ i, x0 i * (v i : ℚ) = z) → d ≤ q) ∧
      ∀ i, ∃ r : ℤ, (r : ℚ) = (Ideal.absNorm q : ℚ) * x0 i := by
  set ζ := (tvecEquiv β ha).symm x0
  set J : Submodule (𝓞 K) K := (FractionalIdeal.dual ℤ ℚ (a : FI) : Submodule (𝓞 K) K)
  set q := colonIdeal J ζ
  have ha0 : (a : FI) ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr ha
  refine ⟨q, ?_, ?_⟩
  · intro d hd0 hxint y hy
    have hζ := mem_dual_of_dot_int β ha hd0 x0 hxint
    rw [mem_colonIdeal]
    show (y : K) * ζ ∈ FractionalIdeal.dual ℤ ℚ (a : FI)
    rw [mem_dual_iff ha0]
    intro w hw
    obtain ⟨w', hw', rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hw
    have hda0 : ((d * a : Ideal (𝓞 K)) : FI) ≠ 0 :=
      FractionalIdeal.coeIdeal_ne_zero.mpr (mul_ne_zero hd0 ha)
    have := (mem_dual_iff hda0 ζ).mp hζ (algebraMap (𝓞 K) K (y * w'))
      ((FractionalIdeal.mem_coeIdeal _).mpr ⟨y * w', Ideal.mul_mem_mul hy hw', rfl⟩)
    convert this using 2
    rw [map_mul]
    show (y : K) * ζ * (w' : K) = ζ * ((y : K) * (w' : K))
    ring
  · have hNq : ((Ideal.absNorm q : ℕ) : 𝓞 K) ∈ q := Ideal.absNorm_mem q
    rw [mem_colonIdeal] at hNq
    intro i
    have h1 := (mem_dual_iff ha0 _).mp hNq (algebraMap (𝓞 K) K ((β i : a) : 𝓞 K))
      ((FractionalIdeal.mem_coeIdeal _).mpr ⟨_, (β i).2, rfl⟩)
    obtain ⟨r, hr⟩ := h1
    refine ⟨r, ?_⟩
    rw [eq_intCast] at hr
    rw [hr]
    have hx := congrFun (tvec_tvecEquiv_symm β ha x0) i
    rw [tvec_apply] at hx
    rw [← hx]
    have : (((Ideal.absNorm q : ℕ) : 𝓞 K) : K) * ζ * algebraMap (𝓞 K) K ((β i : a) : 𝓞 K) =
        (Ideal.absNorm q : ℚ) • (ζ * (((β i : a) : 𝓞 K) : K)) := by
      rw [Algebra.smul_def]; push_cast; ring
    rw [this, map_smul, smul_eq_mul]

/-- **Harmonic sum over bad ideals, several approximants.** Suppose every `𝔡 ∈ Bd` has a dual
approximant within `E` of `θ`, distinct approximants are `s`-separated (`hsep`), and every
denominator ideal of a rational point within `E` of `θ` has norm `≥ Q`. Then
`Σ_{𝔡 ∈ Bd} 1/N𝔡 ≤ (2E/s+1)^n · Q⁻¹ · Σ_{N𝔢 ≤ U} 1/N𝔢`. -/
theorem bad_harmonic_le {ι : Type*} [Fintype ι] [DecidableEq ι] {a : Ideal (𝓞 K)}
    (ha : a ≠ ⊥) (β : Basis ι ℤ a) {U : ℝ} (hU : 0 ≤ U) (θ : ι → ℝ) {E s Q : ℝ}
    (hE : 0 ≤ E) (hs : 0 < s) (hQ : 0 < Q) (Bd : Finset (Ideal (𝓞 K)))
    (hBd : Bd ⊆ idealsNormLe K U)
    (happrox : ∀ d ∈ Bd, ∃ x : ι → ℚ,
      (∀ v : ι → ℤ, pt β v ∈ d * a → ∃ z : ℤ, ∑ i, x i * (v i : ℚ) = z) ∧
      ∀ i, |θ i - (x i : ℝ)| ≤ E)
    (hsep : (∑ i, s * tvecConst β ha i) ^ finrank ℚ K <
      (((Ideal.absNorm (differentIdeal ℤ (𝓞 K)) : ℝ) * (U * U * Ideal.absNorm a)))⁻¹)
    (hQle : ∀ q : Ideal (𝓞 K), q ≠ ⊥ →
      (∃ r : ι → ℤ, ∀ i, |θ i - (r i : ℝ) / Ideal.absNorm q| ≤ E) →
      Q ≤ Ideal.absNorm q) :
    ∑ d ∈ Bd, ((Ideal.absNorm d : ℝ))⁻¹ ≤ (2 * E / s + 1) ^ Fintype.card ι *
      (Q⁻¹ * ∑ e ∈ idealsNormLe K U, ((Ideal.absNorm e : ℝ))⁻¹) := by
  classical
  have hI : ∀ d ∈ Bd, d ≠ ⊥ ∧ (Ideal.absNorm d : ℝ) ≤ U := fun d hd =>
    ⟨(mem_idealsNormLe' (hBd hd)).1, (mem_idealsNormLe' (hBd hd)).2.1⟩
  have happ' : ∀ d : Ideal (𝓞 K), ∃ x : ι → ℚ, d ∈ Bd →
      (∀ v : ι → ℤ, pt β v ∈ d * a → ∃ z : ℤ, ∑ i, x i * (v i : ℚ) = z) ∧
      ∀ i, |θ i - (x i : ℝ)| ≤ E := by
    intro d
    by_cases h : d ∈ Bd
    · obtain ⟨x, hx⟩ := happrox d h
      exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose xa hxa using happ'
  let g : Ideal (𝓞 K) → ι → ℝ := fun d i => (xa d i : ℝ)
  have hginj : ∀ d d', g d = g d' → xa d = xa d' := by
    intro d d' h
    funext i
    have h2 : (xa d i : ℝ) = (xa d' i : ℝ) := congrFun h i
    exact_mod_cast h2
  have hc : ∀ i, 0 ≤ tvecConst β ha i := fun i => canNorm_nonneg _
  set H : ℝ := ∑ e ∈ idealsNormLe K U, ((Ideal.absNorm e : ℝ))⁻¹ with hH
  have hH0 : 0 ≤ H := sum_nonneg fun _ _ => by positivity
  have hcard : (((Bd.image g).card : ℕ) : ℝ) ≤ (2 * E / s + 1) ^ Fintype.card ι := by
    refine TypeII.card_le_of_separated θ hs hE (Bd.image g) ?_ ?_
    · intro x hx i
      obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
      rw [abs_sub_comm]
      exact (hxa d hd).2 i
    · intro x hx y hy hne
      obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
      obtain ⟨d', hd', rfl⟩ := mem_image.mp hy
      by_contra hno
      push_neg at hno
      have hne' : xa d ≠ xa d' := by
        intro h
        apply hne
        funext i
        show (xa d i : ℝ) = (xa d' i : ℝ)
        rw [h]
      have hsp := vec_spacing β ha (hI d hd).1 (hI d' hd').1 (xa d) (xa d') (hxa d hd).1
        (hxa d' hd').1 hne'
      have hle : (∑ i, |((xa d i - xa d' i : ℚ) : ℝ)| * tvecConst β ha i) ≤
          ∑ i, s * tvecConst β ha i := by
        refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (hc i)
        push_cast
        exact (hno i).le
      have hpow := pow_le_pow_left₀ (sum_nonneg fun i _ =>
        mul_nonneg (abs_nonneg _) (hc i)) hle (finrank ℚ K)
      have hNd := (hI d hd).2
      have hNd0 := (hI d' hd').2
      have hpd : (0 : ℝ) < Ideal.absNorm d := by exact_mod_cast absNorm_pos (hI d hd).1
      have hpd0 : (0 : ℝ) < Ideal.absNorm d' := by exact_mod_cast absNorm_pos (hI d' hd').1
      have hpa : (0 : ℝ) < Ideal.absNorm a := by exact_mod_cast absNorm_pos ha
      have hmono : (((Ideal.absNorm (differentIdeal ℤ (𝓞 K)) : ℝ) *
          (U * U * Ideal.absNorm a)))⁻¹ ≤
          (((Ideal.absNorm (differentIdeal ℤ (𝓞 K)) * (Ideal.absNorm d * Ideal.absNorm d' *
            Ideal.absNorm a) : ℕ) : ℝ))⁻¹ := by
        push_cast
        rcases (Nat.cast_nonneg (Ideal.absNorm (differentIdeal ℤ (𝓞 K))) :
          (0 : ℝ) ≤ _).eq_or_lt with hD | hD
        · rw [← hD]; simp
        apply inv_anti₀ (by positivity)
        gcongr
      linarith
  have hfib : ∀ y ∈ Bd.image g,
      ∑ d ∈ Bd.filter (fun d => g d = y), ((Ideal.absNorm d : ℝ))⁻¹ ≤ Q⁻¹ * H := by
    intro y hy
    obtain ⟨d0, hd0, rfl⟩ := mem_image.mp hy
    obtain ⟨q, hq, hr⟩ := approx_denominator ha β (xa d0)
    have hle : ∀ d ∈ Bd, g d = g d0 → d ≤ q := by
      intro d hd h
      refine hq d (hI d hd).1 ?_
      rw [← hginj d d0 h]
      exact (hxa d hd).1
    have hq0 : q ≠ ⊥ := by
      intro h
      have := hle d0 hd0 rfl
      rw [h, le_bot_iff] at this
      exact (hI d0 hd0).1 this
    choose r hr using hr
    have hq' : (0 : ℝ) < Ideal.absNorm q := by exact_mod_cast absNorm_pos hq0
    have hQq : Q ≤ Ideal.absNorm q := by
      refine hQle q hq0 ⟨r, fun i => ?_⟩
      have : (r i : ℝ) / Ideal.absNorm q = (xa d0 i : ℝ) := by
        rw [div_eq_iff hq'.ne']
        have := congrArg (fun t : ℚ => (t : ℝ)) (hr i)
        push_cast at this
        rw [this]; ring
      rw [this]
      exact (hxa d0 hd0).2 i
    calc ∑ d ∈ Bd.filter (fun d => g d = g d0), ((Ideal.absNorm d : ℝ))⁻¹
        ≤ ∑ d ∈ (idealsNormLe K U).filter (fun d => d ≤ q), ((Ideal.absNorm d : ℝ))⁻¹ := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro d hd
            rw [mem_filter] at hd ⊢
            exact ⟨hBd hd.1, hle d hd.1 hd.2⟩
          · intro d _ _
            positivity
      _ ≤ ((Ideal.absNorm q : ℝ))⁻¹ * H := sum_multiples_le hq0 hU
      _ ≤ Q⁻¹ * H := mul_le_mul_of_nonneg_right (inv_anti₀ hQ hQq) hH0
  have hQH : 0 ≤ Q⁻¹ * H := mul_nonneg (inv_pos.mpr hQ).le hH0
  calc ∑ d ∈ Bd, ((Ideal.absNorm d : ℝ))⁻¹
      = ∑ y ∈ Bd.image g, ∑ d ∈ Bd.filter (fun d => g d = y), ((Ideal.absNorm d : ℝ))⁻¹ :=
        (sum_fiberwise_of_maps_to (fun d hd => mem_image_of_mem g hd) _).symm
    _ ≤ ∑ _y ∈ Bd.image g, Q⁻¹ * H := sum_le_sum hfib
    _ = ((Bd.image g).card : ℝ) * (Q⁻¹ * H) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (2 * E / s + 1) ^ Fintype.card ι * (Q⁻¹ * H) :=
        mul_le_mul_of_nonneg_right hcard hQH

/-- `(log N)^k ≤ k^k N`. -/
lemma log_pow_le_mul (k : ℕ) (hk : 0 < k) {N : ℝ} (hN : 0 < N) (hl : 0 ≤ Real.log N) :
    Real.log N ^ k ≤ (k : ℝ) ^ k * N := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have e : (k : ℝ) * (Real.log N / k) = Real.log N := by field_simp
  have h1 : Real.log N / k ≤ Real.exp (Real.log N / k) := by
    linarith [Real.add_one_le_exp (Real.log N / k)]
  have h2 : (Real.log N / k) ^ k ≤ Real.exp (Real.log N / k) ^ k :=
    pow_le_pow_left₀ (by positivity) h1 k
  rw [← Real.exp_nat_mul, e, Real.exp_log hN] at h2
  calc Real.log N ^ k = (k : ℝ) ^ k * (Real.log N / k) ^ k := by rw [← mul_pow, e]
    _ ≤ (k : ℝ) ^ k * N := by gcongr

end Wide

end ManinKP.Kai

/-! # F12: `typeICountWide : TypeICountWide` (Type I count, range `U² ≤ N^n (log N)^c`)

The packing estimate `bad_harmonic_le` allows several approximants with distinct denominator ideals.
The half-range estimate follows below by specialization.

Constants: `m = ⌈c⌉₊`, `G = A + 1 + m`, `B = G n + A + 1`, separation `s = 1/(N (log N)^m C₁)`,
`E = n (log N)^{A+1}/⌊N⌋`, so `(2E/s+1)^n ≤ (5 n C₁)^n (log N)^{G n}`.
-/

namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField Module Finset

set_option maxHeartbeats 4000000 in
theorem typeICountWide : TypeICountWide := by
  intro K _ _ ι _ _ CK hCK a ha β hβ A hA c hc
  classical
  set n := Fintype.card ι with hn_def
  have hnK : n = finrank ℚ K := card_eq_finrank_Q β ha
  have hn1 : 1 ≤ n := by rw [hnK]; exact Module.finrank_pos
  have hn0 : n ≠ 0 := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  obtain ⟨CK', hCK'1, hunif⟩ := exists_uniform_normLengthCompatible (K := K)
  obtain ⟨CH, hCH, hharm⟩ := exists_harmonic_idealsNormLe_le (K := K)
  set κ := CK * CK' with hκ
  have hκ1 : 1 ≤ κ := by nlinarith only [hCK, hCK'1, hκ]
  set sc := ∑ i, tvecConst β ha i with hsc_def
  have hsc : 0 ≤ sc := sum_nonneg fun i _ => canNorm_nonneg _
  set ND : ℝ := (Ideal.absNorm (differentIdeal ℤ (𝓞 K)) : ℝ) with hND_def
  set NA : ℝ := (Ideal.absNorm a : ℝ) with hNA_def
  have hNA : 0 < NA := by rw [hNA_def]; exact_mod_cast absNorm_pos ha
  have hND : 0 < ND := by
    have : differentIdeal ℤ (𝓞 K) ≠ ⊥ := differentIdeal_ne_bot
    rw [hND_def]; exact_mod_cast absNorm_pos this
  -- constants
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌈c⌉₊ := ⟨_, rfl⟩
  have hcm : c ≤ (m : ℝ) := by rw [hm]; exact Nat.le_ceil c
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = A + 1 + m := ⟨_, rfl⟩
  have hG1 : 1 ≤ G := by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith only [hG, hA, this]
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = G * n + A + 1 := ⟨_, rfl⟩
  have hGn : 1 ≤ G * n := by nlinarith only [hG1, hnR]
  have hBA : A + 2 ≤ B := by linarith only [hB, hGn]
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = ND * NA + 1 := ⟨_, rfl⟩
  have hD1 : 1 ≤ D := by
    have : 0 ≤ ND * NA := by positivity
    linarith only [hD, this]
  obtain ⟨C1, hC1⟩ : ∃ C1 : ℝ, C1 = (sc + 1) * D := ⟨_, rfl⟩
  have hC11 : 1 ≤ C1 := by rw [hC1]; nlinarith only [hsc, hD1]
  have hC1pos : 0 < C1 := by linarith only [hC11]
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℝ, K0 = (((m + 1 : ℕ) : ℝ)) ^ (m + 1) := ⟨_, rfl⟩
  have hK0pos : 0 < K0 := by rw [hK0]; positivity
  obtain ⟨C2, hC2⟩ : ∃ C2 : ℝ, C2 = (5 * n * C1) ^ n := ⟨_, rfl⟩
  have hC2nn : 0 ≤ C2 := by rw [hC2]; positivity
  obtain ⟨Cfin, hCfin⟩ : ∃ Cfin : ℝ, Cfin = (5 * κ) ^ n * (CH * (2 + n)) * (C2 + 1) :=
    ⟨_, rfl⟩
  have hCfin0 : 0 ≤ Cfin := by rw [hCfin]; positivity
  refine ⟨B, Cfin, Real.exp (2 * n + 4 * K0 + 1) + 3, by linarith only [hBA, hA], ?_⟩
  intro N hN U hU θ hθ
  have hN3 : 3 ≤ N := by have := Real.exp_pos (2 * n + 4 * K0 + 1); linarith only [hN, this]
  have hNpos : 0 < N := by linarith only [hN3]
  set ℓ := Real.log N with hℓ
  have hℓbig : 2 * n + 4 * K0 + 1 ≤ ℓ := by
    rw [hℓ, Real.le_log_iff_exp_le hNpos]; linarith only [hN]
  have hℓ1 : 1 ≤ ℓ := by linarith only [hℓbig, hnR, hK0pos]
  have hℓpos : 0 < ℓ := by linarith only [hℓ1]
  set L' := ℓ ^ (A + 1) with hL'
  have hL'pos : 0 < L' := Real.rpow_pos_of_pos hℓpos _
  set F : ℝ := (⌊N⌋ : ℝ) with hF
  have hFlo : N / 2 ≤ F := by have := Int.sub_one_lt_floor N; linarith only [this, hF, hN3]
  have hFhi : F ≤ N := Int.floor_le N
  have hFpos : 0 < F := by linarith only [hFlo, hNpos]
  have hℓm1 : 1 ≤ ℓ ^ m := one_le_pow₀ hℓ1
  have hℓmpos : 0 < ℓ ^ m := by linarith only [hℓm1]
  -- `(log N)^m ≤ N/4`
  have hℓmN : 4 * ℓ ^ m ≤ N := by
    have hlog := log_pow_le_mul (m + 1) (Nat.succ_pos m) hNpos hℓpos.le
    rw [← hℓ, ← hK0, pow_succ] at hlog
    have h1 : ℓ ^ m * (4 * K0) ≤ ℓ ^ m * ℓ :=
      mul_le_mul_of_nonneg_left (by linarith only [hℓbig, hnR]) hℓmpos.le
    have h2 : K0 * (4 * ℓ ^ m) ≤ K0 * N := by linarith only [hlog, h1]
    exact le_of_mul_le_mul_left h2 hK0pos
  set I := idealsNormLe K U with hI_def
  -- empty case
  by_cases hIe : I = ∅
  · refine ⟨fun _ => 0, fun d hd => by rw [hIe] at hd; simp at hd, ?_⟩
    rw [sum_const_zero]
    have : 0 ≤ Real.log N ^ (-A) := (Real.rpow_pos_of_pos hℓpos _).le
    positivity
  obtain ⟨d00, hd00⟩ := nonempty_iff_ne_empty.mpr hIe
  have hU1 : 1 ≤ U := (mem_idealsNormLe' hd00).2.2
  have hU0 : 0 ≤ U := by linarith only [hU1]
  -- the range, with a natural-number log power
  have hUN : U ^ 2 ≤ N ^ n * ℓ ^ m := by
    refine hU.trans ?_
    have : ℓ ^ c ≤ ℓ ^ m := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hℓ1 hcm
    gcongr
  have hNlF : N * ℓ ^ m ≤ F ^ 2 := by
    have h1 : (N / 2) * (N / 2) ≤ F * F := mul_le_mul hFlo hFlo (by linarith only [hNpos]) hFpos.le
    have h2 : N * ℓ ^ m ≤ N * (N / 4) := mul_le_mul_of_nonneg_left (by linarith only [hℓmN]) hNpos.le
    nlinarith only [h1, h2]
  have hUF : U ≤ F ^ n := by
    have h1 : U ^ 2 ≤ (F ^ n) ^ 2 := by
      calc U ^ 2 ≤ N ^ n * ℓ ^ m := hUN
        _ ≤ N ^ n * (ℓ ^ m) ^ n := by gcongr; exact le_self_pow₀ hℓm1 hn0
        _ = (N * ℓ ^ m) ^ n := by rw [mul_pow]
        _ ≤ (F ^ 2) ^ n := by gcongr
        _ = (F ^ n) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
    exact (pow_le_pow_iff_left₀ hU0 (by positivity) two_ne_zero).mp h1
  -- per-ideal data
  let ρ : Ideal (𝓞 K) → ℝ := fun d => (Ideal.absNorm a : ℝ) ^ ((1 : ℝ) / finrank ℚ K) /
    (Ideal.absNorm (d * a) : ℝ) ^ ((1 : ℝ) / finrank ℚ K)
  let x : Ideal (𝓞 K) → ℝ := fun d => CK * CK' * F * ρ d
  let R : Ideal (𝓞 K) → ℤ := fun d => ⌈x d⌉
  have hρpos : ∀ d, d ≠ ⊥ → 0 < ρ d := by
    intro d hd
    have h1 : (0 : ℝ) < Ideal.absNorm (d * a) := by exact_mod_cast absNorm_pos (mul_ne_zero hd ha)
    exact div_pos (Real.rpow_pos_of_pos hNA _) (Real.rpow_pos_of_pos h1 _)
  have hxpow : ∀ d, d ≠ ⊥ → x d ^ n = κ ^ n * F ^ n / Ideal.absNorm d := by
    intro d hd
    rw [hnK]; exact xd_pow ha hd (CK * CK') F
  have hx1 : ∀ d ∈ I, 1 ≤ x d := by
    intro d hd
    obtain ⟨hd0, hdU, -⟩ := mem_idealsNormLe' hd
    have hNd : (0 : ℝ) < Ideal.absNorm d := by exact_mod_cast absNorm_pos hd0
    have hx0 : 0 ≤ x d := by
      have := hρpos d hd0; positivity
    by_contra hlt; push_neg at hlt
    have h1 : x d ^ n < 1 := pow_lt_one₀ hx0 hlt (by omega)
    rw [hxpow d hd0, div_lt_one hNd] at h1
    have h2 : F ^ n ≤ κ ^ n * F ^ n := le_mul_of_one_le_left (by positivity) (one_le_pow₀ hκ1)
    linarith only [h1, h2, hdU, hUF]
  set M : ℝ := (5 * κ) ^ n * N ^ n with hM
  have hTbound : ∀ d ∈ I, (2 * (R d : ℝ) + 1) ^ n ≤ M / Ideal.absNorm d := by
    intro d hd
    obtain ⟨hd0, -, -⟩ := mem_idealsNormLe' hd
    have hNd : (0 : ℝ) < Ideal.absNorm d := by exact_mod_cast absNorm_pos hd0
    have h5 := two_ceil_add_one_le (hx1 d hd)
    have h0 : 0 ≤ 2 * (R d : ℝ) + 1 := by
      have : (0 : ℝ) ≤ R d := by exact_mod_cast Int.ceil_nonneg (by linarith only [hx1 d hd])
      linarith only [this]
    calc (2 * (R d : ℝ) + 1) ^ n ≤ (5 * x d) ^ n := pow_le_pow_left₀ h0 h5 n
      _ = 5 ^ n * (κ ^ n * F ^ n / Ideal.absNorm d) := by rw [mul_pow, hxpow d hd0]
      _ ≤ 5 ^ n * (κ ^ n * N ^ n / Ideal.absNorm d) := by gcongr
      _ = M / Ideal.absNorm d := by rw [hM, mul_pow]; ring
  -- bad ideals
  let P : Ideal (𝓞 K) → Prop := fun d => ∃ hd : d ≠ ⊥,
    ∃ γ : Basis (Free.ChooseBasisIndex ℤ (𝓞 K)) ℤ (d * a : Ideal (𝓞 K)),
      NormLengthCompatible CK' γ ∧ ∀ j, distZ (dualPhase (Ideal.mul_le_right (I := d) (J := a))
        β γ θ j) * (2 * R d + 1) ≤ L'
  let T : Ideal (𝓞 K) → ℝ := fun d =>
    if P d then (2 * (R d : ℝ) + 1) ^ n else (2 * (R d : ℝ) + 1) ^ n / L'
  have hcard0 : ∀ d : Ideal (𝓞 K), d ≠ ⊥ → Fintype.card (Free.ChooseBasisIndex ℤ (𝓞 K)) = n := by
    intro d hd
    obtain ⟨γ, -⟩ := hunif (d * a) (mul_ne_zero hd ha)
    rw [card_eq_finrank_Q γ (mul_ne_zero hd ha), hnK]
  -- Claim A: the per-ideal bound, uniform in `S`
  have hA_ : ∀ d ∈ I, ∀ S : Set (ι → ℝ), Convex ℝ S →
      ‖∑ v ∈ (boxPts N S 1 0).filter (fun v => pt β v ∈ d * a), eC (dot θ v)‖ ≤ T d := by
    intro d hd S hS
    obtain ⟨hd0, -, -⟩ := mem_idealsNormLe' hd
    obtain ⟨γ, hγ⟩ := hunif (d * a) (mul_ne_zero hd0 ha)
    have hc := hcard0 d hd0
    haveI : Nonempty (Free.ChooseBasisIndex ℤ (𝓞 K)) :=
      Fintype.card_pos_iff.mp (by rw [hc]; omega)
    have hR0 : 0 ≤ R d := Int.ceil_nonneg (by linarith only [hx1 d hd])
    have hRb : ∀ v ∈ boxPts N S 1 0, ∀ h : pt β v ∈ d * a, ∀ j,
        |γ.equivFun ⟨pt β v, h⟩ j| ≤ R d := by
      intro v hv h j
      have h1 := abs_coord_le_of_nlc β γ (by linarith only [hCK, hCK'1]) (by linarith only [hCK, hCK'1]) hβ hγ
        (mul_ne_zero hd0 ha) N hNpos.le v (abs_le_floor_of_mem_boxPts hv) h j
      have h2 : |((γ.equivFun ⟨pt β v, h⟩ j : ℤ) : ℝ)| ≤ (R d : ℝ) := h1.trans (Int.le_ceil _)
      exact_mod_cast h2
    by_cases hP : P d
    · have := sublattice_le_trivial (Ideal.mul_le_right (I := d) (J := a)) β γ hS N (R d) hR0
        hRb θ
      simp only [T, if_pos hP]
      rwa [hc] at this
    · simp only [T, if_neg hP]
      have hex : ∃ j, L' < distZ (dualPhase (Ideal.mul_le_right (I := d) (J := a)) β γ θ j) *
          (2 * R d + 1) := by
        by_contra hno; push_neg at hno
        exact hP ⟨hd0, γ, hγ, hno⟩
      obtain ⟨j, hj⟩ := hex
      have := sublattice_le_good (Ideal.mul_le_right (I := d) (J := a)) β γ hS N (R d) hR0
        hRb θ L' hL'pos j hj
      rwa [hc] at this
  refine ⟨T, hA_, ?_⟩
  -- Claim B: approximants of bad ideals
  set E : ℝ := n * L' / F with hE
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  have happrox : ∀ d ∈ I.filter P, ∃ x' : ι → ℚ,
      (∀ v : ι → ℤ, pt β v ∈ d * a → ∃ z : ℤ, ∑ i, x' i * (v i : ℚ) = z) ∧
      ∀ i, |θ i - (x' i : ℝ)| ≤ E := by
    intro d hdP
    obtain ⟨hd, hP⟩ := mem_filter.mp hdP
    obtain ⟨hd0, γ, hγ, hsmall⟩ := hP
    have hTpos : 0 < 2 * (R d : ℝ) + 1 := by
      have : (0 : ℝ) ≤ R d := by exact_mod_cast Int.ceil_nonneg (by linarith only [hx1 d hd])
      linarith only [this]
    obtain ⟨x', hx'int, hx'⟩ := bad_approx ha hd0 β γ (by linarith only [hCK, hCK'1]) (by linarith only [hCK, hCK'1]) hβ hγ θ
      (L' / (2 * R d + 1)) (fun j => by rw [le_div_iff₀ hTpos]; exact hsmall j)
    refine ⟨x', hx'int, fun i => (hx' i).trans ?_⟩
    have hNd : (0 : ℝ) < Ideal.absNorm d := by exact_mod_cast absNorm_pos hd0
    have hρ := hρpos d hd0
    have hxle : x d ≤ 2 * (R d : ℝ) + 1 := le_two_ceil_add_one (by linarith only [hx1 d hd])
    rw [hcard0 d hd0]
    have hκρ : 0 < CK * CK' * ρ d := by positivity
    calc (n : ℝ) * (CK * CK' * (Ideal.absNorm d : ℝ) * ρ d) * (L' / (2 * R d + 1)) /
          Ideal.absNorm d
        = n * (CK * CK' * ρ d) * (L' / (2 * R d + 1)) := by field_simp
      _ ≤ n * (CK * CK' * ρ d) * (L' / x d) := by
          gcongr
      _ = E := by
          simp only [hE, x]; field_simp
  -- separation scale
  obtain ⟨s, hs_def⟩ : ∃ s : ℝ, s = 1 / (N * ℓ ^ m * C1) := ⟨_, rfl⟩
  have hspos : 0 < s := by rw [hs_def]; positivity
  have hsep : (∑ i, s * tvecConst β ha i) ^ finrank ℚ K < (ND * (U * U * NA))⁻¹ := by
    rw [← mul_sum, ← hsc_def, ← hnK]
    have hW : 0 < N * ℓ ^ m * D := by positivity
    have hssc : s * sc ≤ 1 / (N * ℓ ^ m * D) := by
      rw [hs_def, hC1, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) hW]
      nlinarith only [hW]
    have h1 : (s * sc) ^ n ≤ 1 / (N ^ n * ℓ ^ m * D) := by
      calc (s * sc) ^ n ≤ (1 / (N * ℓ ^ m * D)) ^ n :=
            pow_le_pow_left₀ (by positivity) hssc n
        _ = (N ^ n * (ℓ ^ m) ^ n * D ^ n)⁻¹ := by rw [one_div, inv_pow, mul_pow, mul_pow]
        _ ≤ (N ^ n * ℓ ^ m * D)⁻¹ := by
            apply inv_anti₀ (by positivity)
            have h2 : ℓ ^ m ≤ (ℓ ^ m) ^ n := le_self_pow₀ hℓm1 hn0
            have h3 : D ≤ D ^ n := le_self_pow₀ hD1 hn0
            gcongr
        _ = 1 / (N ^ n * ℓ ^ m * D) := by rw [one_div]
    have hpos : 0 < ND * (U * U * NA) := by positivity
    have h4 : ND * (U * U * NA) < N ^ n * ℓ ^ m * D := by
      have hUU : U * U ≤ N ^ n * ℓ ^ m := by rw [← sq]; exact hUN
      have hP0 : 0 < N ^ n * ℓ ^ m := by positivity
      calc ND * (U * U * NA) ≤ ND * (N ^ n * ℓ ^ m * NA) := by gcongr
        _ = N ^ n * ℓ ^ m * (ND * NA) := by ring
        _ < N ^ n * ℓ ^ m * D := by
            apply mul_lt_mul_of_pos_left _ hP0
            rw [hD]; linarith
    refine lt_of_le_of_lt h1 ?_
    rw [← one_div]
    exact one_div_lt_one_div_of_lt hpos h4
  -- every rational point within `E` of `θ` has denominator ideal of norm `≥ (log N)^B`
  have hℓL : ℓ * L' ≤ ℓ ^ B := by
    have h1 : ℓ * L' = ℓ ^ (A + 2) := by
      rw [hL', show A + 2 = 1 + (A + 1) by ring, Real.rpow_add hℓpos 1 (A + 1), Real.rpow_one]
    rw [h1]
    exact Real.rpow_le_rpow_of_exponent_le hℓ1 hBA
  have hQpos : 0 < ℓ ^ B := Real.rpow_pos_of_pos hℓpos _
  have hQle : ∀ q : Ideal (𝓞 K), q ≠ ⊥ →
      (∃ r : ι → ℤ, ∀ i, |θ i - (r i : ℝ) / Ideal.absNorm q| ≤ E) →
      ℓ ^ B ≤ Ideal.absNorm q := by
    intro q hq0 hr
    obtain ⟨r, hr⟩ := hr
    by_contra hlt
    push_neg at hlt
    apply hθ
    refine ⟨Ideal.absNorm q, ?_, hlt.le, r, fun i => (hr i).trans ?_⟩
    · rw [Nat.one_le_iff_ne_zero, Ne, Ideal.absNorm_eq_zero_iff]; exact hq0
    · rw [hE, div_le_div_iff₀ hFpos hNpos]
      have h2 : (n : ℝ) * N ≤ ℓ * (N / 2) := by nlinarith only [hNpos, hℓbig, hK0pos]
      calc (n : ℝ) * L' * N = L' * (n * N) := by ring
        _ ≤ L' * (ℓ * (N / 2)) := mul_le_mul_of_nonneg_left h2 hL'pos.le
        _ = ℓ * L' * (N / 2) := by ring
        _ ≤ ℓ ^ B * F := mul_le_mul hℓL hFlo (by linarith only [hNpos]) hQpos.le
  -- the harmonic sum over bad ideals
  have hbad := bad_harmonic_le ha β hU0 θ hE0 hspos hQpos (I.filter P) (filter_subset _ _)
    happrox hsep hQle
  -- the number of approximants
  have hLG : L' * ℓ ^ m = ℓ ^ G := by
    rw [hL', hG, Real.rpow_add hℓpos (A + 1) (m : ℝ), Real.rpow_natCast]
  have hℓG1 : 1 ≤ ℓ ^ G := Real.one_le_rpow hℓ1 (by linarith only [hG1])
  have hcnt : (2 * E / s + 1) ^ n ≤ C2 * ℓ ^ (G * n) := by
    have h1 : 2 * E / s = (2 * n * L' * ℓ ^ m * C1) * (N / F) := by
      rw [hs_def, hE]; field_simp
    have h2 : N / F ≤ 2 := by rw [div_le_iff₀ hFpos]; linarith only [hFlo]
    have h3 : 2 * E / s ≤ 4 * n * C1 * ℓ ^ G := by
      rw [h1]
      calc (2 * n * L' * ℓ ^ m * C1) * (N / F) ≤ (2 * n * L' * ℓ ^ m * C1) * 2 :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 4 * n * C1 * (L' * ℓ ^ m) := by ring
        _ = 4 * n * C1 * ℓ ^ G := by rw [hLG]
    have h4 : 1 ≤ n * C1 * ℓ ^ G := by
      have : 1 ≤ (n : ℝ) * C1 := by nlinarith only [hnR, hC11]
      nlinarith only [this, hℓG1]
    have h5 : 2 * E / s + 1 ≤ 5 * n * C1 * ℓ ^ G := by linarith only [h3, h4]
    have h6 : 0 ≤ 2 * E / s + 1 := by
      have : 0 ≤ 2 * E / s := by positivity
      linarith only [this]
    calc (2 * E / s + 1) ^ n ≤ (5 * n * C1 * ℓ ^ G) ^ n := pow_le_pow_left₀ h6 h5 n
      _ = C2 * ℓ ^ (G * n) := by
          rw [mul_pow, hC2, Real.rpow_mul_natCast hℓpos.le]
  -- harmonic sum
  have hH : ∑ d ∈ I, ((Ideal.absNorm d : ℝ))⁻¹ ≤ CH * (2 + n) * ℓ := by
    refine (hharm U hU1).trans ?_
    have hlogU : 2 * Real.log U ≤ (n + 1 : ℕ) * ℓ := by
      have h1 : U ^ 2 ≤ N ^ (n + 1) := by
        calc U ^ 2 ≤ N ^ n * ℓ ^ m := hUN
          _ ≤ N ^ n * N := by gcongr; linarith only [hℓmN, hNpos]
          _ = N ^ (n + 1) := (pow_succ N n).symm
      have h2 := Real.log_le_log (by positivity) h1
      rwa [Real.log_pow, Real.log_pow] at h2
    have hlogU0 : 0 ≤ Real.log U := Real.log_nonneg hU1
    have : 1 + Real.log U ≤ (2 + n) * ℓ := by
      push_cast at hlogU
      have h3 : Real.log U ≤ (n + 1) * ℓ := by linarith only [hlogU, hlogU0]
      linarith only [h3, hℓ1, show (2 + (n : ℝ)) * ℓ = ℓ + (n + 1) * ℓ by ring]
    calc CH * (1 + Real.log U) ≤ CH * ((2 + n) * ℓ) := by gcongr
      _ = CH * (2 + n) * ℓ := by ring
  set Hs : ℝ := ∑ d ∈ I, ((Ideal.absNorm d : ℝ))⁻¹ with hHs
  have hHnn : 0 ≤ Hs := sum_nonneg fun _ _ => by positivity
  have hMnn : 0 ≤ M := by positivity
  have hQinv : 0 ≤ (ℓ ^ B)⁻¹ := (inv_pos.mpr hQpos).le
  -- exponents
  have hexp1 : ℓ * ℓ ^ (G * n) * (ℓ ^ B)⁻¹ = ℓ ^ (-A) := by
    calc ℓ * ℓ ^ (G * n) * (ℓ ^ B)⁻¹ = ℓ ^ (1 : ℝ) * ℓ ^ (G * n) * ℓ ^ (-B) := by
          rw [Real.rpow_one, Real.rpow_neg hℓpos.le]
      _ = ℓ ^ ((1 : ℝ) + G * n + -B) := by rw [Real.rpow_add hℓpos, Real.rpow_add hℓpos]
      _ = ℓ ^ (-A) := by congr 1; rw [hB]; ring
  have hexp2 : ℓ * L'⁻¹ = ℓ ^ (-A) := by
    rw [hL', ← Real.rpow_neg hℓpos.le, mul_rpow_neg_succ hℓpos]
  -- Claim C: the sum
  have hterm : ∀ d ∈ I, T d ≤ (if P d then M * ((Ideal.absNorm d : ℝ))⁻¹ else 0) +
      M * ((Ideal.absNorm d : ℝ))⁻¹ * L'⁻¹ := by
    intro d hd
    have hnn : 0 ≤ M * ((Ideal.absNorm d : ℝ))⁻¹ := by positivity
    have hb := hTbound d hd
    rw [div_eq_mul_inv] at hb
    by_cases hP : P d
    · simp only [T, if_pos hP]
      have : 0 ≤ M * ((Ideal.absNorm d : ℝ))⁻¹ * L'⁻¹ := by positivity
      linarith only [hb, this]
    · simp only [T, if_neg hP]
      rw [div_eq_mul_inv]
      have := mul_le_mul_of_nonneg_right hb (inv_pos.mpr hL'pos).le
      linarith only [this]
  calc ∑ d ∈ I, T d ≤ ∑ d ∈ I, ((if P d then M * ((Ideal.absNorm d : ℝ))⁻¹ else 0) +
        M * ((Ideal.absNorm d : ℝ))⁻¹ * L'⁻¹) := sum_le_sum hterm
    _ = M * ∑ d ∈ I.filter P, ((Ideal.absNorm d : ℝ))⁻¹ + M * Hs * L'⁻¹ := by
        rw [sum_add_distrib, ← sum_filter, hHs]
        simp only [mul_sum, sum_mul]
    _ ≤ M * ((2 * E / s + 1) ^ n * ((ℓ ^ B)⁻¹ * Hs)) + M * Hs * L'⁻¹ := by
        gcongr
    _ ≤ M * (C2 * ℓ ^ (G * n) * ((ℓ ^ B)⁻¹ * Hs)) + M * Hs * L'⁻¹ := by
        have : 0 ≤ (ℓ ^ B)⁻¹ * Hs := mul_nonneg hQinv hHnn
        gcongr
    _ = M * Hs * (C2 * (ℓ ^ (G * n) * (ℓ ^ B)⁻¹) + L'⁻¹) := by ring
    _ ≤ M * (CH * (2 + n) * ℓ) * (C2 * (ℓ ^ (G * n) * (ℓ ^ B)⁻¹) + L'⁻¹) := by
        have h1 : 0 ≤ ℓ ^ (G * n) := (Real.rpow_pos_of_pos hℓpos _).le
        have h2 : 0 ≤ L'⁻¹ := (inv_pos.mpr hL'pos).le
        have h3 : 0 ≤ C2 * (ℓ ^ (G * n) * (ℓ ^ B)⁻¹) + L'⁻¹ := by positivity
        gcongr
    _ = M * (CH * (2 + n)) * (C2 * (ℓ * ℓ ^ (G * n) * (ℓ ^ B)⁻¹) + ℓ * L'⁻¹) := by ring
    _ = M * (CH * (2 + n)) * (C2 * ℓ ^ (-A) + ℓ ^ (-A)) := by rw [hexp1, hexp2]
    _ = Cfin * N ^ n * Real.log N ^ (-A) := by rw [hM, hCfin]; ring

end ManinKP.Kai

namespace ManinKP.Kai

/-- Taking the logarithmic exponent to be zero in the wide estimate gives the half range
once `log N ≥ 1`, since the factor `(log N)^(-B)` then lies between zero and one. -/
theorem typeICountHalf : TypeICountHalf := by
  intro K _ _ ι _ _ CK hCK a ha β hβ A hA
  obtain ⟨B, C, N₀, hB, hwide⟩ := typeICountWide K CK hCK a ha β hβ A hA 0 le_rfl
  refine ⟨B, C, max N₀ (Real.exp 1), hB, ?_⟩
  intro N hN U hU
  obtain ⟨hN₀, hNexp⟩ := max_le_iff.mp hN
  have hn : 0 < N := lt_of_lt_of_le (Real.exp_pos _) hNexp
  have hl : 1 ≤ Real.log N := (Real.le_log_iff_exp_le hn).mpr hNexp
  refine hwide N hN₀ U ?_
  rw [Real.rpow_zero, mul_one]
  have hl0 : 0 ≤ Real.log N := zero_le_one.trans hl
  exact hU.trans (pow_le_pow_left₀ (mul_nonneg hn.le (Real.rpow_nonneg hl0 _))
    (mul_le_of_le_one_right hn.le (Real.rpow_le_one_of_one_le_of_nonpos hl (neg_nonpos.mpr hB.le))) _)

end ManinKP.Kai
