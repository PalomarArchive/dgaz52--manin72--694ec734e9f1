module

public import Mathproof.Manin72Full.Kai.TypeIIIdealFinal
public import Mathproof.Manin72Full.Kai.MinorTypeIWideMain
public import Mathproof.Manin72Full.Kai.MinorAssemblyAbel

@[expose] public section

section

/-! # F11 (KaiCor92U2 campaign): the non-bilinear Vaughan terms

Unconditional. `R` is the box radius, `B' = {v ∈ S ∩ [−R,R]^ι : v ≠ 0}`, `J(v) = quoI β v`.
`T` is any Type I majorant: `|Σ_{v ∈ S' ∩ box, pt β v ∈ 𝔡a} e(⟨θ,v⟩)| ≤ T 𝔡` for all convex `S'`.

* `norm_tail_le`: a sum over `{v ≠ 0, pt β v ∈ J, v ∉ P}` is a difference of two Type I sums
  (over `S` and `S ∩ P`) plus the `v = 0` term.
* `log_absNorm_quoI`: `log N J(v) = Σ_w mult(w) log w(pt β v) − log N a`.
* `norm_sum_log_le`: the log-weighted Type I sum for one `𝔡`, by exact Abel summation in each
  `w(pt β v)`; the sets `{x : w(Σ x_i β_i) < t}` are convex.
* `term1_le`, `term2_le`, `term3_le`: the three terms of `vaughanRest`.
* `vaughanRest_sum_le`: their sum.
-/

set_option linter.unusedSectionVars false

namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField Module Finset NumberField.InfinitePlace

open scoped Classical

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {a : Ideal (𝓞 K)}

/-! ## Coordinates -/

lemma pt_zero (β : Basis ι ℤ a) : pt β (0 : ι → ℤ) = 0 := by
  unfold pt; simp

lemma pt_eq_zero_iff (β : Basis ι ℤ a) {v : ι → ℤ} : pt β v = 0 ↔ v = 0 :=
  ⟨fun h => TypeII.pt_injective β (h.trans (pt_zero β).symm), fun h => h ▸ pt_zero β⟩

lemma dvd_quoI_iff (ha : a ≠ ⊥) (β : Basis ι ℤ a) (v : ι → ℤ) (d : Ideal (𝓞 K)) :
    d ∣ TypeII.quoI β v ↔ pt β v ∈ d * a := by
  rw [← Ideal.span_singleton_le_iff_mem, ← Ideal.dvd_iff_le, TypeII.span_pt_eq β v, mul_comm d a]
  exact (mul_dvd_mul_iff_left (show a ≠ 0 from ha)).symm

/-- The real-linear extension of `v ↦ σ_w(pt β v)`. -/
noncomputable def embLin (β : Basis ι ℤ a) (w : InfinitePlace K) : (ι → ℝ) →ₗ[ℝ] ℂ where
  toFun x := ∑ i, (x i : ℂ) * w.embedding (((β i : a) : 𝓞 K) : K)
  map_add' x y := by simp [add_mul, sum_add_distrib]
  map_smul' r x := by simp [mul_sum, mul_assoc]

lemma place_pt (β : Basis ι ℤ a) (w : InfinitePlace K) (v : ι → ℤ) :
    w ((pt β v : 𝓞 K) : K) = ‖embLin β w (fun i => (v i : ℝ))‖ := by
  rw [← InfinitePlace.norm_embedding_eq]
  congr 1
  let f : a →+ ℂ :=
    (w.embedding.toAddMonoidHom.comp (algebraMap (𝓞 K) K).toAddMonoidHom).comp
      (a.subtype.toAddMonoidHom)
  have hf : ∀ y : a, f y = w.embedding (((y : a) : 𝓞 K) : K) := fun _ => rfl
  have hp : pt β v = ((∑ i, v i • β i : a) : 𝓞 K) := by
    unfold pt; rw [Basis.equivFun_symm_apply]
  rw [hp, ← hf, map_sum]
  show _ = ∑ i, (((v i : ℤ) : ℝ) : ℂ) * w.embedding (((β i : a) : 𝓞 K) : K)
  refine sum_congr rfl fun i _ => ?_
  rw [map_zsmul, hf, zsmul_eq_mul]
  push_cast
  rfl

lemma convex_embLin_lt (β : Basis ι ℤ a) (w : InfinitePlace K) (t : ℝ) :
    Convex ℝ {x : ι → ℝ | ‖embLin β w x‖ < t} := by
  have h : {x : ι → ℝ | ‖embLin β w x‖ < t} = embLin β w ⁻¹' Metric.ball 0 t := by
    ext x; simp [Metric.mem_ball, dist_zero_right]
  rw [h]
  exact (convex_ball (0 : ℂ) t).linear_preimage (embLin β w)

lemma convex_embLin_le (β : Basis ι ℤ a) (w : InfinitePlace K) (t : ℝ) :
    Convex ℝ {x : ι → ℝ | ‖embLin β w x‖ ≤ t} := by
  have h : {x : ι → ℝ | ‖embLin β w x‖ ≤ t} = embLin β w ⁻¹' Metric.closedBall 0 t := by
    ext x; simp [Metric.mem_closedBall, dist_zero_right]
  rw [h]
  exact (convex_closedBall (0 : ℂ) t).linear_preimage (embLin β w)

/-! ## Tails as differences of Type I sums -/

lemma norm_tail_le (β : Basis ι ℤ a) (J : Ideal (𝓞 K)) (R : ℤ) (θ : ι → ℝ)
    {S P : Set (ι → ℝ)} (Td : ℝ)
    (hTS : ‖∑ v ∈ (latticeIn S R).filter (fun v => pt β v ∈ J), eK (ph θ v)‖ ≤ Td)
    (hTP : ‖∑ v ∈ (latticeIn (S ∩ P) R).filter (fun v => pt β v ∈ J), eK (ph θ v)‖ ≤ Td)
    (q : (ι → ℤ) → Prop) (hq : ∀ v, q v ↔ (fun j => (v j : ℝ)) ∉ P) :
    ‖∑ v ∈ ((latticeIn S R).filter (fun v => pt β v ∈ J ∧ pt β v ≠ 0)).filter q,
        eK (ph θ v)‖ ≤ 2 * Td + 1 := by
  obtain ⟨F, hF⟩ : ∃ F, F = (latticeIn S R).filter (fun v => pt β v ∈ J) := ⟨_, rfl⟩
  have e1 : ((latticeIn S R).filter (fun v => pt β v ∈ J ∧ pt β v ≠ 0)).filter q =
      (F.filter q).filter (fun v => pt β v ≠ 0) := by
    ext v; simp only [hF, mem_filter]; tauto
  have e2 : F.filter (fun v => ¬ q v) =
      (latticeIn (S ∩ P) R).filter (fun v => pt β v ∈ J) := by
    ext v
    simp only [hF, mem_filter, mem_latticeIn, Set.mem_inter_iff, hq, not_not]
    tauto
  have h1 := sum_filter_add_sum_filter_not F q (fun v => eK (ph θ v))
  have h2 := sum_filter_add_sum_filter_not (F.filter q) (fun v => pt β v ≠ 0)
    (fun v => eK (ph θ v))
  have hZ : ‖∑ v ∈ (F.filter q).filter (fun v => ¬ pt β v ≠ 0), eK (ph θ v)‖ ≤ 1 := by
    refine (norm_sum_eK_le_card _ _).trans ?_
    have : ((F.filter q).filter (fun v => ¬ pt β v ≠ 0)).card ≤ 1 := by
      refine card_le_one.mpr fun x hx y hy => ?_
      have hx0 := (pt_eq_zero_iff β).mp (not_not.mp (mem_filter.mp hx).2)
      have hy0 := (pt_eq_zero_iff β).mp (not_not.mp (mem_filter.mp hy).2)
      rw [hx0, hy0]
    exact_mod_cast this
  have hTS' : ‖∑ v ∈ F, eK (ph θ v)‖ ≤ Td := by rw [hF]; exact hTS
  have hTP' : ‖∑ v ∈ F.filter (fun v => ¬ q v), eK (ph θ v)‖ ≤ Td := by rw [e2]; exact hTP
  have key : ∑ v ∈ (F.filter q).filter (fun v => pt β v ≠ 0), eK (ph θ v) =
      ∑ v ∈ F, eK (ph θ v) - ∑ v ∈ F.filter (fun v => ¬ q v), eK (ph θ v)
        - ∑ v ∈ (F.filter q).filter (fun v => ¬ pt β v ≠ 0), eK (ph θ v) := by
    rw [← h1, ← h2]; ring
  rw [e1, key]
  have n1 := norm_sub_le (∑ v ∈ F, eK (ph θ v) - ∑ v ∈ F.filter (fun v => ¬ q v), eK (ph θ v))
    (∑ v ∈ (F.filter q).filter (fun v => ¬ pt β v ≠ 0), eK (ph θ v))
  have n2 := norm_sub_le (∑ v ∈ F, eK (ph θ v)) (∑ v ∈ F.filter (fun v => ¬ q v), eK (ph θ v))
  linarith

lemma norm_sum_nonzero_le (β : Basis ι ℤ a) (J : Ideal (𝓞 K)) (R : ℤ) (θ : ι → ℝ)
    {S : Set (ι → ℝ)} (Td : ℝ)
    (hTS : ‖∑ v ∈ (latticeIn S R).filter (fun v => pt β v ∈ J), eK (ph θ v)‖ ≤ Td)
    (hTE : ‖∑ v ∈ (latticeIn (S ∩ ∅) R).filter (fun v => pt β v ∈ J), eK (ph θ v)‖ ≤ Td) :
    ‖∑ v ∈ (latticeIn S R).filter (fun v => pt β v ∈ J ∧ pt β v ≠ 0), eK (ph θ v)‖ ≤
      2 * Td + 1 := by
  have := norm_tail_le β J R θ (P := ∅) Td hTS hTE (fun _ => True) (fun v => by simp)
  refine le_of_eq_of_le ?_ this
  congr 2
  ext v
  simp only [mem_filter, and_true]

/-! ## The log weight -/

lemma log_absNorm_quoI (ha : a ≠ ⊥) (β : Basis ι ℤ a) {v : ι → ℤ} (hv : pt β v ≠ 0) :
    Real.log (Ideal.absNorm (TypeII.quoI β v)) =
      ∑ w : InfinitePlace K, (mult w : ℝ) * Real.log (w ((pt β v : 𝓞 K) : K))
        - Real.log (Ideal.absNorm a) := by
  have hq := TypeII.quoI_ne_bot β hv
  have h1 : (Ideal.absNorm (Ideal.span {pt β v}) : ℝ) =
      (Ideal.absNorm a : ℝ) * Ideal.absNorm (TypeII.quoI β v) := by
    rw [TypeII.span_pt_eq β v, map_mul, Nat.cast_mul]
  have ha' : (Ideal.absNorm a : ℝ) ≠ 0 := by exact_mod_cast (absNorm_pos ha).ne'
  have hq' : (Ideal.absNorm (TypeII.quoI β v) : ℝ) ≠ 0 := by
    exact_mod_cast (absNorm_pos hq).ne'
  have hvK : ((pt β v : 𝓞 K) : K) ≠ 0 := by exact_mod_cast hv
  have h2 : (Ideal.absNorm (Ideal.span {pt β v}) : ℝ) =
      ∏ w : InfinitePlace K, w ((pt β v : 𝓞 K) : K) ^ mult w := by
    rw [TypeII.absNorm_span_singleton_real, prod_eq_abs_norm, Rat.cast_abs]
  have h3 : Real.log (∏ w : InfinitePlace K, w ((pt β v : 𝓞 K) : K) ^ mult w) =
      ∑ w : InfinitePlace K, (mult w : ℝ) * Real.log (w ((pt β v : 𝓞 K) : K)) := by
    rw [Real.log_prod]
    · exact sum_congr rfl fun w _ => Real.log_pow _ _
    · intro w _; exact pow_ne_zero _ ((w.pos_iff.2 hvK).ne')
  rw [← h3, ← h2, h1, Real.log_mul ha' hq']; ring

/-- **Log-weighted Type I sum for one `𝔡`.** -/
lemma norm_sum_log_le (ha : a ≠ ⊥) (β : Basis ι ℤ a) (d : Ideal (𝓞 K)) (R : ℤ)
    {S : Set (ι → ℝ)} (hS : Convex ℝ S) (θ : ι → ℝ) (Td : ℝ)
    (hT : ∀ S' : Set (ι → ℝ), Convex ℝ S' →
      ‖∑ v ∈ (latticeIn S' R).filter (fun v => pt β v ∈ d * a), eK (ph θ v)‖ ≤ Td)
    (Rc : ℝ) (hRc1 : 1 ≤ Rc)
    (hRc : ∀ v ∈ latticeIn S R, canNorm ((pt β v : 𝓞 K) : K) ≤ Rc) :
    ‖∑ v ∈ (latticeIn S R).filter (fun v => pt β v ∈ d * a ∧ pt β v ≠ 0),
        eK (ph θ v) * (((Real.log (Ideal.absNorm (TypeII.quoI β v)) -
          Real.log (Ideal.absNorm d) : ℝ)) : ℂ)‖ ≤
      (2 * Td + 1) * (3 * finrank ℚ K * (finrank ℚ K * Real.log Rc)
        + Real.log (Ideal.absNorm a) + Real.log (Ideal.absNorm d)) := by
  obtain ⟨s, hs⟩ : ∃ s, s = (latticeIn S R).filter (fun v => pt β v ∈ d * a ∧ pt β v ≠ 0) :=
    ⟨_, rfl⟩
  obtain ⟨Λ₀, hΛ⟩ : ∃ Λ₀ : ℝ, Λ₀ = finrank ℚ K * Real.log Rc := ⟨_, rfl⟩
  rw [← hs, ← hΛ]
  have hΛ0 : 0 ≤ Λ₀ := by rw [hΛ]; exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hRc1)
  have hTd : 0 ≤ Td := (norm_nonneg _).trans (hT S hS)
  have hmem : ∀ v ∈ s, v ∈ latticeIn S R ∧ pt β v ≠ 0 := fun v hv => by
    rw [hs] at hv; exact ⟨(mem_filter.mp hv).1, (mem_filter.mp hv).2.2⟩
  have htot : ‖∑ v ∈ s, eK (ph θ v)‖ ≤ 2 * Td + 1 := by
    rw [hs]
    exact norm_sum_nonzero_le β (d * a) R θ Td (hT S hS) (hT _ (hS.inter convex_empty))
  have hw : ∀ w : InfinitePlace K,
      ‖∑ v ∈ s, eK (ph θ v) * ((Real.log (w ((pt β v : 𝓞 K) : K)) : ℝ) : ℂ)‖ ≤
        (2 * Td + 1) * (3 * Λ₀) := by
    intro w
    obtain ⟨ε, hε⟩ : ∃ ε, ε = Real.exp (-Λ₀) := ⟨_, rfl⟩
    have hεpos : 0 < ε := by rw [hε]; exact Real.exp_pos _
    have hfm : Monotone (fun t : ℝ => Real.log (max t ε)) := fun x z hxz =>
      Real.log_le_log (lt_max_of_lt_right hεpos) (max_le_max_right ε hxz)
    have hy : ∀ v ∈ s, ε ≤ w ((pt β v : 𝓞 K) : K) ∧
        w ((pt β v : 𝓞 K) : K) ≤ Real.exp Λ₀ := by
      intro v hv
      obtain ⟨hvB, hv0⟩ := hmem v hv
      have hvK : ((pt β v : 𝓞 K) : K) ≠ 0 := by exact_mod_cast hv0
      have hpos := w.pos_iff.2 hvK
      have hl := abs_le.mp (abs_log_place_le (pt β v) hv0 Rc hRc1 (hRc v hvB) w)
      rw [← hΛ] at hl
      constructor
      · rw [hε, ← Real.exp_log hpos]; exact Real.exp_le_exp.mpr hl.1
      · rw [← Real.exp_log hpos]; exact Real.exp_le_exp.mpr hl.2
    have hab : ε ≤ Real.exp Λ₀ := by rw [hε]; exact Real.exp_le_exp.mpr (by linarith)
    have hge : ∀ t : ℝ, ‖∑ v ∈ s.filter (fun v => t ≤ w ((pt β v : 𝓞 K) : K)),
        eK (ph θ v)‖ ≤ 2 * Td + 1 := by
      intro t
      rw [hs]
      exact norm_tail_le β (d * a) R θ (P := {x | ‖embLin β w x‖ < t}) Td (hT S hS)
        (hT _ (hS.inter (convex_embLin_lt β w t))) _
        (fun v => by rw [place_pt β w v]; exact not_lt.symm)
    have hgt : ∀ t : ℝ, ‖∑ v ∈ s.filter (fun v => t < w ((pt β v : 𝓞 K) : K)),
        eK (ph θ v)‖ ≤ 2 * Td + 1 := by
      intro t
      rw [hs]
      exact norm_tail_le β (d * a) R θ (P := {x | ‖embLin β w x‖ ≤ t}) Td (hT S hS)
        (hT _ (hS.inter (convex_embLin_le β w t))) _
        (fun v => by rw [place_pt β w v]; exact not_le.symm)
    have hA := norm_sum_mul_monotone_le s (fun v => eK (ph θ v))
      (fun v => w ((pt β v : 𝓞 K) : K)) (fun t : ℝ => Real.log (max t ε)) hfm (2 * Td + 1) ε
      (Real.exp Λ₀) hab (fun v hv => (hy v hv).1) (fun v hv => (hy v hv).2) hge hgt
    have hfa : Real.log (max ε ε) = -Λ₀ := by rw [max_self, hε, Real.log_exp]
    have hfb : Real.log (max (Real.exp Λ₀) ε) = Λ₀ := by rw [max_eq_left hab, Real.log_exp]
    simp only [hfa, hfb, abs_neg, abs_of_nonneg hΛ0] at hA
    have hcong : ∑ v ∈ s, eK (ph θ v) * ((Real.log (w ((pt β v : 𝓞 K) : K)) : ℝ) : ℂ) =
        ∑ v ∈ s, eK (ph θ v) * ((Real.log (max (w ((pt β v : 𝓞 K) : K)) ε) : ℝ) : ℂ) := by
      refine sum_congr rfl fun v hv => ?_
      rw [max_eq_left (hy v hv).1]
    rw [hcong]
    refine hA.trans (le_of_eq ?_)
    ring
  have hexp : ∑ v ∈ s, eK (ph θ v) * (((Real.log (Ideal.absNorm (TypeII.quoI β v)) -
          Real.log (Ideal.absNorm d) : ℝ)) : ℂ) =
      ∑ w : InfinitePlace K, ((mult w : ℝ) : ℂ) *
          ∑ v ∈ s, eK (ph θ v) * ((Real.log (w ((pt β v : 𝓞 K) : K)) : ℝ) : ℂ)
        - ((Real.log (Ideal.absNorm a) + Real.log (Ideal.absNorm d) : ℝ) : ℂ) *
          ∑ v ∈ s, eK (ph θ v) := by
    simp_rw [mul_sum]
    rw [sum_comm, ← sum_sub_distrib]
    refine sum_congr rfl fun v hv => ?_
    rw [log_absNorm_quoI ha β (hmem v hv).2]
    have hsw : ∑ w : InfinitePlace K, ((mult w : ℝ) : ℂ) *
        (eK (ph θ v) * ((Real.log (w ((pt β v : 𝓞 K) : K)) : ℝ) : ℂ)) =
        eK (ph θ v) * ∑ w : InfinitePlace K, ((mult w : ℝ) : ℂ) *
          ((Real.log (w ((pt β v : 𝓞 K) : K)) : ℝ) : ℂ) := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    rw [hsw]
    simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul]
    ring
  rw [hexp]
  refine (norm_sub_le _ _).trans ?_
  have hsum : ‖∑ w : InfinitePlace K, ((mult w : ℝ) : ℂ) *
      ∑ v ∈ s, eK (ph θ v) * ((Real.log (w ((pt β v : 𝓞 K) : K)) : ℝ) : ℂ)‖ ≤
      ∑ w : InfinitePlace K, (mult w : ℝ) * ((2 * Td + 1) * (3 * Λ₀)) := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun w _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hw w) (Nat.cast_nonneg _)
  rw [← sum_mul, ← Nat.cast_sum, sum_mult_eq] at hsum
  have hla : 0 ≤ Real.log (Ideal.absNorm a) := Real.log_natCast_nonneg _
  have hld : 0 ≤ Real.log (Ideal.absNorm d) := Real.log_natCast_nonneg _
  have h2 : ‖((Real.log (Ideal.absNorm a) + Real.log (Ideal.absNorm d) : ℝ) : ℂ) *
      ∑ v ∈ s, eK (ph θ v)‖ ≤
      (Real.log (Ideal.absNorm a) + Real.log (Ideal.absNorm d)) * (2 * Td + 1) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    exact mul_le_mul_of_nonneg_left htot (by linarith)
  refine (add_le_add hsum h2).trans (le_of_eq ?_)
  ring

/-! ## Truncations -/

lemma truncLe_of_lt {U : ℝ} (f : Ideal (𝓞 K) → ℝ) {d : Ideal (𝓞 K)}
    (h : U < (Ideal.absNorm d : ℝ)) : truncLe U f d = 0 := by
  unfold truncLe; rw [ite_eq_right (not_le.mpr h)]

lemma truncLe_of_le {U : ℝ} (f : Ideal (𝓞 K) → ℝ) {d : Ideal (𝓞 K)}
    (h : (Ideal.absNorm d : ℝ) ≤ U) : truncLe U f d = f d := by
  unfold truncLe; rw [ite_eq_left h]

lemma sum_idealDivs_eq {c : Ideal (𝓞 K)} (hc : c ≠ ⊥) {U : ℝ} (hU : 0 ≤ U)
    (H H' : Ideal (𝓞 K) → ℝ)
    (h0 : ∀ d, d ∣ c → U < (Ideal.absNorm d : ℝ) → H d = 0)
    (h1 : ∀ d, ¬ d ∣ c → H d = 0) (h2 : ∀ d ∈ idealsNormLe K U, H d = H' d) :
    ∑ d ∈ idealDivs c, H d = ∑ d ∈ idealsNormLe K U, H' d := by
  refine (sum_eq_of_support H (fun d hd hdU => ?_) (fun d _ hdc => ?_)).trans (sum_congr rfl h2)
  · have hdc := (mem_idealDivs hc).mp hd
    refine h0 d hdc ?_
    by_contra hle
    exact hdU ((mem_idealsNormLe hU).mpr ⟨ne_bot_of_dvd hc hdc, not_lt.mp hle⟩)
  · exact h1 d fun h => hdc ((mem_idealDivs hc).mpr h)

lemma sum_idealDivs_truncLe {c : Ideal (𝓞 K)} (hc : c ≠ ⊥) {U : ℝ} (hU : 0 ≤ U)
    (f g : Ideal (𝓞 K) → ℝ) :
    ∑ d ∈ idealDivs c, truncLe U f d * g d =
      ∑ d ∈ idealsNormLe K U, if d ∣ c then f d * g d else 0 := by
  have h : ∑ d ∈ idealDivs c, truncLe U f d * g d =
      ∑ d ∈ idealDivs c, if d ∣ c then truncLe U f d * g d else 0 :=
    sum_congr rfl fun d hd => (ite_eq_left ((mem_idealDivs hc).mp hd)).symm
  rw [h]
  refine sum_idealDivs_eq hc hU _ _ (fun d _ hlt => ?_) (fun d hn => ?_) (fun d hd => ?_)
  · rw [truncLe_of_lt f hlt, zero_mul, ite_self]
  · rw [ite_eq_right hn]
  · rw [truncLe_of_le f ((mem_idealsNormLe hU).mp hd).2]

lemma conv3_trunc_eq {c : Ideal (𝓞 K)} (hc : c ≠ ⊥) {U V : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V) :
    conv3 c (truncLe U mobiusK) (truncLe V vonMangoldtK) =
      ∑ d ∈ idealsNormLe K U, ∑ e ∈ idealsNormLe K V,
        if d * e ∣ c then mobiusK d * vonMangoldtK e else 0 := by
  have inner : ∀ d : Ideal (𝓞 K),
      ∑ e ∈ idealDivs c,
          (if d * e ∣ c then truncLe U mobiusK d * truncLe V vonMangoldtK e else 0) =
        ∑ e ∈ idealsNormLe K V,
          (if d * e ∣ c then truncLe U mobiusK d * vonMangoldtK e else 0) := by
    intro d
    refine sum_idealDivs_eq hc hV _ _ (fun e _ hlt => ?_) (fun e hn => ?_) (fun e he => ?_)
    · rw [truncLe_of_lt vonMangoldtK hlt, mul_zero, ite_self]
    · rw [ite_eq_right fun h => hn (dvd_of_mul_left_dvd h)]
    · rw [truncLe_of_le vonMangoldtK ((mem_idealsNormLe hV).mp he).2]
  have outer : ∑ d ∈ idealDivs c, ∑ e ∈ idealsNormLe K V,
        (if d * e ∣ c then truncLe U mobiusK d * vonMangoldtK e else 0) =
      ∑ d ∈ idealsNormLe K U, ∑ e ∈ idealsNormLe K V,
        (if d * e ∣ c then mobiusK d * vonMangoldtK e else 0) := by
    refine sum_idealDivs_eq hc hU _ _ (fun d _ hlt => ?_) (fun d hn => ?_) (fun d hd => ?_)
    · simp only [truncLe_of_lt mobiusK hlt, zero_mul, ite_self, sum_const_zero]
    · exact sum_eq_zero fun e _ => ite_eq_right fun h => hn (dvd_of_mul_right_dvd h)
    · rw [truncLe_of_le mobiusK ((mem_idealsNormLe hU).mp hd).2]
  unfold conv3
  rw [sum_congr rfl fun d _ => inner d]
  exact outer

/-! ## The three terms -/

/-- Generators of one ideal inside the box. -/
lemma exists_card_gen_le (β : Basis ι ℤ a) : ∃ C : ℝ, 0 ≤ C ∧ ∀ Rc : ℝ, 1 ≤ Rc →
    ∀ F : Finset (ι → ℤ), (∀ v ∈ F, canNorm ((pt β v : 𝓞 K) : K) ≤ Rc) →
    ∀ J : Ideal (𝓞 K), J ≠ ⊥ →
      ((F.filter (fun v => Ideal.span {pt β v} = J)).card : ℝ) ≤
        Nat.card (NumberField.Units.torsion K) *
          (2 * C * Real.log Rc + 1) ^ NumberField.Units.rank K := by
  obtain ⟨C, hC, h⟩ := card_fibre_span_le (K := K)
  refine ⟨C, hC, fun Rc hRc F hF J hJ => ?_⟩
  have := h Rc hRc (F.image (pt β)) J hJ (fun x hx => by
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hx; exact hF v hv)
  rw [filter_image, card_image_of_injective _ (TypeII.pt_injective β)] at this
  exact this

/-- **The `Λ_{≤V}` term.** -/
theorem term1_le (β : Basis ι ℤ a) (R : ℤ) (S : Set (ι → ℝ)) (θ : ι → ℝ) {V : ℝ} (hV : 1 ≤ V)
    (G : ℝ) (hG : ∀ c : Ideal (𝓞 K), c ≠ ⊥ →
      (((latticeIn S R).filter (fun v => Ideal.span {pt β v} = a * c)).card : ℝ) ≤ G) :
    ‖∑ v ∈ (latticeIn S R).filter (fun v => pt β v ≠ 0),
        ((truncLe V vonMangoldtK (TypeII.quoI β v) : ℝ) : ℂ) * eK (ph θ v)‖ ≤
      Real.log V * (((idealsNormLe K V).card : ℝ) * G) := by
  have hV0 : 0 ≤ V := by linarith
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ v ∈ (latticeIn S R).filter (fun v => pt β v ≠ 0),
      ‖((truncLe V vonMangoldtK (TypeII.quoI β v) : ℝ) : ℂ) * eK (ph θ v)‖ ≤
        if (Ideal.absNorm (TypeII.quoI β v) : ℝ) ≤ V then Real.log V else 0 := by
    intro v hv
    have hc := TypeII.quoI_ne_bot β (mem_filter.mp hv).2
    rw [norm_mul, norm_eK, mul_one, Complex.norm_real, Real.norm_eq_abs]
    by_cases h : (Ideal.absNorm (TypeII.quoI β v) : ℝ) ≤ V
    · rw [ite_eq_left h, truncLe_of_le _ h, abs_of_nonneg (TypeII.vonMangoldtK_nonneg _)]
      exact (TypeII.vonMangoldtK_le_log hc).trans
        (Real.log_le_log (by exact_mod_cast absNorm_pos hc) h)
    · rw [ite_eq_right h, truncLe_of_lt _ (not_le.mp h), abs_zero]
  refine (sum_le_sum hterm).trans ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Real.log_nonneg hV)
  have hsub : ((latticeIn S R).filter (fun v => pt β v ≠ 0)).filter
        (fun v => (Ideal.absNorm (TypeII.quoI β v) : ℝ) ≤ V) ⊆
      (idealsNormLe K V).biUnion
        (fun c => (latticeIn S R).filter (fun v => Ideal.span {pt β v} = a * c)) := by
    intro v hv
    obtain ⟨hvB, hle⟩ := mem_filter.mp hv
    obtain ⟨hvL, hv0⟩ := mem_filter.mp hvB
    exact mem_biUnion.mpr ⟨TypeII.quoI β v,
      (mem_idealsNormLe hV0).mpr ⟨TypeII.quoI_ne_bot β hv0, hle⟩,
      mem_filter.mpr ⟨hvL, TypeII.span_pt_eq β v⟩⟩
  calc ((((latticeIn S R).filter (fun v => pt β v ≠ 0)).filter
        (fun v => (Ideal.absNorm (TypeII.quoI β v) : ℝ) ≤ V)).card : ℝ)
      ≤ (((idealsNormLe K V).biUnion
        (fun c => (latticeIn S R).filter (fun v => Ideal.span {pt β v} = a * c))).card : ℝ) := by
        exact_mod_cast card_le_card hsub
    _ ≤ ∑ c ∈ idealsNormLe K V,
          (((latticeIn S R).filter (fun v => Ideal.span {pt β v} = a * c)).card : ℝ) := by
        exact_mod_cast card_biUnion_le
    _ ≤ ∑ c ∈ idealsNormLe K V, G :=
        sum_le_sum fun c hc => hG c ((mem_idealsNormLe hV0).mp hc).1
    _ = ((idealsNormLe K V).card : ℝ) * G := by rw [sum_const, nsmul_eq_mul]

/-- **The log-weighted Type I term.** -/
theorem term2_le (ha : a ≠ ⊥) (β : Basis ι ℤ a) (R : ℤ) {S : Set (ι → ℝ)} (hS : Convex ℝ S)
    (θ : ι → ℝ) {U : ℝ} (hU : 1 ≤ U) (T : Ideal (𝓞 K) → ℝ)
    (hT : ∀ d ∈ idealsNormLe K U, ∀ S' : Set (ι → ℝ), Convex ℝ S' →
      ‖∑ v ∈ (latticeIn S' R).filter (fun v => pt β v ∈ d * a), eK (ph θ v)‖ ≤ T d)
    (Rc : ℝ) (hRc1 : 1 ≤ Rc)
    (hRc : ∀ v ∈ latticeIn S R, canNorm ((pt β v : 𝓞 K) : K) ≤ Rc) :
    ‖∑ v ∈ (latticeIn S R).filter (fun v => pt β v ≠ 0),
        ((∑ d ∈ idealDivs (TypeII.quoI β v), truncLe U mobiusK d *
          (Real.log (Ideal.absNorm (TypeII.quoI β v)) - Real.log (Ideal.absNorm d)) : ℝ) : ℂ) *
          eK (ph θ v)‖ ≤
      ∑ d ∈ idealsNormLe K U, (2 * T d + 1) *
        (3 * finrank ℚ K * (finrank ℚ K * Real.log Rc)
          + Real.log (Ideal.absNorm a) + Real.log U) := by
  have hU0 : 0 ≤ U := by linarith
  have hv : ∀ v ∈ (latticeIn S R).filter (fun v => pt β v ≠ 0),
      ((∑ d ∈ idealDivs (TypeII.quoI β v), truncLe U mobiusK d *
          (Real.log (Ideal.absNorm (TypeII.quoI β v)) - Real.log (Ideal.absNorm d)) : ℝ) : ℂ) *
          eK (ph θ v) =
      ∑ d ∈ idealsNormLe K U, if pt β v ∈ d * a then (mobiusK d : ℂ) * (eK (ph θ v) *
        ((Real.log (Ideal.absNorm (TypeII.quoI β v)) - Real.log (Ideal.absNorm d) : ℝ) : ℂ))
        else 0 := by
    intro v hvB
    have hc := TypeII.quoI_ne_bot β (mem_filter.mp hvB).2
    rw [show (∑ d ∈ idealDivs (TypeII.quoI β v), truncLe U mobiusK d *
          (Real.log (Ideal.absNorm (TypeII.quoI β v)) - Real.log (Ideal.absNorm d))) =
        ∑ d ∈ idealsNormLe K U, if d ∣ TypeII.quoI β v then mobiusK d *
          (Real.log (Ideal.absNorm (TypeII.quoI β v)) - Real.log (Ideal.absNorm d)) else 0
        from sum_idealDivs_truncLe hc hU0 mobiusK _]
    rw [Complex.ofReal_sum, sum_mul]
    refine sum_congr rfl fun d _ => ?_
    by_cases h : pt β v ∈ d * a
    · rw [ite_eq_left h, ite_eq_left ((dvd_quoI_iff ha β v d).mpr h), Complex.ofReal_mul]; ring
    · rw [ite_eq_right h, ite_eq_right (mt (dvd_quoI_iff ha β v d).mp h), Complex.ofReal_zero, zero_mul]
  rw [sum_congr rfl hv, sum_comm]
  have hd : ∀ d ∈ idealsNormLe K U,
      ∑ v ∈ (latticeIn S R).filter (fun v => pt β v ≠ 0),
        (if pt β v ∈ d * a then (mobiusK d : ℂ) * (eK (ph θ v) *
          ((Real.log (Ideal.absNorm (TypeII.quoI β v)) - Real.log (Ideal.absNorm d) : ℝ) : ℂ))
          else 0) =
      (mobiusK d : ℂ) *
        ∑ v ∈ (latticeIn S R).filter (fun v => pt β v ∈ d * a ∧ pt β v ≠ 0),
          eK (ph θ v) *
          ((Real.log (Ideal.absNorm (TypeII.quoI β v)) - Real.log (Ideal.absNorm d) : ℝ) : ℂ) := by
    intro d _
    rw [← sum_filter, mul_sum, filter_filter]
    exact sum_congr (filter_congr fun v _ => and_comm) fun _ _ => rfl
  rw [sum_congr rfl hd]
  refine (norm_sum_le _ _).trans (sum_le_sum fun d hdU => ?_)
  have hdm := (mem_idealsNormLe hU0).mp hdU
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h1 := norm_sum_log_le ha β d R hS θ (T d) (hT d hdU) Rc hRc1 hRc
  have hTd : 0 ≤ T d := (norm_nonneg _).trans (hT d hdU S hS)
  have hlog : Real.log (Ideal.absNorm d) ≤ Real.log U :=
    Real.log_le_log (by exact_mod_cast absNorm_pos hdm.1) hdm.2
  refine (mul_le_mul (abs_mobiusK_le d) h1 (norm_nonneg _) zero_le_one).trans ?_
  rw [one_mul]
  exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)

lemma sum_vonMangoldt_regroup {U V : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V) (F : Ideal (𝓞 K) → ℝ)
    (hF : ∀ m ∈ idealsNormLe K (U * V), 0 ≤ F m) :
    ∑ d ∈ idealsNormLe K U, ∑ e ∈ idealsNormLe K V, vonMangoldtK e * F (d * e) ≤
      ∑ m ∈ idealsNormLe K (U * V), F m * Real.log (Ideal.absNorm m) := by
  have hUV : 0 ≤ U * V := mul_nonneg hU hV
  rw [sum_comm]
  have step1 : ∀ e ∈ idealsNormLe K V,
      ∑ d ∈ idealsNormLe K U, vonMangoldtK e * F (d * e) ≤
        ∑ m ∈ idealsNormLe K (U * V), if e ∣ m then vonMangoldtK e * F m else 0 := by
    intro e he
    have hem := (mem_idealsNormLe hV).mp he
    rw [← sum_filter, ← mul_sum, ← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (TypeII.vonMangoldtK_nonneg e)
    have hinj : Set.InjOn (fun d : Ideal (𝓞 K) => d * e)
        (idealsNormLe K U : Set (Ideal (𝓞 K))) :=
      fun x _ y _ h => mul_right_cancel₀ (show e ≠ 0 from hem.1) h
    rw [← sum_image (f := F) hinj]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun m hm _ => hF m (mem_filter.mp hm).1)
    intro m hm
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hm
    have hdm := (mem_idealsNormLe hU).mp hd
    refine mem_filter.mpr ⟨(mem_idealsNormLe hUV).mpr ⟨mul_ne_zero hdm.1 hem.1, ?_⟩,
      dvd_mul_left e d⟩
    rw [map_mul, Nat.cast_mul]
    exact mul_le_mul hdm.2 hem.2 (Nat.cast_nonneg _) hU
  refine (sum_le_sum step1).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun m hm => ?_
  have hmm := (mem_idealsNormLe hUV).mp hm
  rw [← sum_idealDivs_vonMangoldtK m hmm.1, mul_sum, ← sum_filter]
  calc ∑ e ∈ (idealsNormLe K V).filter (fun e => e ∣ m), vonMangoldtK e * F m
      ≤ ∑ e ∈ idealDivs m, vonMangoldtK e * F m :=
        sum_le_sum_of_subset_of_nonneg
          (fun e he => (mem_idealDivs hmm.1).mpr (mem_filter.mp he).2)
          (fun e _ _ => mul_nonneg (TypeII.vonMangoldtK_nonneg e) (hF m hm))
    _ = ∑ e ∈ idealDivs m, F m * vonMangoldtK e := sum_congr rfl fun _ _ => mul_comm _ _

/-- **The `conv3` Type I term.** -/
theorem term3_le (ha : a ≠ ⊥) (β : Basis ι ℤ a) (R : ℤ) {S : Set (ι → ℝ)} (hS : Convex ℝ S)
    (θ : ι → ℝ) {U V : ℝ} (hU : 1 ≤ U) (hV : 1 ≤ V) (T : Ideal (𝓞 K) → ℝ)
    (hT : ∀ m ∈ idealsNormLe K (U * V), ∀ S' : Set (ι → ℝ), Convex ℝ S' →
      ‖∑ v ∈ (latticeIn S' R).filter (fun v => pt β v ∈ m * a), eK (ph θ v)‖ ≤ T m) :
    ‖∑ v ∈ (latticeIn S R).filter (fun v => pt β v ≠ 0),
        ((conv3 (TypeII.quoI β v) (truncLe U mobiusK) (truncLe V vonMangoldtK) : ℝ) : ℂ) *
          eK (ph θ v)‖ ≤
      Real.log (U * V) * ∑ m ∈ idealsNormLe K (U * V), (2 * T m + 1) := by
  have hU0 : 0 ≤ U := by linarith
  have hV0 : 0 ≤ V := by linarith
  have hUV0 : 0 ≤ U * V := mul_nonneg hU0 hV0
  have hTm : ∀ m ∈ idealsNormLe K (U * V), 0 ≤ T m := fun m hm =>
    (norm_nonneg _).trans (hT m hm S hS)
  have hv : ∀ v ∈ (latticeIn S R).filter (fun v => pt β v ≠ 0),
      ((conv3 (TypeII.quoI β v) (truncLe U mobiusK) (truncLe V vonMangoldtK) : ℝ) : ℂ) *
          eK (ph θ v) =
      ∑ d ∈ idealsNormLe K U, ∑ e ∈ idealsNormLe K V,
        if pt β v ∈ d * e * a then (mobiusK d : ℂ) * (vonMangoldtK e : ℂ) * eK (ph θ v)
        else 0 := by
    intro v hvB
    have hc := TypeII.quoI_ne_bot β (mem_filter.mp hvB).2
    rw [conv3_trunc_eq hc hU0 hV0, Complex.ofReal_sum, sum_mul]
    refine sum_congr rfl fun d _ => ?_
    rw [Complex.ofReal_sum, sum_mul]
    refine sum_congr rfl fun e _ => ?_
    by_cases h : pt β v ∈ d * e * a
    · rw [ite_eq_left h, ite_eq_left ((dvd_quoI_iff ha β v (d * e)).mpr h), Complex.ofReal_mul]
    · rw [ite_eq_right h, ite_eq_right (mt (dvd_quoI_iff ha β v (d * e)).mp h), Complex.ofReal_zero,
        zero_mul]
  rw [sum_congr rfl hv, sum_comm]
  have hde : ∀ d ∈ idealsNormLe K U, ∀ e ∈ idealsNormLe K V,
      ‖∑ v ∈ (latticeIn S R).filter (fun v => pt β v ≠ 0),
        (if pt β v ∈ d * e * a then (mobiusK d : ℂ) * (vonMangoldtK e : ℂ) * eK (ph θ v)
          else 0)‖ ≤ vonMangoldtK e * (2 * T (d * e) + 1) := by
    intro d hd e he
    have hdm := (mem_idealsNormLe hU0).mp hd
    have hem := (mem_idealsNormLe hV0).mp he
    have hmem : d * e ∈ idealsNormLe K (U * V) := by
      refine (mem_idealsNormLe hUV0).mpr ⟨mul_ne_zero hdm.1 hem.1, ?_⟩
      rw [map_mul, Nat.cast_mul]
      exact mul_le_mul hdm.2 hem.2 (Nat.cast_nonneg _) hU0
    have hrw : ∑ v ∈ (latticeIn S R).filter (fun v => pt β v ≠ 0),
        (if pt β v ∈ d * e * a then (mobiusK d : ℂ) * (vonMangoldtK e : ℂ) * eK (ph θ v)
          else 0) =
        ((mobiusK d : ℂ) * (vonMangoldtK e : ℂ)) *
          ∑ v ∈ (latticeIn S R).filter (fun v => pt β v ∈ d * e * a ∧ pt β v ≠ 0),
            eK (ph θ v) := by
      rw [← sum_filter, mul_sum, filter_filter]
      exact sum_congr (filter_congr fun v _ => and_comm) fun _ _ => rfl
    rw [hrw, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (TypeII.vonMangoldtK_nonneg e)]
    have h1 := norm_sum_nonzero_le β (d * e * a) R θ (T (d * e)) (hT _ hmem S hS)
      (hT _ hmem _ (hS.inter convex_empty))
    have hΛ := TypeII.vonMangoldtK_nonneg e
    have hμ := abs_mobiusK_le d
    have hT0 := hTm _ hmem
    calc |mobiusK d| * vonMangoldtK e *
          ‖∑ v ∈ (latticeIn S R).filter (fun v => pt β v ∈ d * e * a ∧ pt β v ≠ 0),
            eK (ph θ v)‖
        ≤ 1 * vonMangoldtK e * (2 * T (d * e) + 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hμ hΛ) h1 (norm_nonneg _)
            (by rw [one_mul]; exact hΛ)
      _ = vonMangoldtK e * (2 * T (d * e) + 1) := by ring
  have hstep : ‖∑ d ∈ idealsNormLe K U, ∑ v ∈ (latticeIn S R).filter (fun v => pt β v ≠ 0),
      ∑ e ∈ idealsNormLe K V,
        (if pt β v ∈ d * e * a then (mobiusK d : ℂ) * (vonMangoldtK e : ℂ) * eK (ph θ v)
          else 0)‖ ≤
      ∑ d ∈ idealsNormLe K U, ∑ e ∈ idealsNormLe K V,
        vonMangoldtK e * (2 * T (d * e) + 1) := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun d hd => ?_)
    rw [sum_comm]
    exact (norm_sum_le _ _).trans (sum_le_sum fun e he => hde d hd e he)
  refine hstep.trans ?_
  refine (sum_vonMangoldt_regroup hU0 hV0 (fun m => 2 * T m + 1)
    (fun m hm => by have := hTm m hm; linarith)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun m hm => ?_
  have hmm := (mem_idealsNormLe hUV0).mp hm
  have h0 := hTm m hm
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right
    (Real.log_le_log (by exact_mod_cast absNorm_pos hmm.1) hmm.2) (by linarith)

/-- **The non-bilinear Vaughan terms.** -/
theorem vaughanRest_sum_le (ha : a ≠ ⊥) (β : Basis ι ℤ a) (R : ℤ) {S : Set (ι → ℝ)}
    (hS : Convex ℝ S) (θ : ι → ℝ) {U V : ℝ} (hU : 1 ≤ U) (hV : 1 ≤ V)
    (T : Ideal (𝓞 K) → ℝ)
    (hT : ∀ m ∈ idealsNormLe K (U * V), ∀ S' : Set (ι → ℝ), Convex ℝ S' →
      ‖∑ v ∈ (latticeIn S' R).filter (fun v => pt β v ∈ m * a), eK (ph θ v)‖ ≤ T m)
    (Rc : ℝ) (hRc1 : 1 ≤ Rc)
    (hRc : ∀ v ∈ latticeIn S R, canNorm ((pt β v : 𝓞 K) : K) ≤ Rc)
    (G : ℝ) (hG : ∀ c : Ideal (𝓞 K), c ≠ ⊥ →
      (((latticeIn S R).filter (fun v => Ideal.span {pt β v} = a * c)).card : ℝ) ≤ G) :
    ‖∑ v ∈ (latticeIn S R).filter (fun v => pt β v ≠ 0),
        ((TypeII.vaughanRest U V (TypeII.quoI β v) : ℝ) : ℂ) * eK (ph θ v)‖ ≤
      Real.log V * (((idealsNormLe K V).card : ℝ) * G)
        + ∑ d ∈ idealsNormLe K U, (2 * T d + 1) *
            (3 * finrank ℚ K * (finrank ℚ K * Real.log Rc)
              + Real.log (Ideal.absNorm a) + Real.log U)
        + Real.log (U * V) * ∑ m ∈ idealsNormLe K (U * V), (2 * T m + 1) := by
  have hU0 : 0 ≤ U := by linarith
  have hsub : idealsNormLe K U ⊆ idealsNormLe K (U * V) :=
    TypeII.idealsNormLe_mono hU0 (le_mul_of_one_le_right hU0 hV)
  have hsplit : ∑ v ∈ (latticeIn S R).filter (fun v => pt β v ≠ 0),
        ((TypeII.vaughanRest U V (TypeII.quoI β v) : ℝ) : ℂ) * eK (ph θ v) =
      ∑ v ∈ (latticeIn S R).filter (fun v => pt β v ≠ 0),
          ((truncLe V vonMangoldtK (TypeII.quoI β v) : ℝ) : ℂ) * eK (ph θ v)
        + ∑ v ∈ (latticeIn S R).filter (fun v => pt β v ≠ 0),
          ((∑ d ∈ idealDivs (TypeII.quoI β v), truncLe U mobiusK d *
            (Real.log (Ideal.absNorm (TypeII.quoI β v)) - Real.log (Ideal.absNorm d)) : ℝ) : ℂ) *
            eK (ph θ v)
        - ∑ v ∈ (latticeIn S R).filter (fun v => pt β v ≠ 0),
          ((conv3 (TypeII.quoI β v) (truncLe U mobiusK) (truncLe V vonMangoldtK) : ℝ) : ℂ) *
            eK (ph θ v) := by
    rw [← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun v _ => ?_
    simp only [TypeII.vaughanRest, Complex.ofReal_sub, Complex.ofReal_add]
    ring
  rw [hsplit]
  have t1 := term1_le β R S θ hV G hG
  have t2 := term2_le ha β R hS θ hU T (fun d hd => hT d (hsub hd)) Rc hRc1 hRc
  have t3 := term3_le ha β R hS θ hU hV T hT
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add ((norm_add_le _ _).trans (add_le_add t1 t2)) t3)

end ManinKP.Kai

end

/-! # F11 (KaiCor92U2 campaign): `MinorArcPrimeBound` from the Type II estimate

**`minorArcPrimeBound_of_typeII : TypeII.TypeIIFinal → MinorArcPrimeBound`.**

The Type I input is `typeICountHalf` (proved). Vaughan's identity (`lam_sum_vaughan_restricted`)
is run with `U = V = (log N)^c`, `c` from `TypeIIFinal`. The Type I level is then
`UV = (log N)^{2c}`, inside the range of `typeICountHalf` for large `N`. Everything is at the one
scale `R = ⌊N⌋`. The non-bilinear terms are `vaughanRest_sum_le`.
-/

set_option linter.unusedSectionVars false

namespace ManinKP.Kai

open ManinKP.PrimeAP3 NumberField Module Finset Filter Asymptotics

open scoped Classical

lemma majorArc_mono_minor {ι : Type*} [Fintype ι] [DecidableEq ι] {L L' N : ℝ} (hL : L ≤ L')
    (hN : 0 < N) {θ : ι → ℝ} (h : MajorArc L N θ) : MajorArc L' N θ := by
  obtain ⟨q, hq1, hqL, r, hr⟩ := h
  refine ⟨q, hq1, hqL.trans hL, r, fun i => (hr i).trans ?_⟩
  gcongr

lemma rpow_bound {ℓ N : ℝ} (hℓ : 1 ≤ ℓ) (hN : 1 ≤ N) {P e A : ℝ} (he : e + A ≤ P)
    (hP : ℓ ^ P ≤ N) {n : ℕ} (hn : n ≠ 0) : ℓ ^ e ≤ N ^ n * ℓ ^ (-A) := by
  have hℓ0 : 0 < ℓ := by linarith
  have h1 : ℓ ^ e = ℓ ^ (e + A) * ℓ ^ (-A) := by
    rw [← Real.rpow_add hℓ0]; congr 1; ring
  rw [h1]
  have hz : 0 ≤ ℓ ^ (-A) := Real.rpow_nonneg hℓ0.le _
  refine mul_le_mul_of_nonneg_right ?_ hz
  exact ((Real.rpow_le_rpow_of_exponent_le hℓ he).trans hP).trans (le_self_pow₀ hN hn)

set_option maxHeartbeats 3200000 in
/-- **`MinorArcPrimeBound` from the final Type II estimate.** -/
theorem minorArcPrimeBound_of_typeII (hII : TypeII.TypeIIFinal) : MinorArcPrimeBound := by
  intro K _ _ ι _ _ CK hCK a ha β hβ A hA
  obtain ⟨B1, C1, N1, hB1, hI⟩ := typeICountHalf K CK hCK a ha β hβ (A + 1) (by linarith)
  obtain ⟨B2, c, C2, N2, hB2, hc, hIIa⟩ := hII K CK hCK a ha β hβ A (by linarith)
  obtain ⟨Cv, hCv, hvaughan⟩ := TypeII.lam_sum_vaughan_restricted ha β
  obtain ⟨Cg, hCg, hgen⟩ := exists_card_gen_le β
  obtain ⟨C0, hC0, hcard⟩ := TypeII.exists_card_idealsNormLe_le K
  have hn0 : Fintype.card ι ≠ 0 := by
    rw [card_eq_finrank_Q β ha]; exact (Module.finrank_pos).ne'
  -- constants
  obtain ⟨Cβ, hCβ⟩ : ∃ Cβ : ℝ, Cβ = ∑ i, ‖cvec β i‖ := ⟨_, rfl⟩
  have hCβ0 : 0 ≤ Cβ := by rw [hCβ]; exact sum_nonneg fun _ _ => norm_nonneg _
  have hlogβ : 0 ≤ Real.log (1 + Cβ) := Real.log_nonneg (by linarith)
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = 1 + Real.log (1 + Cβ) := ⟨_, rfl⟩
  have hκ1 : 1 ≤ κ := by rw [hκ]; linarith
  have hκ0 : 0 ≤ κ := by linarith
  obtain ⟨nK, hnK⟩ : ∃ nK : ℝ, nK = (finrank ℚ K : ℝ) := ⟨_, rfl⟩
  have hnK0 : 0 ≤ nK := by rw [hnK]; exact Nat.cast_nonneg _
  obtain ⟨lNa, hlNa⟩ : ∃ lNa : ℝ, lNa = Real.log (Ideal.absNorm a) := ⟨_, rfl⟩
  have hlNa0 : 0 ≤ lNa := by rw [hlNa]; exact Real.log_natCast_nonneg _
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℝ, K₁ = 3 * nK * (nK * κ) + lNa + c := ⟨_, rfl⟩
  have hK₁0 : 0 ≤ K₁ := by
    rw [hK₁]
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hnK0) (mul_nonneg hnK0 hκ0)
    linarith
  obtain ⟨Kg, hKg⟩ : ∃ Kg : ℝ, Kg = 2 * Cg * κ + 1 := ⟨_, rfl⟩
  have hKg0 : 0 ≤ Kg := by
    rw [hKg]; have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hCg) hκ0; linarith
  obtain ⟨wt, hwt⟩ : ∃ wt : ℝ, wt = (Nat.card (NumberField.Units.torsion K) : ℝ) := ⟨_, rfl⟩
  have hwt0 : 0 ≤ wt := by rw [hwt]; exact Nat.cast_nonneg _
  obtain ⟨r, hr⟩ : ∃ r : ℕ, r = NumberField.Units.rank K := ⟨_, rfl⟩
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ, P = 4 * c + B1 + A + 2 + r := ⟨_, rfl⟩
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  obtain ⟨N3, hN3⟩ := eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop P one_pos).bound one_pos)
  refine ⟨max B1 B2, C2 + (K₁ + 2 * c) * (2 * C1 + C0) + c * C0 * wt * Kg ^ r,
    max (max N1 N2) (max N3 (Real.exp 1)), lt_max_of_lt_left hB1, ?_⟩
  intro N hN S hS _ θ hθ
  have hN1 : N1 ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hN2 : N2 ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hN3' : N3 ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hNe : Real.exp 1 ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hNpos : 0 < N := (Real.exp_pos 1).trans_le hNe
  have hN1' : 1 ≤ N := by linarith [Real.add_one_le_exp (1 : ℝ)]
  obtain ⟨ℓ, hℓdef⟩ : ∃ ℓ : ℝ, ℓ = Real.log N := ⟨_, rfl⟩
  have hℓ : 1 ≤ ℓ := by
    rw [hℓdef, ← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hNe
  have hℓ0 : 0 < ℓ := by linarith
  rw [← hℓdef] at hθ ⊢
  have hP : ℓ ^ P ≤ N := by
    have h := hN3 N hN3'
    rw [← hℓdef, Real.norm_of_nonneg (Real.rpow_nonneg hℓ0.le _), Real.rpow_one,
      Real.norm_of_nonneg hNpos.le, one_mul] at h
    exact h
  -- minor arcs at both levels
  have hθ1 : ¬ MajorArc (ℓ ^ B1) N θ := fun h =>
    hθ (majorArc_mono_minor (Real.rpow_le_rpow_of_exponent_le hℓ (le_max_left _ _)) hNpos h)
  have hθ2 : ¬ MajorArc (ℓ ^ B2) N θ := fun h =>
    hθ (majorArc_mono_minor (Real.rpow_le_rpow_of_exponent_le hℓ (le_max_right _ _)) hNpos h)
  -- the Vaughan parameter
  obtain ⟨U, hUdef⟩ : ∃ U : ℝ, U = ℓ ^ c := ⟨_, rfl⟩
  have hU1 : 1 ≤ U := by rw [hUdef]; exact Real.one_le_rpow hℓ hc.le
  have hU0 : 0 < U := by linarith
  have hUU : U * U = ℓ ^ (2 * c) := by
    rw [hUdef, ← Real.rpow_add hℓ0]; congr 1; ring
  have hUU0 : 0 ≤ U * U := by positivity
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = N ^ Fintype.card ι := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = ℓ ^ (-A) := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hz0 : 0 ≤ z := by rw [hz]; exact Real.rpow_nonneg hℓ0.le _
  have hxz0 : 0 ≤ x * z := mul_nonneg hx0 hz0
  -- Type I at level `U * U`
  have hlevel : (U * U) ^ 2 ≤ (N * ℓ ^ (-B1)) ^ Fintype.card ι := by
    have h1 : (U * U) ^ 2 = ℓ ^ (4 * c) := by
      rw [hUU, ← Real.rpow_natCast, ← Real.rpow_mul hℓ0.le]; congr 1; push_cast; ring
    have h2 : ℓ ^ (4 * c) ≤ N * ℓ ^ (-B1) := by
      have h := rpow_bound hℓ hN1' (P := P) (e := 4 * c) (A := B1)
        (by rw [hPdef]; linarith) hP one_ne_zero
      rwa [pow_one] at h
    have h3 : 1 ≤ N * ℓ ^ (-B1) :=
      (Real.one_le_rpow hℓ (by linarith)).trans h2
    rw [h1]
    exact h2.trans (le_self_pow₀ h3 hn0)
  rw [hℓdef] at hlevel hθ1 hθ2
  obtain ⟨T, hT, hTsum⟩ := hI N hN1 (U * U) hlevel θ hθ1
  rw [← hℓdef] at hTsum
  have hT' : ∀ m ∈ idealsNormLe K (U * U), ∀ S' : Set (ι → ℝ), Convex ℝ S' →
      ‖∑ v ∈ (latticeIn S' ⌊N⌋).filter (fun v => pt β v ∈ m * a), eK (ph θ v)‖ ≤ T m := by
    intro m hm S' hS'
    have h := hT m hm S' hS'
    rw [boxPts_one_zero] at h
    have e : ∀ v : ι → ℤ, eK (ph θ v) = eC (dot θ v) := fun v => by
      rw [eK_eq_eC, ph_eq_dot]
    simp only [e]
    exact h
  have hTnn : ∀ m ∈ idealsNormLe K (U * U), 0 ≤ T m := fun m hm =>
    (norm_nonneg _).trans (hT' m hm S hS)
  -- the box
  have hfloor0 : (0 : ℤ) ≤ ⌊N⌋ := Int.floor_nonneg.mpr hNpos.le
  have hfloor0' : (0 : ℝ) ≤ (⌊N⌋ : ℝ) := by exact_mod_cast hfloor0
  have hfl : (⌊N⌋ : ℝ) ≤ N := Int.floor_le N
  obtain ⟨Rc, hRcdef⟩ : ∃ Rc : ℝ, Rc = (1 + Cβ) * N := ⟨_, rfl⟩
  have hRc1 : 1 ≤ Rc := by
    rw [hRcdef]; have hh := mul_nonneg hCβ0 hNpos.le; linarith
  have hRc : ∀ v ∈ latticeIn S ⌊N⌋, canNorm ((pt β v : 𝓞 K) : K) ≤ Rc := by
    intro v hv
    have hb : ∀ i, |(v i : ℝ)| ≤ (⌊N⌋ : ℝ) := fun i => by
      exact_mod_cast (mem_latticeIn.mp hv).1 i
    have h := TypeII.canNorm_pt_le β v hfloor0' hb
    rw [← hCβ] at h
    rw [hRcdef]
    have hh := mul_le_mul_of_nonneg_left hfl hCβ0; linarith
  have hlogRc0 : 0 ≤ Real.log Rc := Real.log_nonneg hRc1
  have hlogRc : Real.log Rc ≤ κ * ℓ := by
    rw [hRcdef, Real.log_mul (by linarith) hNpos.ne', ← hℓdef, hκ]
    have hh := mul_le_mul_of_nonneg_left hℓ hlogβ; linarith
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = wt * (2 * Cg * Real.log Rc + 1) ^ r := ⟨_, rfl⟩
  have hbase0 : 0 ≤ 2 * Cg * Real.log Rc + 1 := by
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hCg) hlogRc0; linarith
  have hG0 : 0 ≤ G := by rw [hG]; exact mul_nonneg hwt0 (pow_nonneg hbase0 _)
  have hGle : ∀ c' : Ideal (𝓞 K), c' ≠ ⊥ →
      (((latticeIn S ⌊N⌋).filter (fun v => Ideal.span {pt β v} = a * c')).card : ℝ) ≤ G := by
    intro c' hc'
    rw [hG, hwt, hr]
    exact hgen Rc hRc1 (latticeIn S ⌊N⌋) hRc (a * c') (mul_ne_zero ha hc')
  have hrest := vaughanRest_sum_le ha β ⌊N⌋ hS θ hU1 hU1 T hT' Rc hRc1 hRc G hGle
  -- Vaughan and Type II
  have hid := hvaughan ⌊N⌋ hfloor0 S U U (Cv * (⌊N⌋ : ℝ) ^ finrank ℚ K) le_rfl θ
  have hbil := hIIa N hN2 U U (by rw [hUdef, hℓdef]) (by rw [hUdef, hℓdef])
    (Cv * (⌊N⌋ : ℝ) ^ finrank ℚ K) S hS θ hθ2
  rw [← hℓdef, ← hx, ← hz] at hbil
  have hgoal : ∑ v ∈ boxPts N S 1 0, (lam β v : ℂ) * eC (dot θ v) =
      ∑ v ∈ latticeIn S ⌊N⌋, (lam β v : ℂ) * eK (ph θ v) := by
    rw [boxPts_one_zero]
    exact sum_congr rfl fun v _ => by rw [eK_eq_eC]; rfl
  rw [hgoal, hid, ← hx, ← hz]
  refine (norm_add_le _ _).trans ?_
  -- numerics
  have hsub : idealsNormLe K U ⊆ idealsNormLe K (U * U) :=
    TypeII.idealsNormLe_mono hU0.le (le_mul_of_one_le_right hU0.le hU1)
  have hcardUU : ((idealsNormLe K (U * U)).card : ℝ) ≤ C0 * ℓ ^ (2 * c) := by
    rw [← hUU]; exact hcard _ hUU0
  have hcardU : ((idealsNormLe K U).card : ℝ) ≤ C0 * U := hcard _ hU0.le
  obtain ⟨S2, hS2⟩ : ∃ S2 : ℝ, S2 = ∑ m ∈ idealsNormLe K (U * U), (2 * T m + 1) := ⟨_, rfl⟩
  have hS2le : S2 ≤ 2 * (C1 * x * ℓ ^ (-(A + 1))) + C0 * ℓ ^ (2 * c) := by
    rw [hS2, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
    rw [← hx] at hTsum
    linarith
  have hS2nn : 0 ≤ S2 := by
    rw [hS2]; exact sum_nonneg fun m hm => by have := hTnn m hm; linarith
  have hlogℓ : Real.log ℓ ≤ ℓ := by have := Real.log_le_sub_one_of_pos hℓ0; linarith
  have hlogU0 : 0 ≤ Real.log U := Real.log_nonneg hU1
  have hlogU : Real.log U ≤ c * ℓ := by
    rw [hUdef, Real.log_rpow hℓ0]; exact mul_le_mul_of_nonneg_left hlogℓ hc.le
  have hlogUU : Real.log (U * U) ≤ 2 * c * ℓ := by
    rw [Real.log_mul hU0.ne' hU0.ne']; linarith
  have hlogUU0 : 0 ≤ Real.log (U * U) := by
    rw [Real.log_mul hU0.ne' hU0.ne']; linarith
  obtain ⟨Kq, hKq⟩ : ∃ Kq : ℝ, Kq = 3 * (finrank ℚ K : ℝ) * ((finrank ℚ K : ℝ) * Real.log Rc)
      + Real.log (Ideal.absNorm a) + Real.log U := ⟨_, rfl⟩
  rw [← hKq] at hrest
  have hKq' : Kq = 3 * nK * (nK * Real.log Rc) + lNa + Real.log U := by rw [hKq, hnK, hlNa]
  have hKq0 : 0 ≤ Kq := by
    rw [hKq']
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hnK0) (mul_nonneg hnK0 hlogRc0)
    linarith
  have hKqle : Kq ≤ K₁ * ℓ := by
    have a1 : 3 * nK * (nK * Real.log Rc) ≤ 3 * nK * (nK * (κ * ℓ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogRc hnK0)
        (mul_nonneg (by norm_num) hnK0)
    have a2 : lNa ≤ lNa * ℓ := le_mul_of_one_le_right hlNa0 hℓ
    have a3 : K₁ * ℓ = 3 * nK * (nK * (κ * ℓ)) + lNa * ℓ + c * ℓ := by rw [hK₁]; ring
    rw [hKq', a3]; linarith
  -- the Type I parts
  have hP2 : ∑ d ∈ idealsNormLe K U, (2 * T d + 1) * Kq ≤ S2 * Kq := by
    rw [← sum_mul, hS2]
    exact mul_le_mul_of_nonneg_right
      (sum_le_sum_of_subset_of_nonneg hsub fun m hm _ => by have := hTnn m hm; linarith) hKq0
  have hℓz : ℓ * ℓ ^ (-(A + 1)) = z := by
    have h1 : ℓ ^ (1 + (-(A + 1))) = ℓ * ℓ ^ (-(A + 1)) := by
      rw [Real.rpow_add hℓ0, Real.rpow_one]
    rw [hz, ← h1]; congr 1; ring
  have hb : ℓ * ℓ ^ (2 * c) ≤ x * z := by
    have h1 : ℓ * ℓ ^ (2 * c) = ℓ ^ (1 + 2 * c) := by
      rw [Real.rpow_add hℓ0, Real.rpow_one]
    rw [h1, hx, hz]
    exact rpow_bound hℓ hN1' (by rw [hPdef]; linarith) hP hn0
  have hℓS2 : ℓ * S2 ≤ (2 * C1 + C0) * (x * z) := by
    have h1 := mul_le_mul_of_nonneg_left hS2le hℓ0.le
    have e : ℓ * (2 * (C1 * x * ℓ ^ (-(A + 1))) + C0 * ℓ ^ (2 * c)) =
        2 * C1 * x * (ℓ * ℓ ^ (-(A + 1))) + C0 * (ℓ * ℓ ^ (2 * c)) := by ring
    rw [e, hℓz] at h1
    have h2 := mul_le_mul_of_nonneg_left hb hC0.le
    linarith
  have hK2 : 0 ≤ K₁ + 2 * c := by linarith
  have hP23 : ∑ d ∈ idealsNormLe K U, (2 * T d + 1) * Kq + Real.log (U * U) * S2 ≤
      (K₁ + 2 * c) * (2 * C1 + C0) * (x * z) := by
    have h1 : S2 * Kq ≤ S2 * (K₁ * ℓ) := mul_le_mul_of_nonneg_left hKqle hS2nn
    have h2 : Real.log (U * U) * S2 ≤ 2 * c * ℓ * S2 := mul_le_mul_of_nonneg_right hlogUU hS2nn
    have h3 := mul_le_mul_of_nonneg_left hℓS2 hK2
    have e : S2 * (K₁ * ℓ) + 2 * c * ℓ * S2 = (K₁ + 2 * c) * (ℓ * S2) := by ring
    have e' : (K₁ + 2 * c) * ((2 * C1 + C0) * (x * z)) =
        (K₁ + 2 * c) * (2 * C1 + C0) * (x * z) := by ring
    linarith
  -- the `Λ_{≤V}` part
  have hP1 : Real.log U * (((idealsNormLe K U).card : ℝ) * G) ≤
      c * C0 * wt * Kg ^ r * (x * z) := by
    have hbase : 2 * Cg * Real.log Rc + 1 ≤ Kg * ℓ := by
      have h1 : 2 * Cg * Real.log Rc ≤ 2 * Cg * (κ * ℓ) :=
        mul_le_mul_of_nonneg_left hlogRc (mul_nonneg (by norm_num) hCg)
      have e : Kg * ℓ = 2 * Cg * (κ * ℓ) + ℓ := by rw [hKg]; ring
      rw [e]; linarith
    have g1 : G ≤ wt * (Kg * ℓ) ^ r := by
      rw [hG]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbase0 hbase r) hwt0
    have hc3 : ℓ * U * ℓ ^ r ≤ x * z := by
      have h1 : ℓ * U * ℓ ^ r = ℓ ^ (1 + c + (r : ℝ)) := by
        rw [hUdef, ← Real.rpow_natCast ℓ r, Real.rpow_add hℓ0, Real.rpow_add hℓ0,
          Real.rpow_one]
      rw [h1, hx, hz]
      exact rpow_bound hℓ hN1' (by rw [hPdef]; linarith) hP hn0
    have hcℓ : 0 ≤ c * ℓ := mul_nonneg hc.le hℓ0.le
    have hC0U : 0 ≤ C0 * U := mul_nonneg hC0.le hU0.le
    calc Real.log U * (((idealsNormLe K U).card : ℝ) * G)
        ≤ (c * ℓ) * ((C0 * U) * (wt * (Kg * ℓ) ^ r)) :=
          mul_le_mul hlogU (mul_le_mul hcardU g1 hG0 hC0U)
            (mul_nonneg (Nat.cast_nonneg _) hG0) hcℓ
      _ = c * C0 * wt * Kg ^ r * (ℓ * U * ℓ ^ r) := by rw [mul_pow]; ring
      _ ≤ c * C0 * wt * Kg ^ r * (x * z) :=
          mul_le_mul_of_nonneg_left hc3
            (mul_nonneg (mul_nonneg (mul_nonneg hc.le hC0.le) hwt0) (pow_nonneg hKg0 _))
  rw [← hS2] at hrest
  have hfin : C2 * x * z + (c * C0 * wt * Kg ^ r * (x * z)
      + (K₁ + 2 * c) * (2 * C1 + C0) * (x * z)) =
      (C2 + (K₁ + 2 * c) * (2 * C1 + C0) + c * C0 * wt * Kg ^ r) * x * z := by ring
  rw [← hfin, add_comm]
  refine add_le_add hbil (hrest.trans ?_)
  linarith

end ManinKP.Kai
