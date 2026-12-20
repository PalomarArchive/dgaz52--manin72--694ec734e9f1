module

public import Mathproof.Manin72Full.DischargeCasselsLocal
public import Mathproof.Manin72Full.ZywinaIsogenyDescent
public import TauCeti.NumberTheory.LocalField.QuadraticForm.Bimultiplicativity
import all TauCeti.NumberTheory.LocalField.QuadraticForm.Bimultiplicativity
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import all TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.NSmul
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.NSmul
public import TauCeti.NumberTheory.LocalField.SquareClass
import all TauCeti.NumberTheory.LocalField.SquareClass
public import TauCeti.NumberTheory.LocalField.NatCastValuation
import all TauCeti.NumberTheory.LocalField.NatCastValuation
public import TauCeti.RingTheory.DiscreteValuationRing.Basic
import all TauCeti.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.Algebra.Group.PowMonoidHom
import all TauCeti.Algebra.Group.PowMonoidHom
public import TauCeti.Algebra.Module.Torsion.Int
import all TauCeti.Algebra.Module.Torsion.Int

@[expose] public section

section

/-! # Lane P3c: local Kummer duality from orthogonality + a size bound; the real places

`KummerDuality F` (`Im δ̂` is the exact annihilator of `Im δ` under the Hilbert pairing) is
reduced, for any field with `2 ≠ 0`, a nondegenerate Hilbert pairing and finitely many square
classes, to two sharper statements (`kummerDuality_of_orth_size`):

* `KummerPointOrthogonal F`: `(x(P), X(Q)) = 1` for affine points `P ∈ E(F)`, `Q ∈ E'(F)` with
  `x, X ≠ 0` (Cassels 1965, (7.17): `λ_p(ξ_p, η_p) = 1` for `ξ_p ∈ M¹_p`, `η_p ∈ M²_p`, citing
  Tate and Cassels III Lemma 3.1). The three other generator pairs (`[β]` or `[α² − 4β]` against
  anything) are proved here by explicit identities.
* `KummerSizeLower F`: `|F^×/F^×²| ≤ |Im δ̂|·|Im δ|` (Cassels 1965 (3.5)–(3.6) with the exact
  sequence (4.2), as used in (7.28); for finite `v` it is `|E'(K_v)/φE(K_v)|·|E(K_v)/φ̂E'(K_v)|
  = |E(K_v)[φ]|·|E'(K_v)[φ̂]|·|2|_v^{-1} = 4·|2|_v^{-1}`, Schaefer, *Class groups and Selmer
  groups*, J. Number Theory 56 (1996), Lemma 3.8 and p. 92; cf. Schaefer–Stoll, *How to do a
  p-descent on an elliptic curve*, Lemma 4.4 and §5, stated there for odd `p` only).

At the real places both are proved here (`kummerDuality_real`), so the remaining local input is
`KummerOrthogonalFinite ∧ KummerSizeFinite` (finite places only), plus
`DyadicQuadraticNormIndex` for nondegeneracy (proved natively from TauCeti in the v4.36 tree:
`ManinKP.DischargeCasselsTau.dyadicQuadraticNormIndex_proved`).
-/

namespace ManinKP.DischargeCassels

open IsDedekindDomain NumberField ManinKP.ZywinaPhiHat ManinKP.ZywinaSelmer
open ManinKP.ZywinaRegions ManinKP.ZywinaKill

section Abstract

variable {G : Type*} [CommGroup G] [Finite G]

/-- `|L^⊥|·|L| = |G|` for a nondegenerate symmetric `𝔽₂`-pairing on an elementary abelian
2-group. -/
theorem card_perp_mul_card (hG : ∀ g : G, g * g = 1)
    (P : G → G → ZMod 2) (hmul : ∀ a b c, P a (b * c) = P a b + P a c)
    (hsymm : ∀ a b, P a b = P b a) (hnd : ∀ a, (∀ b, P a b = 0) → a = 1)
    (L Lh : Subgroup G) (hLh : ∀ a, a ∈ Lh ↔ ∀ b ∈ L, P a b = 0) :
    Nat.card Lh * Nat.card L = Nat.card G := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  letI : Module (ZMod 2) (Additive G) := AddCommGroup.zmodModule (two_nsmul_additive hG)
  have hP1 : ∀ a, P a 1 = 0 := fun a => by
    have h := hmul a 1 1
    rw [mul_one] at h
    have : P a 1 + P a 1 = 0 := zmod2_add_self _
    rw [← h] at this
    exact this
  let inner : Additive G → (Additive G →ₗ[ZMod 2] ZMod 2) := fun a =>
    AddMonoidHom.toZModLinearMap 2
      { toFun := fun b => P (Additive.toMul a) (Additive.toMul b)
        map_zero' := hP1 _
        map_add' := fun b c => hmul _ _ _ }
  let B : LinearMap.BilinForm (ZMod 2) (Additive G) :=
    AddMonoidHom.toZModLinearMap 2
      { toFun := inner
        map_zero' := by
          ext b
          show P 1 _ = 0
          rw [hsymm]; exact hP1 _
        map_add' := fun a a' => by
          ext b
          show P (Additive.toMul a * Additive.toMul a') (Additive.toMul b) =
            P (Additive.toMul a) (Additive.toMul b) + P (Additive.toMul a') (Additive.toMul b)
          rw [hsymm, hmul, hsymm (Additive.toMul b), hsymm (Additive.toMul b)] }
  have hB : ∀ a b, B a b = P (Additive.toMul a) (Additive.toMul b) := fun _ _ => rfl
  have hBnd : B.Nondegenerate := by
    refine ⟨fun m hm => hnd (Additive.toMul m) fun b => hm (Additive.ofMul b),
      fun m hm => hnd (Additive.toMul m) fun b => by rw [hsymm]; exact hm (Additive.ofMul b)⟩
  let sub : Subgroup G → Submodule (ZMod 2) (Additive G) := fun H =>
    AddSubgroup.toZModSubmodule 2 (Subgroup.toAddSubgroup H)
  have hmem : ∀ (H : Subgroup G) (x : Additive G), x ∈ sub H ↔ Additive.toMul x ∈ H :=
    fun _ _ => Iff.rfl
  have hcard : ∀ H : Subgroup G, Nat.card H = Nat.card (sub H) := fun H =>
    Nat.card_congr (Equiv.subtypeEquiv Additive.ofMul fun _ => Iff.rfl)
  have : Finite (Additive G) := inferInstanceAs (Finite G)
  have : Module.Finite (ZMod 2) (Additive G) := Module.Finite.of_finite
  have hpow : ∀ N : Submodule (ZMod 2) (Additive G),
      Nat.card N = 2 ^ Module.finrank (ZMod 2) N := by
    intro N
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  have hpowV : Nat.card G = 2 ^ Module.finrank (ZMod 2) (Additive G) := by
    rw [show Nat.card G = Nat.card (Additive G) from rfl,
      Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  have hLh' : sub Lh = B.orthogonal (sub L) := by
    ext x
    rw [hmem, hLh, LinearMap.BilinForm.mem_orthogonal_iff]
    constructor
    · intro h y hy; show B y x = 0; rw [hB, hsymm]; exact h _ hy
    · intro h b hb
      have := h (Additive.ofMul b) hb
      rw [hsymm]; exact this
  rw [hcard, hcard L, hLh', hpow, hpow, hpowV, ← pow_add,
    LinearMap.BilinForm.finrank_orthogonal hBnd]
  have := Submodule.finrank_le (R := ZMod 2) (sub L)
  congr 1
  omega

end Abstract

section Reduction

variable {F : Type*} [Field F]

/-- **Orthogonality of the Kummer images on affine points** (Cassels 1965, J. reine angew.
Math. 217, (7.17): the local cup product of the images `M¹_p`, `M²_p` of `𝔊₂ₚ/ν₁𝔊₁ₚ` and
`𝔊₁ₚ/ν₂𝔊₂ₚ` vanishes; Tate, Séminaire Bourbaki 156, and Cassels, *Arithmetic on curves of
genus 1. III*, Lemma 3.1). For the 2-isogeny `E : y² = x³ + αx² + βx → E' : Y² = X³ − 2αX² +
(α² − 4β)X` it says `(x, X) = 1` for affine points with `x, X ≠ 0`. -/
def KummerPointOrthogonal (F : Type*) [Field F] : Prop :=
  ∀ α β : F, β * (α ^ 2 - 4 * β) ≠ 0 → ∀ x y X Y : F, x ≠ 0 → X ≠ 0 →
    y ^ 2 = x ^ 3 + α * x ^ 2 + β * x →
    Y ^ 2 = X ^ 3 + (-2 * α) * X ^ 2 + (α ^ 2 - 4 * β) * X → HilbertSolvable F x X

/-- **Lower bound for the product of the local Kummer images**:
`|F^×/F^×²| ≤ |Im δ̂|·|Im δ|`. (Equality holds; the upper bound follows from orthogonality and
nondegeneracy.) Cassels 1965 (3.5)–(3.6) (Tate local duality `WC_p ≅ (𝔊_p/𝔘_p)^∨`) with the
exact sequence (4.2), as combined in (7.28); for finite `v`, Schaefer 1996 Lemma 3.8 gives
`|E'(K_v)/φE(K_v)| = |E(K_v)[φ]|·|φ'(0)|_v^{-1}·c(E')/c(E)`, and the product over `φ`, `φ̂`
is `4·|2|_v^{-1} = |K_v^×/K_v^×²|`. -/
def KummerSizeLower (F : Type*) [Field F] : Prop :=
  ∀ α β : F, β * (α ^ 2 - 4 * β) ≠ 0 →
    Nat.card (SqCl F) ≤
      Nat.card (kummerImage α β) * Nat.card (kummerImage (-2 * α) (α ^ 2 - 4 * β))

theorem hs_beta_delta {α β : F} : HilbertSolvable F β (α ^ 2 - 4 * β) :=
  ⟨2, 1, α, Or.inr (Or.inl one_ne_zero), by ring⟩

theorem hs_beta_X (h2 : (2 : F) ≠ 0) {α β X Y : F} (hX : X ≠ 0)
    (hXY : Y ^ 2 = X ^ 3 + (-2 * α) * X ^ 2 + (α ^ 2 - 4 * β) * X) :
    HilbertSolvable F β X :=
  ⟨2 * X, Y, X * (X - α), Or.inl (mul_ne_zero h2 hX), by linear_combination X * hXY⟩

theorem hs_x_delta {α β x y : F} (hx : x ≠ 0) (hxy : y ^ 2 = x ^ 3 + α * x ^ 2 + β * x) :
    HilbertSolvable F x (α ^ 2 - 4 * β) :=
  ⟨2 * y, x, x * (2 * x + α), Or.inr (Or.inl hx), by linear_combination (4 * x) * hxy⟩

/-- Orthogonality of all generator pairs, from `KummerPointOrthogonal`. -/
theorem hpair_kummerSet (h2 : (2 : F) ≠ 0) (hO : KummerPointOrthogonal F) {α β : F}
    (hne : β * (α ^ 2 - 4 * β) ≠ 0) :
    ∀ g ∈ kummerSet α β, ∀ g' ∈ kummerSet (-2 * α) (α ^ 2 - 4 * β), hpair g g' = 0 := by
  have hβ : β ≠ 0 := left_ne_zero_of_mul hne
  have hΔ : α ^ 2 - 4 * β ≠ 0 := right_ne_zero_of_mul hne
  rintro g (rfl | ⟨x, y, hx, hxy, rfl⟩) g' (rfl | ⟨X, Y, hX, hXY, rfl⟩)
  · exact (hpair_eq_zero_iff hβ hΔ).2 hs_beta_delta
  · exact (hpair_eq_zero_iff hβ hX).2 (hs_beta_X h2 hX hXY)
  · exact (hpair_eq_zero_iff hx hΔ).2 (hs_x_delta hx hxy)
  · exact (hpair_eq_zero_iff hx hX).2 (hO α β hne x y X Y hx hX hxy hXY)

/-- The annihilator of a subgroup under the Hilbert pairing. -/
noncomputable def perpSub (hF : HilbertPairingNondeg F) (B : Subgroup (SqCl F)) :
    Subgroup (SqCl F) where
  carrier := {x | ∀ y ∈ B, hpair x y = 0}
  one_mem' := fun y _ => by rw [hpair_symm, hpair_one]
  mul_mem' := fun {x z} hx hz y hy => by
    rw [hpair_symm, hpair_mul hF, hpair_symm, hpair_symm y, hx y hy, hz y hy, add_zero]
  inv_mem' := fun {x} hx => by
    rw [inv_eq_of_mul_eq_one_right (sqClass_mul_self x)]
    exact hx

-- v4.36 port: elaboration is slower than on v4.33
set_option maxHeartbeats 1600000 in
/-- **Local Kummer duality from orthogonality and the size bound.** -/
theorem kummerDuality_of_orth_size (h2 : (2 : F) ≠ 0) (hF : HilbertPairingNondeg F)
    [Finite (SqCl F)] (hO : KummerPointOrthogonal F) (hS : KummerSizeLower F) :
    KummerDuality F := by
  intro α β hne a ha
  set A := kummerImage α β with hA_def
  set B := kummerImage (-2 * α) (α ^ 2 - 4 * β) with hB_def
  set Bp := perpSub hF B
  have hAB : A ≤ Bp := by
    rw [hA_def, kummerImage, Subgroup.closure_le]
    intro g hg y hy
    have hy' : y ∈ Subgroup.closure (kummerSet (-2 * α) (α ^ 2 - 4 * β)) := hy
    clear hy
    induction hy' using Subgroup.closure_induction with
    | mem y hy'' => exact hpair_kummerSet h2 hO hne g hg y hy''
    | one => exact hpair_one g
    | mul y z _ _ h1 h2 => rw [hpair_mul hF, h1, h2, add_zero]
    | inv y _ h => rw [inv_eq_of_mul_eq_one_right (sqClass_mul_self y)]; exact h
  have hcard : Nat.card Bp * Nat.card B = Nat.card (SqCl F) :=
    card_perp_mul_card sqClass_mul_self hpair (hpair_mul hF) hpair_symm (hpair_nondeg hF)
      B Bp (fun _ => Iff.rfl)
  have hBpos : 0 < Nat.card B := Nat.card_pos
  have hle : Nat.card Bp ≤ Nat.card A := by
    have := hS α β hne
    rw [← hcard] at this
    exact Nat.le_of_mul_le_mul_right this hBpos
  have hEq : A = Bp := Subgroup.eq_of_le_of_card_ge hAB hle
  rw [hEq]
  constructor
  · intro h b hb hbB
    exact (hpair_eq_zero_iff ha hb).1 (h _ hbB)
  · intro h y hy
    rw [← sqClass_hrep y] at hy ⊢
    exact (hpair_eq_zero_iff ha (hrep_ne y)).2 (h _ (hrep_ne y) hy)

end Reduction

section Real

theorem real_point_sign {α β x y X Y : ℝ} (hx : x < 0) (hX : X < 0)
    (hxy : y ^ 2 = x ^ 3 + α * x ^ 2 + β * x)
    (hXY : Y ^ 2 = X ^ 3 + (-2 * α) * X ^ 2 + (α ^ 2 - 4 * β) * X) : False := by
  have h1 : x ^ 2 + α * x + β ≤ 0 := by
    by_contra h
    push_neg at h
    have : x * (x ^ 2 + α * x + β) < 0 := mul_neg_of_neg_of_pos hx h
    nlinarith [sq_nonneg y]
  have h2 : X ^ 2 - 2 * α * X + (α ^ 2 - 4 * β) ≤ 0 := by
    by_contra h
    push_neg at h
    have : X * (X ^ 2 - 2 * α * X + (α ^ 2 - 4 * β)) < 0 := mul_neg_of_neg_of_pos hX h
    nlinarith [sq_nonneg Y]
  rcases le_or_gt 0 α with hα | hα
  · -- `(X − α)² > α² ≥ 4β ≥ (X − α)²`
    have hd : 4 * β ≤ α ^ 2 := by nlinarith [sq_nonneg (2 * x + α)]
    nlinarith
  · -- `x² + αx + β ≤ 0` with `x, α < 0` forces `β < 0`, but `(X − α)² ≤ 4β`
    have hb : β < 0 := by nlinarith [mul_pos_of_neg_of_neg hx hα]
    nlinarith [sq_nonneg (X - α)]

theorem real_hs_of_pos {a : ℝ} (ha : 0 < a) (b : ℝ) : HilbertSolvable ℝ a b :=
  ⟨1, 0, Real.sqrt a, Or.inl one_ne_zero, by rw [Real.sq_sqrt ha.le]; ring⟩

variable {K : Type} [Field K] [NumberField K] (w : InfinitePlace K) (hw : w.IsReal)
include hw

theorem real_nonneg_of_isSquare {z : w.Completion} (h : IsSquare z) :
    0 ≤ InfinitePlace.Completion.ringEquivRealOfIsReal hw z := by
  obtain ⟨r, rfl⟩ := h
  rw [map_mul]
  exact mul_self_nonneg _

theorem kummerPointOrthogonal_real : KummerPointOrthogonal w.Completion := by
  intro α β _ x y X Y hx hX hxy hXY
  set e := InfinitePlace.Completion.ringEquivRealOfIsReal hw
  rw [DischargeReciprocity.hilbertSolvable_ringEquiv e]
  have hex : e x ≠ 0 := (map_ne_zero e).2 hx
  have heX : e X ≠ 0 := (map_ne_zero e).2 hX
  have h1 := congrArg e hxy
  have h2 := congrArg e hXY
  simp only [map_add, map_mul, map_pow, map_neg, map_sub, map_ofNat] at h1 h2
  rcases hex.lt_or_gt with hxn | hxp
  · rcases heX.lt_or_gt with hXn | hXp
    · exact (real_point_sign hxn hXn h1 h2).elim
    · exact hilbertSolvable_comm.1 (real_hs_of_pos hXp _)
  · exact real_hs_of_pos hxp _

theorem one_lt_card_of_neg {H : Subgroup (SqCl w.Completion)} [Finite (SqCl w.Completion)]
    {z : w.Completion} (hz : z ≠ 0)
    (hneg : InfinitePlace.Completion.ringEquivRealOfIsReal hw z < 0) (hmem : sqClass z ∈ H) :
    2 ≤ Nat.card H := by
  have hne : H ≠ ⊥ := by
    intro hb
    rw [hb, Subgroup.mem_bot, sqClass_eq_one_iff hz] at hmem
    exact absurd (real_nonneg_of_isSquare w hw hmem) (not_le.2 hneg)
  exact (Subgroup.one_lt_card_iff_ne_bot H).2 hne

theorem kummerSizeLower_real : KummerSizeLower w.Completion := by
  intro α β hne
  set e := InfinitePlace.Completion.ringEquivRealOfIsReal hw
  have hc := ZywinaCount.card_sqCl_infinitePlace w
  rw [if_pos hw] at hc
  have : Finite (SqCl w.Completion) := Nat.finite_of_card_ne_zero (by rw [hc]; norm_num)
  have h2 := DischargeReciprocity.two_ne_zero_of_algebra (K := K) (L := w.Completion)
  have hβ : β ≠ 0 := left_ne_zero_of_mul hne
  have hΔ : α ^ 2 - 4 * β ≠ 0 := right_ne_zero_of_mul hne
  have hA1 : 1 ≤ Nat.card (kummerImage α β) := Nat.card_pos
  have hB1 : 1 ≤ Nat.card (kummerImage (-2 * α) (α ^ 2 - 4 * β)) := Nat.card_pos
  rw [hc]
  -- one of the two images is nontrivial
  suffices h : 2 ≤ Nat.card (kummerImage α β) ∨
      2 ≤ Nat.card (kummerImage (-2 * α) (α ^ 2 - 4 * β)) by
    rcases h with h | h <;> nlinarith
  have heβ : e β ≠ 0 := (map_ne_zero e).2 hβ
  have heΔ : e (α ^ 2 - 4 * β) = e α ^ 2 - 4 * e β := by
    simp only [map_sub, map_mul, map_pow, map_ofNat]
  rcases heβ.lt_or_gt with hbn | hbp
  · exact Or.inl (one_lt_card_of_neg w hw hβ hbn (Subgroup.subset_closure (Or.inl rfl)))
  have heΔ0 : e (α ^ 2 - 4 * β) ≠ 0 := (map_ne_zero e).2 hΔ
  rcases heΔ0.lt_or_gt with hdn | hdp
  · exact Or.inr (one_lt_card_of_neg w hw hΔ hdn (Subgroup.subset_closure (Or.inl rfl)))
  rw [heΔ] at hdp
  have hα0 : e α ≠ 0 := by
    intro h0
    rw [h0] at hdp
    nlinarith
  rcases hα0.lt_or_gt with han | hap
  · -- the point `X = α` of `E'`, with `X(X² − 2αX + α² − 4β) = −4αβ > 0`
    have hval : 0 ≤ e (α ^ 3 + (-2 * α) * α ^ 2 + (α ^ 2 - 4 * β) * α) := by
      simp only [map_add, map_mul, map_pow, map_neg, map_sub, map_ofNat]
      nlinarith
    have hα : α ≠ 0 := fun h => hα0 (by rw [h, map_zero])
    refine Or.inr (one_lt_card_of_neg w hw hα han (Subgroup.subset_closure (Or.inr
      ⟨α, e.symm (Real.sqrt (e (α ^ 3 + (-2 * α) * α ^ 2 + (α ^ 2 - 4 * β) * α))), hα, ?_, rfl⟩)))
    apply e.injective
    rw [map_pow, e.apply_symm_apply, Real.sq_sqrt hval]
  · -- the point `x = −α/2` of `E`, with `x(x² + αx + β) = α(α² − 4β)/8 > 0`
    set x : w.Completion := -α / 2 with hx_def
    have hex : e x = -(e α) / 2 := by
      rw [hx_def, map_div₀, map_neg, map_ofNat]
    have hx : x ≠ 0 := fun h => by
      have := hex; rw [h, map_zero] at this; linarith
    have hxn : e x < 0 := by rw [hex]; linarith
    have hval : 0 ≤ e (x ^ 3 + α * x ^ 2 + β * x) := by
      simp only [map_add, map_mul, map_pow]
      rw [hex]
      nlinarith [mul_pos hap hdp]
    refine Or.inl (one_lt_card_of_neg w hw hx hxn (Subgroup.subset_closure (Or.inr
      ⟨x, e.symm (Real.sqrt (e (x ^ 3 + α * x ^ 2 + β * x))), hx, ?_, rfl⟩)))
    apply e.injective
    rw [map_pow, e.apply_symm_apply, Real.sq_sqrt hval]

/-- **Local Kummer duality at the real places: PROVED.** -/
theorem kummerDuality_real : KummerDuality w.Completion := by
  have hc := ZywinaCount.card_sqCl_infinitePlace w
  rw [if_pos hw] at hc
  have : Finite (SqCl w.Completion) := Nat.finite_of_card_ne_zero (by rw [hc]; norm_num)
  exact kummerDuality_of_orth_size (DischargeReciprocity.two_ne_zero_of_algebra (K := K))
    (hilbertPairingNondeg_of_normIndex (quadraticNormIndex_real w hw))
    (kummerPointOrthogonal_real w hw) (kummerSizeLower_real w hw)

end Real

section Finite

/-- **Remaining (ii)**: orthogonality of the Kummer images at every finite place
(Cassels 1965 (7.17)). -/
def KummerOrthogonalFinite : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)),
    KummerPointOrthogonal (v.adicCompletion K)

/-- **Remaining (iii)**: `|K_v^×/K_v^×²| ≤ |Im δ̂_v|·|Im δ_v|` at every finite place
(Cassels 1965 (3.5)–(3.6), (4.2), (7.28); Schaefer 1996 Lemma 3.8). -/
def KummerSizeFinite : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)),
    KummerSizeLower (v.adicCompletion K)

theorem finite_sqCl_adic {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) :
    Finite (SqCl (v.adicCompletion K)) := by
  apply Nat.finite_of_card_ne_zero
  rw [DischargeDyadic.card_sqCl_local]
  refine mul_ne_zero (by norm_num) ?_
  rw [Ne, Ideal.absNorm_eq_zero_iff]
  rw [HeightOneSpectrum.maxPowDividing]
  exact pow_ne_zero _ v.ne_bot

theorem kummerDualityFiniteReal_of (hDy : DyadicQuadraticNormIndex) (hO : KummerOrthogonalFinite)
    (hS : KummerSizeFinite) : KummerDualityFiniteReal := by
  intro K _ _
  refine ⟨fun v => ?_, fun w hw => kummerDuality_real w hw⟩
  have := finite_sqCl_adic v
  have hN : QuadraticNormIndex (v.adicCompletion K) := by
    by_cases h2 : (2 : 𝓞 K) ∈ v.asIdeal
    · exact hDy K v h2
    · exact quadraticNormIndex_odd v h2
  exact kummerDuality_of_orth_size (DischargeReciprocity.two_ne_zero_of_algebra (K := K))
    (hilbertPairingNondeg_of_normIndex hN) (hO K v) (hS K v)

/-- **Cassels' Selmer-ratio formula**, reduced to QR, MF, the dyadic norm index, and the two
finite-place statements (orthogonality, size). -/
theorem casselsSelmerRatio_of_local (hQR : QuadraticReciprocityK)
    (hMF : MultiquadraticFrobenius) (hDy : DyadicQuadraticNormIndex)
    (hO : KummerOrthogonalFinite) (hS : KummerSizeFinite) : CasselsSelmerRatio :=
  casselsSelmerRatio_of_reduced hQR hMF hDy (kummerDualityFiniteReal_of hDy hO hS)

end Finite

end ManinKP.DischargeCassels

end

section

/-! # Lane P3c: orthogonality of the 2-isogeny Kummer images, over every field with `2 ≠ 0`

For `E : y² = x³ + αx² + βx`, `E' : Y² = X³ − 2αX² + (α² − 4β)X`, affine points `(x, y) ∈ E(F)`,
`(X, Y) ∈ E'(F)` with `x, X ≠ 0`, the Hilbert symbol `(x, X)` is trivial (Cassels 1965 (7.17) in
the local case). Elementary proof, found by computing a function `h` on `E'` over `L = F(√x)`
with `div h = (T') − (O) + (R) − (R + T')`, where `φ̂(R) = (x, y)` and `σR = R + T'`, so that
`h · h^σ = X`: with `t = √x`, `R = (r, 2rt)`, `r = α + 2x + 2yt/x`,
`h = (Y − 2tX) / (X − α − 2x + 2yt/x)`. Clearing denominators gives the polynomial identity

  `x (Y² − 4xX²) = X (x (X − α − 2x)² − 4y²)`                        (`key_identity`)

and hence, when `D := x (X − α − 2x)² − 4y² ≠ 0`, `X = u² − x w²` with
`u = (x A Y + 4xXy)/D`, `w = (2yY + 2xXA)/D`, `A = X − α − 2x`; when `D = 0`, `x = (Y/2X)²`.

Consequence: `KummerOrthogonalFinite` is PROVED, and Cassels' Selmer ratio needs only
`KummerSizeFinite` beyond QR, MF and the dyadic norm index.
-/

namespace ManinKP.DischargeCassels

open IsDedekindDomain NumberField ManinKP.ZywinaPhiHat ManinKP.ZywinaSelmer

section Orth

variable {F : Type*} [Field F]

theorem key_identity {α β x y X Y : F} (hxy : y ^ 2 = x ^ 3 + α * x ^ 2 + β * x)
    (hXY : Y ^ 2 = X ^ 3 + (-2 * α) * X ^ 2 + (α ^ 2 - 4 * β) * X) :
    x * (Y ^ 2 - 4 * x * X ^ 2) = X * (x * (X - α - 2 * x) ^ 2 - 4 * y ^ 2) := by
  linear_combination x * hXY + 4 * X * hxy

/-- `X = (U/D)² − x (W/D)²` from `U² − x W² = X D²`. -/
theorem norm_witness {x X D U W : F} (hD : D ≠ 0) (h : U ^ 2 - x * W ^ 2 = X * D ^ 2) :
    HilbertSolvable F x X := by
  refine ⟨W / D, 1, U / D, Or.inr (Or.inl one_ne_zero), ?_⟩
  have hD2 : D ^ 2 ≠ 0 := pow_ne_zero 2 hD
  have : (U / D) ^ 2 - x * (W / D) ^ 2 = X := by
    rw [div_pow, div_pow, ← mul_div_assoc, div_sub_div_same, div_eq_iff hD2]
    exact h
  linear_combination (-1 : F) * this

/-- **Orthogonality of the Kummer images on affine points, over any field with `2 ≠ 0`.** -/
theorem kummerPointOrthogonal_of_two_ne_zero (h2 : (2 : F) ≠ 0) : KummerPointOrthogonal F := by
  intro α β _ x y X Y hx hX hxy hXY
  have key := key_identity hxy hXY
  by_cases hD : x * (X - α - 2 * x) ^ 2 - 4 * y ^ 2 = 0
  · -- `x = (Y / 2X)²` is a square
    have hY : Y ^ 2 = 4 * x * X ^ 2 := by
      rw [hD, mul_zero] at key
      have := (mul_eq_zero.1 key).resolve_left hx
      linear_combination this
    have h2X : 2 * X ≠ 0 := mul_ne_zero h2 hX
    refine ⟨1, 0, Y / (2 * X), Or.inl one_ne_zero, ?_⟩
    rw [div_pow, eq_div_iff (pow_ne_zero 2 h2X), hY]
    ring
  · exact norm_witness (U := x * (X - α - 2 * x) * Y + 4 * x * X * y)
      (W := 2 * y * Y + 2 * x * X * (X - α - 2 * x)) hD
      (by linear_combination (x * (X - α - 2 * x) ^ 2 - 4 * y ^ 2) * key)

/-- **`KummerOrthogonalFinite` PROVED** (elementary, every finite place). -/
theorem kummerOrthogonalFinite_proved : KummerOrthogonalFinite := fun K _ _ v =>
  kummerPointOrthogonal_of_two_ne_zero (DischargeReciprocity.two_ne_zero_of_algebra (K := K))

/-- **Cassels' Selmer-ratio formula** from QR, MF, the dyadic norm index and the local size
bound `KummerSizeFinite` alone. -/
theorem casselsSelmerRatio_of_size (hQR : QuadraticReciprocityK)
    (hMF : MultiquadraticFrobenius) (hDy : DyadicQuadraticNormIndex)
    (hS : KummerSizeFinite) : CasselsSelmerRatio :=
  casselsSelmerRatio_of_local hQR hMF hDy kummerOrthogonalFinite_proved hS

end Orth

end ManinKP.DischargeCassels

end

section

/-! # Lane P3c: the local size bound `|K_v^×/□| ≤ |Im δ̂|·|Im δ|` from `|E/2E| = |E[2]|·|O/2O|`

With lane 7's explicit 2-isogeny `φ : E → E'`, its dual `φ̂` (`φ̂ ∘ φ = 2`) and the descent
`ker δ = φ(E(F))` (`ker_isoKummer`, Silverman X.4.9):

* `|Im δ| = [E'(F) : φE(F)]` (`index_range_phi`) and `|Im δ̂| = [E(F) : φ̂E'(F)]`
  (`index_range_phiHat`, via the twist invariance `kummerImage (4α) (16β) = kummerImage α β`);
* `[E' : φE]·[E : φ̂E'] = r·[E : 2E]` with `r = [φE + ker φ̂ : φE] ∈ {1, 2}`, and `r·|E[2]| ≥ 4`
  (if `T' ∉ φE` then `r = 2`; if `T' = φP` then `0, T, P, P + T` are four points of `E[2]`).

So `KummerSizeLower F` follows from `TwoDivisionCount F W`:
`4·[W(F) : 2W(F)] = |W(F)[2]|·|F^×/F^×²|` (with `W(F)[2]` finite). At a finite place, where
`|K_v^×/K_v^×²| = 4·|O_v/2O_v|` (P3 `card_sqCl_local`), that is
`[E(K_v) : 2E(K_v)] = |E(K_v)[2]|·|O_v/2O_v|`, i.e. TauCeti's
`WeierstrassCurve.index_range_nsmul_eq_natCard_torsionBy_mul` (Silverman VII.6.3; Schaefer–Stoll
§5, `#E(K_v)/pE(K_v) = p^{[K_v:ℚ_p]}·#E(K_v)[p]`, citing Schaefer 2001 Prop. 2.4).
-/

namespace ManinKP.DischargeCassels

open IsDedekindDomain NumberField ManinKP.ZywinaPhiHat ManinKP.ZywinaSelmer
open ManinKP.ZywinaRegions ManinKP.ZywinaKill
open WeierstrassCurve WeierstrassCurve.Affine

section KummerRange

variable {F : Type*} [Field F] [CharZero F] [DecidableEq F] {A B : F} [(isoCurve A B).IsElliptic]

theorem mem_range_kummer_iff (hB : B ≠ 0) (z : Additive (SqCl F)) :
    z ∈ Set.range (kummer A B) ↔ Additive.toMul z ∈ kummerImage A B := by
  constructor
  · rintro ⟨P, rfl⟩
    show Additive.toMul (kummer A B P) ∈ Subgroup.closure (kummerSet A B)
    rcases P with _ | ⟨x, y, hxy⟩
    · have h0 : kummer A B Point.zero = 0 := map_zero (kummer A B)
      rw [h0]
      exact Subgroup.one_mem _
    · by_cases hx : x = 0
      · subst hx
        rw [kummer_some_zero hxy hB]
        exact Subgroup.subset_closure (Or.inl (sqClass_of_ne hB).symm)
      · rw [kummer_some hxy hx]
        exact Subgroup.subset_closure
          (Or.inr ⟨x, y, hx, iso_equation_iff.mp hxy.1, (sqClass_of_ne hx).symm⟩)
  · intro hz
    suffices H : ∀ c ∈ Subgroup.closure (kummerSet A B),
        Additive.ofMul c ∈ Set.range (kummer A B) from H (Additive.toMul z) hz
    intro c hc
    induction hc using Subgroup.closure_induction with
    | mem c hc =>
      rcases hc with rfl | ⟨x, y, hx, hxy, rfl⟩
      · refine ⟨isoT A B, ?_⟩
        rw [isoT, kummer_some_zero _ hB, sqClass_of_ne hB]
      · refine ⟨.some x y (equation_iff_nonsingular.mp (iso_equation_iff.mpr hxy)), ?_⟩
        rw [kummer_some _ hx, sqClass_of_ne hx]
    | one => exact ⟨0, by rw [map_zero]; rfl⟩
    | mul a b _ _ ha hb =>
      obtain ⟨P, hP⟩ := ha
      obtain ⟨Q, hQ⟩ := hb
      exact ⟨P + Q, by rw [map_add, hP, hQ]; rfl⟩
    | inv a _ ha =>
      obtain ⟨P, hP⟩ := ha
      exact ⟨-P, by rw [map_neg, hP]; rfl⟩

theorem card_range_kummer (hB : B ≠ 0) :
    Nat.card (Set.range (kummer A B)) = Nat.card (kummerImage A B) :=
  Nat.card_congr (Equiv.subtypeEquiv Additive.toMul (fun z => mem_range_kummer_iff hB z))

set_option maxHeartbeats 4000000 in
theorem index_ker_kummer (hB : B ≠ 0) :
    (kummer A B).ker.index = Nat.card (kummerImage A B) := by
  -- re-bundle `kummer` with the `AddGroup`-derived codomain structure that `index_ker` expects
  let f := AddMonoidHom.mk' (fun P : (isoCurve A B).toAffine.Point =>
    (kummer A B P : Additive (SqCl F))) (fun P Q => map_add (kummer A B) P Q)
  have hker : (kummer A B).ker = f.ker := by
    ext P
    exact Iff.rfl
  have hrange : (f.range : Set (Additive (SqCl F))) = Set.range (kummer A B) := by
    rw [AddMonoidHom.coe_range]
    rfl
  rw [hker, AddSubgroup.index_ker f]
  -- v4.36 port: `Equiv.setCongr` changed signature; transport the cardinality along `hrange` directly
  exact (congrArg (fun s : Set (Additive (SqCl F)) => Nat.card s) hrange).trans (card_range_kummer hB)

end KummerRange

section Index

theorem index_map_of_bijective {G G' : Type*} [AddGroup G] [AddGroup G'] (f : G →+ G')
    (hf : Function.Bijective f) (H : AddSubgroup G) : (H.map f).index = H.index := by
  rw [AddSubgroup.index_map, (AddMonoidHom.ker_eq_bot_iff f).2 hf.1, sup_bot_eq,
    AddMonoidHom.range_eq_top.2 hf.2, AddSubgroup.index_top, mul_one]

variable {F : Type*} [Field F] [CharZero F] [DecidableEq F] {α β : F}

/-- `|Im δ| = [E'(F) : φE(F)]`. -/
theorem index_range_phi (h : β * (α ^ 2 - 4 * β) ≠ 0) :
    (phi α β h).range.index = Nat.card (kummerImage (-2 * α) (α ^ 2 - 4 * β)) := by
  haveI : (isoCurve (-2 * α) (α ^ 2 - 4 * β)).IsElliptic := isoCurve_isElliptic (iso_disc' h)
  rw [← ker_isoKummer h]
  exact index_ker_kummer (A := -2 * α) (B := α ^ 2 - 4 * β) (right_ne_zero_of_mul h)

/-- `|Im δ̂| = [E(F) : φ̂E'(F)]`. -/
theorem index_range_phiHat (h : β * (α ^ 2 - 4 * β) ≠ 0) :
    (phiHat α β h).range.index = Nat.card (kummerImage α β) := by
  haveI := isoCurve_isElliptic h
  have h1 := iso_disc' h
  haveI : (isoCurve (-2 * α) (α ^ 2 - 4 * β)).IsElliptic := isoCurve_isElliptic h1
  have hr : (phiHat α β h).range = ((phi (-2 * α) (α ^ 2 - 4 * β) h1).range.map
      (Point.equivOfEq (isoScale_smul α β).symm).toAddMonoidHom).map
        (Point.mapVariableChange (isoCurve α β) isoScale) := by
    change ((Point.mapVariableChange (isoCurve α β) isoScale).comp
      ((Point.equivOfEq (isoScale_smul α β).symm).toAddMonoidHom.comp
        (phi (-2 * α) (α ^ 2 - 4 * β) h1))).range = _
    rw [AddMonoidHom.range_comp, AddMonoidHom.range_comp]
  rw [hr, index_map_of_bijective (Point.mapVariableChange (isoCurve α β) isoScale)
      ⟨Point.mapVariableChangeFun_injective _ _,
        (Point.equivVariableChange_stoll (isoCurve α β) isoScale).surjective⟩,
    index_map_of_bijective (Point.equivOfEq (isoScale_smul α β).symm).toAddMonoidHom
      (Point.equivOfEq (isoScale_smul α β).symm).bijective,
    index_range_phi h1]
  have e1 : -2 * (-2 * α) = (2 : F) ^ 2 * α := by ring
  have e2 : (-2 * α) ^ 2 - 4 * (α ^ 2 - 4 * β) = (2 : F) ^ 4 * β := by ring
  rw [e1, e2, ZywinaDyadic.kummerImage_twist_sq two_ne_zero]

end Index

section Size

variable {F : Type*} [Field F] [CharZero F] [DecidableEq F]

/-- `4·[W(F) : 2W(F)] = |W(F)[2]|·|F^×/F^×²|`, with `W(F)[2]` finite. At a finite place `v` this
is `[E(K_v) : 2E(K_v)] = |E(K_v)[2]|·|O_v/2O_v|` (Silverman VII.6.3; TauCeti
`WeierstrassCurve.index_range_nsmul_eq_natCard_torsionBy_mul`). -/
def TwoDivisionCount (F : Type*) [Field F] [DecidableEq F] (W : WeierstrassCurve F)
    [W.IsElliptic] : Prop :=
  Finite (nsmulAddMonoidHom (α := W.toAffine.Point) 2).ker ∧
    4 * (nsmulAddMonoidHom (α := W.toAffine.Point) 2).range.index =
      Nat.card (nsmulAddMonoidHom (α := W.toAffine.Point) 2).ker * Nat.card (SqCl F)

theorem sizeLower_of_twoDivision {α β : F} (h : β * (α ^ 2 - 4 * β) ≠ 0)
    (hT : haveI := isoCurve_isElliptic h; TwoDivisionCount F (isoCurve α β)) :
    Nat.card (SqCl F) ≤
      Nat.card (kummerImage α β) * Nat.card (kummerImage (-2 * α) (α ^ 2 - 4 * β)) := by
  haveI := isoCurve_isElliptic h
  haveI : (isoCurve (-2 * α) (α ^ 2 - 4 * β)).IsElliptic := isoCurve_isElliptic (iso_disc' h)
  obtain ⟨hfin, hcount⟩ := hT
  rw [← index_range_phiHat h, ← index_range_phi h]
  set H := (phi α β h).range with hH_def
  set Kψ := (phiHat α β h).ker with hK_def
  set two := nsmulAddMonoidHom (α := (isoCurve α β).toAffine.Point) 2 with htwo
  have hmap : two.range = H.map (phiHat α β h) := by
    rw [AddMonoidHom.map_range, phiHat_comp_phi]
    congr 1
  have hidx : (H.map (phiHat α β h)).index = (H ⊔ Kψ).index * (phiHat α β h).range.index :=
    AddSubgroup.index_map _ _
  have hHi : H.index = H.relIndex (Kψ ⊔ H) * (H ⊔ Kψ).index := by
    rw [← AddSubgroup.relIndex_mul_index (le_sup_right : H ≤ Kψ ⊔ H), sup_comm]
  have hprod : H.index * (phiHat α β h).range.index = H.relIndex (Kψ ⊔ H) * two.range.index := by
    rw [hHi, hmap, hidx]; ring
  have e1 : Nat.card (Kψ ⧸ H.addSubgroupOf Kψ) = H.relIndex (Kψ ⊔ H) :=
    Nat.card_congr (QuotientAddGroup.quotientInfEquivSumNormalQuotient Kψ H).toEquiv
  haveI : Finite Kψ := Nat.finite_of_card_ne_zero (by rw [card_ker_phiHat h]; norm_num)
  -- the 2-torsion point `T = (0,0)` of `E`
  have hT0 : isoT α β ≠ 0 := Point.some_ne_zero _
  have hTk : isoT α β ∈ two.ker := by
    rw [AddMonoidHom.mem_ker, htwo, nsmulAddMonoidHom_apply, two_nsmul, isoT_add_isoT]
  have key : 4 ≤ H.relIndex (Kψ ⊔ H) * Nat.card two.ker := by
    by_cases hT' : (isoT (-2 * α) (α ^ 2 - 4 * β) : (isoCurve' α β).toAffine.Point) ∈ H
    · obtain ⟨P, hP⟩ := hT'
      have hrel : 1 ≤ H.relIndex (Kψ ⊔ H) := by rw [← e1]; exact Nat.card_pos
      have hT'0 : (isoT (-2 * α) (α ^ 2 - 4 * β) : (isoCurve' α β).toAffine.Point) ≠ 0 :=
        Point.some_ne_zero _
      have hPk : P ∈ two.ker := by
        rw [AddMonoidHom.mem_ker, htwo, nsmulAddMonoidHom_apply]
        have := congrArg (fun f => f P) (phiHat_comp_phi h)
        simp only [AddMonoidHom.comp_apply, AddMonoidHom.smul_apply, AddMonoidHom.id_apply]
          at this
        rw [← this, hP]
        exact (phiHat_eq_zero_iff h _).2 (Or.inr rfl)
      have hP0 : P ≠ 0 := by
        rintro rfl
        rw [map_zero] at hP
        exact hT'0 hP.symm
      have hPT : P ≠ isoT α β := by
        rintro rfl
        rw [(phi_eq_zero_iff h _).2 (Or.inr rfl)] at hP
        exact hT'0 hP.symm
      have hnegT : -isoT α β = isoT α β := neg_eq_of_add_eq_zero_left isoT_add_isoT
      have hPT0 : P + isoT α β ≠ 0 := by
        intro e
        apply hPT
        rw [← hnegT]
        exact eq_neg_of_add_eq_zero_left e
      have hPTT : P + isoT α β ≠ isoT α β := fun e => hP0 (by simpa using e)
      have hPTP : P + isoT α β ≠ P := fun e => hT0 (by simpa using e)
      let g : Fin 4 → two.ker := fun i =>
        ⟨![0, isoT α β, P, P + isoT α β] i, by
          fin_cases i
          · exact zero_mem _
          · exact hTk
          · exact hPk
          · exact add_mem hPk hTk⟩
      have hg : Function.Injective g := by
        intro i j hij
        have hv := congrArg Subtype.val hij
        fin_cases i <;> fin_cases j <;>
          simp [g, hT0, hT0.symm, hP0, hP0.symm, hPT, hPT.symm, hPT0, hPT0.symm, hPTT,
            hPTT.symm, hPTP, hPTP.symm] at hv ⊢
      have h4 : 4 ≤ Nat.card two.ker := by
        simpa using Nat.card_le_card_of_injective g hg
      calc 4 = 1 * 4 := by ring
        _ ≤ _ := Nat.mul_le_mul hrel h4
    · have hinf : H.addSubgroupOf Kψ = ⊥ := by
        rw [eq_bot_iff]
        rintro ⟨q, hq⟩ hqH
        rw [AddSubgroup.mem_addSubgroupOf] at hqH
        rw [AddSubgroup.mem_bot]
        rcases (phiHat_eq_zero_iff h q).mp hq with h0 | h0
        · exact Subtype.ext h0
        · exact absurd (h0 ▸ hqH) hT'
      have hrel : H.relIndex (Kψ ⊔ H) = 2 := by
        rw [← e1, hinf, Nat.card_congr (QuotientAddGroup.quotientBot).toEquiv]
        exact card_ker_phiHat h
      have h2 : 1 < Nat.card two.ker := by
        rw [AddSubgroup.one_lt_card_iff_ne_bot]
        intro hb
        have := hTk
        rw [hb, AddSubgroup.mem_bot] at this
        exact hT0 this
      rw [hrel]
      omega
  have hc0 : 0 < Nat.card two.ker := Nat.card_pos
  have h1 : Nat.card two.ker * Nat.card (SqCl F) ≤
      Nat.card two.ker * (H.index * (phiHat α β h).range.index) := by
    rw [← hcount, hprod]
    calc 4 * two.range.index ≤ (H.relIndex (Kψ ⊔ H) * Nat.card two.ker) * two.range.index :=
          Nat.mul_le_mul_right _ key
      _ = Nat.card two.ker * (H.relIndex (Kψ ⊔ H) * two.range.index) := by ring
  have := Nat.le_of_mul_le_mul_left h1 hc0
  rwa [mul_comm] at this

theorem kummerSizeLower_of_twoDivision
    (hT : ∀ (W : WeierstrassCurve F) [W.IsElliptic], TwoDivisionCount F W) :
    KummerSizeLower F := fun α β h => by
  haveI := isoCurve_isElliptic h
  exact sizeLower_of_twoDivision h (hT _)

end Size

section Global

/-- **Remaining (iii), sharpened**: `4·[E(K_v) : 2E(K_v)] = |E(K_v)[2]|·|K_v^×/K_v^×²|` (and
`E(K_v)[2]` finite) for every elliptic curve over every finite completion of a number field.
Since `|K_v^×/K_v^×²| = 4·|O_v/2O_v|` (P3 `DischargeDyadic.card_sqCl_local`), this is
`[E(K_v) : 2E(K_v)] = |E(K_v)[2]|·|O_v/2O_v|`: Silverman AEC VII.6.3 / Schaefer 1996 Lemma 3.8;
TauCeti `WeierstrassCurve.index_range_nsmul_eq_natCard_torsionBy_mul`
(`TauCeti/AlgebraicGeometry/EllipticCurve/Affine/Point/Index/NSmul.lean`). -/
def TwoDivisionIndexFinite : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    [DecidableEq (v.adicCompletion K)] (W : WeierstrassCurve (v.adicCompletion K)) [W.IsElliptic],
    TwoDivisionCount (v.adicCompletion K) W

theorem kummerSizeFinite_of_twoDivision (hT : TwoDivisionIndexFinite) : KummerSizeFinite := by
  intro K _ _ v
  classical
  haveI : CharZero (v.adicCompletion K) :=
    (RingHom.charZero_iff (algebraMap K (v.adicCompletion K)).injective).1 inferInstance
  exact kummerSizeLower_of_twoDivision (hT K v)

/-- **Cassels' Selmer-ratio formula** from QR, MF, the dyadic norm index and
`TwoDivisionIndexFinite`. -/
theorem casselsSelmerRatio_of_twoDivision (hQR : QuadraticReciprocityK)
    (hMF : MultiquadraticFrobenius) (hDy : DyadicQuadraticNormIndex)
    (hT : TwoDivisionIndexFinite) : CasselsSelmerRatio :=
  casselsSelmerRatio_of_size hQR hMF hDy (kummerSizeFinite_of_twoDivision hT)

end Global

end ManinKP.DischargeCassels

end

section

/-! # Lane P3c (v4.36 only): `DyadicQuadraticNormIndex` from native TauCeti

TauCeti (d91980b) proves the local norm-index theorem for quadratic extensions over any
nonarchimedean local field with `2 ≠ 0`, in every residue characteristic:
`TauCeti.quadraticNormSubgroup_index_eq_two_of_not_isSquare`
(`TauCeti/NumberTheory/LocalField/QuadraticForm/Bimultiplicativity.lean`; O'Meara §63A,
Serre *A Course in Arithmetic* III.1 Thm 2), and it supplies
`IsDedekindDomain.HeightOneSpectrum.isNonarchimedeanLocalField_adicCompletion`
(`TauCeti/RingTheory/DedekindDomain/AdicValuation/ValuativeRel.lean`) given a finite residue ring.

The bridge: our `normSub h2 a ha ⊆ F^×/F^×²` pulls back along `F^× → F^×/F^×²` to
`TauCeti.quadraticNormSubgroup a` (`HilbertSolvable F a b ↔ b = x² − a y²`), and the index is
preserved under a surjective comap.
-/

namespace ManinKP.DischargeCasselsTau

open IsDedekindDomain NumberField ManinKP.ZywinaPhiHat ManinKP.ZywinaSelmer
open ManinKP.DischargeCassels

theorem sqClass_units {F : Type*} [Field F] (b : Fˣ) :
    sqClass (b : F) = (QuotientGroup.mk b : SqCl F) := by
  unfold sqClass
  rw [dif_neg b.ne_zero, Units.mk0_val]

theorem hilbertSolvable_iff_mem_quadraticNormSubgroup {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (a b : Fˣ) : HilbertSolvable F a b ↔ b ∈ TauCeti.quadraticNormSubgroup (a : F) := by
  rw [← TauCeti.hilbertSymbol_eq_one_iff_mem_quadraticNormSubgroup,
    TauCeti.hilbertSymbol_eq_one_iff,
    DischargeReciprocity.hilbertSolvable_iff_exists h2 a.ne_zero]

/-- Any field with `2 ≠ 0` whose TauCeti quadratic norm subgroups of nonsquares have index `2`
satisfies our `QuadraticNormIndex`. -/
theorem quadraticNormIndex_of_index_two {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (hT : ∀ a : Fˣ, ¬ IsSquare a → (TauCeti.quadraticNormSubgroup (a : F)).index = 2) :
    QuadraticNormIndex F := by
  refine ⟨h2, fun a ha hsq => ?_⟩
  set u : Fˣ := Units.mk0 a ha with hu_def
  have hu : ¬ IsSquare u := by
    rintro ⟨r, hr⟩
    exact hsq ⟨(r : F), by simpa [hu_def] using congrArg Units.val hr⟩
  have hcomap : (normSub h2 a ha).comap (QuotientGroup.mk' _) =
      TauCeti.quadraticNormSubgroup (u : F) := by
    ext b
    rw [Subgroup.mem_comap, QuotientGroup.mk'_apply, ← sqClass_units,
      mem_normSub h2 ha b.ne_zero]
    exact hilbertSolvable_iff_mem_quadraticNormSubgroup h2 u b
  rw [← Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective _), hcomap]
  exact hT u hu

/-- The quadratic norm index at EVERY finite place (dyadic included), from TauCeti. -/
theorem quadraticNormIndex_adic {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) : QuadraticNormIndex (v.adicCompletion K) := by
  haveI : Finite (𝓞 K ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  have h2 : (2 : v.adicCompletion K) ≠ 0 := DischargeReciprocity.two_ne_zero_of_algebra (K := K)
  exact quadraticNormIndex_of_index_two h2 fun a ha =>
    TauCeti.quadraticNormSubgroup_index_eq_two_of_not_isSquare h2 ha

/-- **`DyadicQuadraticNormIndex` PROVED** (v4.36, native TauCeti). -/
theorem dyadicQuadraticNormIndex_proved : DyadicQuadraticNormIndex :=
  fun _ _ _ v _ => quadraticNormIndex_adic v

/-- Cassels' Selmer ratio from QR, MF and local Kummer duality at finite and real places. -/
theorem casselsSelmerRatio_of_kummer (hQR : QuadraticReciprocityK)
    (hMF : MultiquadraticFrobenius) (hK : KummerDualityFiniteReal) : CasselsSelmerRatio :=
  casselsSelmerRatio_of_reduced hQR hMF dyadicQuadraticNormIndex_proved hK

end ManinKP.DischargeCasselsTau

end

section

/-! # Lane P3c (v4.36 only): `TwoDivisionIndexFinite` from native TauCeti

`[E(K_v) : 2E(K_v)] = |E(K_v)[2]|·|O_v/2O_v|` is TauCeti's
`WeierstrassCurve.index_range_nsmul_eq_natCard_torsionBy_mul` (formal groups + Tate's algorithm),
and `|K_v^×/K_v^×²| = 4·|𝓀|^{v(2)}` is `TauCeti.card_squareClass`. The two exponents are matched by
`TauCeti.span_natCast_eq_maximalIdeal_pow` and
`TauCeti.IsDiscreteValuationRing.natCard_quotient_maximalIdeal_pow`, transported along
`integerEquivAdicCompletionIntegers : 𝒪[K_v] ≃+* O_v`.
Finiteness of `E(K_v)[2]` is `WeierstrassCurve.finite_primaryComponent`.
-/

namespace ManinKP.DischargeCasselsTau

open IsDedekindDomain NumberField ManinKP.ZywinaPhiHat ManinKP.ZywinaSelmer
open ManinKP.DischargeCassels ValuativeRel

variable {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

/-- `|O_v/2O_v| = |𝓀_v|^{v(2)}`. -/
theorem natCard_adicCompletionIntegers_quot_two [Finite (𝓞 K ⧸ v.asIdeal)]
    (hn : ((2 : ℕ) : v.adicCompletion K) ≠ 0) :
    Nat.card (v.adicCompletionIntegers K ⧸
        Ideal.span {((2 : ℕ) : v.adicCompletionIntegers K)}) =
      Nat.card 𝓀[v.adicCompletion K] ^ TauCeti.natCastValuation (v.adicCompletion K) 2 hn := by
  let e : 𝒪[v.adicCompletion K] ≃+* v.adicCompletionIntegers K :=
    v.integerEquivAdicCompletionIntegers
  have hmap : Ideal.span {((2 : ℕ) : v.adicCompletionIntegers K)} =
      (Ideal.span {((2 : ℕ) : 𝒪[v.adicCompletion K])}).map (e : _ →+* _) := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  rw [Nat.card_congr (Ideal.quotientEquiv _ _ e hmap).toEquiv.symm,
    TauCeti.span_natCast_eq_maximalIdeal_pow (v.adicCompletion K) 2 hn,
    TauCeti.IsDiscreteValuationRing.natCard_quotient_maximalIdeal_pow]

/-- `|K_v^×/K_v^×²| = 4·|O_v/2O_v|`. -/
theorem natCard_sqCl_eq_four_mul [Finite (𝓞 K ⧸ v.asIdeal)] :
    Nat.card (SqCl (v.adicCompletion K)) =
      4 * Nat.card (v.adicCompletionIntegers K ⧸
        Ideal.span {((2 : ℕ) : v.adicCompletionIntegers K)}) := by
  have h2 : (2 : v.adicCompletion K) ≠ 0 := DischargeReciprocity.two_ne_zero_of_algebra (K := K)
  have hn : ((2 : ℕ) : v.adicCompletion K) ≠ 0 := by exact_mod_cast h2
  rw [natCard_adicCompletionIntegers_quot_two v hn]
  rw [show Nat.card (SqCl (v.adicCompletion K)) =
      Nat.card (TauCeti.MultiplicativeSquareClassGroup (v.adicCompletion K)) from
    Nat.card_congr (QuotientGroup.quotientMulEquivOfEq
      (TauCeti.square_eq_range_powMonoidHom (G := (v.adicCompletion K)ˣ)).symm).toEquiv]
  exact TauCeti.card_squareClass h2

/-- **`TwoDivisionCount` at every finite place, PROVED from TauCeti.** -/
theorem twoDivisionCount_adic [DecidableEq (v.adicCompletion K)]
    (W : WeierstrassCurve (v.adicCompletion K)) [W.IsElliptic] :
    TwoDivisionCount (v.adicCompletion K) W := by
  haveI : Finite (𝓞 K ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  have hn : ((2 : ℕ) : 𝓞 K) ≠ 0 := by norm_num
  refine ⟨?_, ?_⟩
  · haveI := W.finite_primaryComponent v hn
    refine Finite.of_injective
      (fun x : (nsmulAddMonoidHom (α := W.toAffine.Point) 2).ker =>
        (⟨x.1, AddCommGroup.mem_primaryComponent.2 ⟨1, by
          have h : (2 : ℕ) • (x.1 : W.toAffine.Point) = 0 := AddMonoidHom.mem_ker.1 x.2
          simpa using h⟩⟩ :
          AddCommGroup.primaryComponent W.toAffine.Point 2)) ?_
    intro x y hxy
    exact Subtype.ext (Subtype.mk.inj hxy)
  · rw [W.index_range_nsmul_eq_natCard_torsionBy_mul v hn,
      ← TauCeti.natCard_ker_nsmulAddMonoidHom_eq_natCard_torsionBy, natCard_sqCl_eq_four_mul v]
    ring

/-- **`TwoDivisionIndexFinite` PROVED** (v4.36, native TauCeti). -/
theorem twoDivisionIndexFinite_proved : TwoDivisionIndexFinite :=
  fun _ _ _ v _ W _ => twoDivisionCount_adic v W

/-- **Cassels' Selmer-ratio formula** from QR and MF alone (the local package is discharged). -/
theorem casselsSelmerRatio_of_QR_MF (hQR : QuadraticReciprocityK)
    (hMF : MultiquadraticFrobenius) : CasselsSelmerRatio :=
  casselsSelmerRatio_of_twoDivision hQR hMF dyadicQuadraticNormIndex_proved
    twoDivisionIndexFinite_proved

end ManinKP.DischargeCasselsTau

end
