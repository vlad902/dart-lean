module

public import DartLean.Slop.RingProperties.P_79.Def
public import DartLean.Slop.Radicals.MatrixJacobson
public import DartLean.Slop.Radicals.JacobsonIdempotent
public import DartLean.Slop.ChainConditions.Semiperfect
public import DartLean.Slop.FPF.FPFPiRegular
public import DartLean.Slop.PI.PIRegularStalk
public import DartLean.Slop.Regular.ExchangeMaximalBadIdeal

@[expose] public section

universe u

/-! # The denominator identity for a left FPF ring

`S = R ⧸ J(R)` carries a family `fᵢ` of orthogonal
central idempotents; an element of `P = ∏ fᵢ S` is a family `q : L → S` read through the `fᵢ`.

* `FPFPiRegularPatch.DenomIdentity f`: for `q₁,…,q_t ∈ P` there are `d_{k,0},…,d_{k,t} ∈ S` with
  `qⱼ d_{k,0} = d_{k,j+1}` in `P` and `1 = Σ s_{k,l} d_{k,l}` in `S`; so `1 ∈ S·D + Σ S·qⱼ·D` for
  `D = {d : qⱼ d ∈ S ∀ j}`.
* `FPFPiRegularPatch.denomIdentity_of_fpf` (E0, the only FPF input): a left FPF ring whose
  idempotents lift modulo `J` satisfies the denominator identity for every orthogonal family of
  central idempotents of `R ⧸ J`.  Lift `fᵢ` to idempotents `Eᵢ` and `fᵢ qⱼ` to `aⱼᵢ ∈ EᵢREᵢ`;
  the module `M = R^{t+1} ⧸ K`, `K` spanned by `(-aⱼᵢ, …, Eᵢ, …)`, is faithful because finite sums
  of the `REᵢ` are direct (`sum_eq_zero_of_mul_mem_jacobson`, through `J(Mₙ(R)) = Mₙ(J)`), so a
  finite family of maps `M → R` covers `1`; reduce modulo `J`.
* `FPFPiRegularPatch.exists_eq_of_central` (E1): under the denominator identity every family of
  central idempotents `cᵢ` is represented in `S`: `fᵢ s = fᵢ cᵢ` for one `s`.
-/



namespace DartLean

namespace FPFPiRegularPatch

open Finset

/-- The **denominator identity** for a family `f` of elements of `S`. -/
def DenomIdentity {S L : Type*} [Ring S] (f : L → S) : Prop :=
  ∀ (t : ℕ) (q : Fin t → L → S), ∃ (N : ℕ) (s d : Fin N → Fin (t + 1) → S),
    (∀ k j i, f i * q j i * d k 0 = f i * d k j.succ) ∧ ∑ k, ∑ l, s k l * d k l = 1

section E1

variable {S L : Type*} [Ring S] {f : L → S}

/-- **E1.** Under the denominator identity, a family of central idempotents is represented in `S`
on the `fᵢ`-components. -/
theorem exists_eq_of_central (hf : ∀ i, f i ∈ Subring.center S) (hden : DenomIdentity f)
    (c : L → S) (hc : ∀ i, IsIdempotentElem (c i) ∧ c i ∈ Subring.center S) :
    ∃ s, ∀ i, f i * s = f i * c i := by
  obtain ⟨N, s, d, hrel, h1⟩ := hden 1 fun _ => c
  refine ⟨∑ k, ∑ l, s k l * d k 1, fun i => ?_⟩
  have hfc : ∀ g, g * f i = f i * g := Subring.mem_center_iff.mp (hf i)
  have hcc : ∀ g, g * c i = c i * g := Subring.mem_center_iff.mp (hc i).2
  have key : ∀ k l, f i * c i * d k l = f i * d k 1 := by
    intro k l
    have h0 := hrel k 0 i
    rw [Fin.succ_zero_eq_one] at h0
    fin_cases l
    · exact h0
    · change f i * c i * d k 1 = f i * d k 1
      calc f i * c i * d k 1 = c i * (f i * d k 1) := by rw [hcc (f i), mul_assoc]
        _ = c i * (f i * c i * d k 0) := by rw [h0]
        _ = f i * c i * d k 0 := by
          rw [hcc (f i), ← mul_assoc, ← mul_assoc, (hc i).1.eq]
        _ = f i * d k 1 := h0
  calc f i * ∑ k, ∑ l, s k l * d k 1 = ∑ k, ∑ l, s k l * (f i * d k 1) := by
        rw [mul_sum]
        refine sum_congr rfl fun k _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun l _ => ?_
        rw [← mul_assoc, ← hfc, mul_assoc]
    _ = ∑ k, ∑ l, s k l * (f i * c i * d k l) := by simp only [key]
    _ = f i * c i * ∑ k, ∑ l, s k l * d k l := by
        rw [mul_sum]
        refine sum_congr rfl fun k _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun l _ => ?_
        have : ∀ g, g * (f i * c i) = f i * c i * g := fun g => by
          rw [← mul_assoc, hfc, mul_assoc, hcc, ← mul_assoc]
        rw [← mul_assoc, this, mul_assoc]
    _ = f i * c i := by rw [h1, mul_one]

end E1

section E0

variable {R : Type u} [Ring R]

/-- **Finite sums of the `R Eᵢ` are direct** when the `Eᵢ` are pairwise orthogonal modulo `J`:
if `yᵢ ∈ R Eᵢ` and `Σ_{i ∈ F} yᵢ = 0` then every `yᵢ = 0`. -/
theorem sum_eq_zero_of_mul_mem_jacobson {L : Type*} (E : L → R) (hE : ∀ i, IsIdempotentElem (E i))
    (hJ : ∀ i k, i ≠ k → E i * E k ∈ Ring.jacobson R) (F : Finset L) (y : L → R)
    (hy : ∀ i ∈ F, y i * E i = y i) (hs : ∑ i ∈ F, y i = 0) : ∀ i ∈ F, y i = 0 := by
  classical
  let Γ : Matrix F F R := fun i k => E i * E k + if i = k then 1 - E k else 0
  have hΓ : Γ - 1 ∈ Ring.jacobson (Matrix F F R) := by
    rw [ring_jacobson_matrix, Ideal.mem_matrix]
    intro i k
    by_cases hik : i = k
    · subst hik
      rw [Matrix.sub_apply, Matrix.one_apply_eq]
      simp only [Γ, ↓reduceIte, (hE (i : L)).eq]
      rw [add_sub_cancel, sub_self]
      exact zero_mem _
    · have : (i : L) ≠ k := fun h => hik (Subtype.ext h)
      rw [Matrix.sub_apply, Matrix.one_apply_ne hik]
      simp only [Γ, hik, ↓reduceIte, add_zero, sub_zero]
      exact hJ _ _ this
  have hU : IsUnit Γ := by
    have := (mem_jacobson_iff_isUnit.mp hΓ) 1 1
    simpa using this
  have hv : Matrix.vecMul (fun i : F => y i) Γ = 0 := by
    funext k
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, Γ, mul_add, sum_add_distrib, mul_ite,
      mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
    have hk := hy k k.property
    rw [mul_sub, mul_one, hk, sub_self, add_zero]
    calc ∑ i : F, y i * (E i * E k) = (∑ i : F, y i) * E k := by
          rw [sum_mul]
          refine sum_congr rfl fun i _ => ?_
          rw [← mul_assoc, hy i i.property]
      _ = 0 := by rw [sum_coe_sort F y, hs, zero_mul]
  obtain ⟨U, hUΓ⟩ := hU
  intro i hi
  have : (fun i : F => y i) = 0 := by
    calc (fun i : F => y i) = Matrix.vecMul (fun i : F => y i) (Γ * ↑U⁻¹) := by
          rw [← hUΓ, Units.mul_inv, Matrix.vecMul_one]
      _ = 0 := by rw [← Matrix.vecMul_vecMul, hv, Matrix.zero_vecMul]
  exact congrFun this ⟨i, hi⟩

/-- **E0: the denominator identity for a left FPF ring.** -/
theorem denomIdentity_of_fpf (h79 : P_79.{u}.left R) (hlift : IdempotentsLiftModJacobson R)
    {L : Type*} (f : L → R ⧸ Ring.jacobson R) (hfi : ∀ i, IsIdempotentElem (f i))
    (hfc : ∀ i, f i ∈ Subring.center (R ⧸ Ring.jacobson R))
    (horth : ∀ i j, i ≠ j → f i * f j = 0) : DenomIdentity f := by
  classical
  intro t q
  let mk := Ideal.Quotient.mk (Ring.jacobson R)
  -- idempotent lifts `Eᵢ` of `fᵢ`
  have hlift' : ∀ i, ∃ E : R, IsIdempotentElem E ∧ mk E = f i := by
    intro i
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (f i)
    have : x * x - x ∈ Ring.jacobson R := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul]
      change mk x * mk x - mk x = 0
      rw [hx, (hfi i).eq, sub_self]
    obtain ⟨E, hE, hEx⟩ := hlift x this
    refine ⟨E, hE, ?_⟩
    rw [← hx]
    exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr hEx
  choose E hE hEf using hlift'
  have hEJ : ∀ i k, i ≠ k → E i * E k ∈ Ring.jacobson R := fun i k hik => by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul]
    change mk (E i) * mk (E k) = 0
    rw [hEf, hEf, horth i k hik]
  -- lifts `aⱼᵢ ∈ Eᵢ R Eᵢ` of `fᵢ qⱼᵢ`
  choose qt hqt using fun j i => Ideal.Quotient.mk_surjective (I := Ring.jacobson R) (q j i)
  let a : Fin t → L → R := fun j i => E i * qt j i * E i
  have hEa : ∀ j i, E i * a j i = a j i := fun j i => by
    simp only [a, ← mul_assoc, (hE i).eq]
  -- the graph module
  let gen : L × Fin t → Fin (t + 1) → R := fun p => Pi.single 0 (-a p.2 p.1) + Pi.single p.2.succ (E p.1)
  let K : Submodule R (Fin (t + 1) → R) := Submodule.span R (Set.range gen)
  have hgen0 : ∀ p, gen p 0 = -a p.2 p.1 := fun p => by
    simp [gen]
  have hgens : ∀ p j, gen p j.succ = if p.2 = j then E p.1 else 0 := fun p j => by
    simp [gen, Pi.single_apply, eq_comm]
  have hfirst : ∀ v ∈ K, (∀ j : Fin t, v j.succ = 0) → v 0 = 0 := by
    intro v hv hvs
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hv
    set F := c.support.image Prod.fst with hF
    have hcoord : ∀ l, (c.sum fun p r => r • gen p) l =
        ∑ i ∈ F, ∑ j, c (i, j) * gen (i, j) l := by
      intro l
      rw [Finsupp.sum, Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [← sum_product (s := F) (t := univ) (f := fun p => c p * gen p l)]
      refine sum_subset (fun p hp => ?_) (fun p _ hp => ?_)
      · exact mem_product.mpr ⟨mem_image_of_mem _ hp, mem_univ _⟩
      · rw [Finsupp.notMem_support_iff.mp hp, zero_mul]
    have hind : ∀ j, ∀ i ∈ F, c (i, j) * E i = 0 := by
      intro j
      refine sum_eq_zero_of_mul_mem_jacobson E hE hEJ F (fun i => c (i, j) * E i)
        (fun i _ => by rw [mul_assoc, (hE i).eq]) ?_
      have := hvs j
      rw [hcoord] at this
      rw [← this]
      refine sum_congr rfl fun i _ => ?_
      simp [hgens]
    rw [hcoord]
    refine sum_eq_zero fun i hi => sum_eq_zero fun j _ => ?_
    rw [hgen0, mul_neg, neg_eq_zero, ← hEa, ← mul_assoc, hind j i hi, zero_mul]
  -- `M = V ⧸ K` is finitely generated and faithful
  let M := (Fin (t + 1) → R) ⧸ K
  have hfin : Module.Finite R M := inferInstance
  have hfaith : FaithfulSMul R M := by
    refine ⟨fun {r₁ r₂} h => ?_⟩
    have h1 := h (K.mkQ (Pi.single 0 1))
    rw [← map_smul, ← map_smul, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, ← sub_smul] at h1
    have := hfirst _ h1 fun j => by simp [Fin.succ_ne_zero]
    simpa [sub_eq_zero] using this
  obtain ⟨n, g, hg⟩ := h79 M hfin hfaith
  obtain ⟨w, hw⟩ := hg 1
  choose vt hvt using fun k => Submodule.Quotient.mk_surjective K (w k)
  let φ : Fin n → (Fin (t + 1) → R) →ₗ[R] R := fun k => g ∘ₗ LinearMap.single R (fun _ => M) k ∘ₗ K.mkQ
  let d : Fin n → Fin (t + 1) → R := fun k l => φ k (fun j => if l = j then 1 else 0)
  have hφ : ∀ k v, φ k v = ∑ l, v l * d k l := fun k v => by
    rw [LinearMap.pi_apply_eq_sum_univ]; rfl
  have hφsingle : ∀ k l (r : R), φ k (Pi.single l r) = r * d k l := fun k l r => by
    rw [hφ]
    simp [Pi.single_apply]
  have hrel : ∀ k j i, a j i * d k 0 = E i * d k j.succ := by
    intro k j i
    have h0 : φ k (gen (i, j)) = 0 := by
      have : gen (i, j) ∈ K := Submodule.subset_span ⟨(i, j), rfl⟩
      have h0' : K.mkQ (gen (i, j)) = 0 := (Submodule.Quotient.mk_eq_zero K).mpr this
      simp only [φ, LinearMap.comp_apply, h0', map_zero]
    simp only [gen, map_add, hφsingle] at h0
    rw [neg_mul, neg_add_eq_zero] at h0
    exact h0
  have h1 : ∑ k, ∑ l, vt k l * d k l = 1 := by
    rw [← hw]
    conv_rhs => rw [← Finset.univ_sum_single w, map_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [← hφ, ← hvt]
    rfl
  refine ⟨n, fun k l => mk (vt k l), fun k l => mk (d k l), fun k j i => ?_, ?_⟩
  · have hc : ∀ g, g * f i = f i * g := Subring.mem_center_iff.mp (hfc i)
    have := congrArg mk (hrel k j i)
    simp only [a, map_mul] at this
    change mk (E i) * mk (qt j i) * mk (E i) * mk (d k 0) = mk (E i) * mk (d k j.succ) at this
    rw [hEf, hqt, hc, ← mul_assoc, (hfi i).eq] at this
    exact this
  · rw [← map_one mk, ← h1, map_sum]
    simp only [map_sum, map_mul]

end E0

end FPFPiRegularPatch

end DartLean

/-! ## `S = P`: the Jacobson quotient of a π-regular left FPF ring of bounded index is a full product

`S = R ⧸ J(R)`; `fᵢ` (`i ∈ L`) is a maximal orthogonal family of central matrix summands of `S`
(`FPFPiRegular.IsMatrixCornerSummand`); `P = ∏ fᵢ S` is represented by families
`x : L → S` read through the `fᵢ`.

* `FPFPiRegularPatch.UnitData`: matrix units of one summand padded to `ℕ`-indices (`< n`), and
  `FPFPiRegularPatch.exists_unitData` extracting them from `IsMatrixCornerSummand`.
* `FPFPiRegularPatch.corner_inv`: in a regular reduced corner `εSε` every element `a` has a
  commuting relative inverse `y` with `a y` central in the corner.
* `FPFPiRegularPatch.exists_eq_of_denomIdentity` (E4): if `S` is π-regular and the family
  satisfies the denominator identity (`DenomIdentity`), every `x ∈ P` comes from `S`:
  `∃ s, ∀ i, fᵢ s = fᵢ xᵢ`.  Proof: if not, a two-sided ideal `𝓜` of `L → S`, maximal above the
  ideal of central idempotent families `c` on which `x` is in `S` (closed under joins by E1),
  gives a quotient `Q` whose corner at `ε = (E⁰⁰ᵢ)` is a division ring; the image of `S` in `Q`
  satisfies the stalk lemma's hypotheses (`PIRegularStalk.StalkHyp.mem`), so `x ≡ s` modulo
  `𝓜`, and the support idempotents of the entries of `x - s` give a family in the ideal that is
  `1` modulo `𝓜`.
* `FPFPiRegularPatch.exists_family_surjective_of_bdd` (**S = P**): for a π-regular left FPF ring
  `R` whose Jacobson quotient has bounded index `n` (PI is not needed; `exists_family_surjective`
  derives the bound from PI) there is an orthogonal family of central matrix summands `fᵢ` of
  `S = R ⧸ J(R)` (sizes `≤ n`, strongly regular corners) that is dense (`∀ i, fᵢ s = 0 → s = 0`)
  and onto `P` (`∀ x : L → S, ∃ s, ∀ i, fᵢ s = fᵢ xᵢ`).
-/



namespace DartLean

namespace FPFPiRegularPatch

open Finset

section Corner

variable {S : Type*} [Ring S] {ε : S}

theorem corner_eq_zero_of_sq (hred : ∀ x, IsNilpotent (ε * x * ε) → ε * x * ε = 0) {z : S}
    (hz : ε * z * ε = z) (hz2 : z * z = 0) : z = 0 := by
  have := hred z (by rw [hz]; exact ⟨2, by rw [pow_two, hz2]⟩)
  rwa [hz] at this

theorem corner_left (he : IsIdempotentElem ε) {z : S} (hz : ε * z * ε = z) : ε * z = z := by
  rw [← hz, ← mul_assoc, ← mul_assoc, he.eq]

theorem corner_right (he : IsIdempotentElem ε) {z : S} (hz : ε * z * ε = z) : z * ε = z := by
  rw [← hz, mul_assoc, he.eq]

theorem corner_mul (he : IsIdempotentElem ε) {x y : S} (hx : ε * x * ε = x) (hy : ε * y * ε = y) :
    ε * (x * y) * ε = x * y := by
  rw [show ε * (x * y) * ε = (ε * x) * (y * ε) by simp only [mul_assoc], corner_left he hx,
    corner_right he hy]

/-- Idempotents of a reduced corner are central in the corner. -/
theorem corner_idem_comm (he : IsIdempotentElem ε)
    (hred : ∀ x, IsNilpotent (ε * x * ε) → ε * x * ε = 0) {g b : S} (hg : ε * g * ε = g)
    (hgg : g * g = g) (hb : ε * b * ε = b) : g * b = b * g := by
  have hεg := corner_left he hg
  have hgε := corner_right he hg
  have hεb := corner_left he hb
  have hbε := corner_right he hb
  have h1 : g * b * (ε - g) = 0 := by
    refine corner_eq_zero_of_sq hred ?_ ?_
    · rw [show ε * (g * b * (ε - g)) * ε = (ε * g) * b * ((ε - g) * ε) by
        simp only [mul_assoc], hεg, sub_mul, he.eq, hgε]
    · rw [show g * b * (ε - g) * (g * b * (ε - g)) = g * b * ((ε - g) * g) * b * (ε - g) by
        simp only [mul_assoc], sub_mul, hεg, hgg, sub_self, mul_zero, zero_mul, zero_mul]
  have h2 : (ε - g) * b * g = 0 := by
    refine corner_eq_zero_of_sq hred ?_ ?_
    · rw [show ε * ((ε - g) * b * g) * ε = (ε * (ε - g)) * b * (g * ε) by
        simp only [mul_assoc], mul_sub, he.eq, hεg, hgε]
    · rw [show (ε - g) * b * g * ((ε - g) * b * g) = (ε - g) * b * (g * (ε - g)) * b * g by
        simp only [mul_assoc], mul_sub, hgε, hgg, sub_self, mul_zero, zero_mul, zero_mul]
  rw [mul_sub, mul_assoc, hbε, sub_eq_zero] at h1
  rw [sub_mul, sub_mul, hεb, sub_eq_zero] at h2
  rw [h1, h2, mul_assoc]

/-- **Relative inverses in a regular reduced corner.** -/
theorem corner_inv (he : IsIdempotentElem ε)
    (hred : ∀ x, IsNilpotent (ε * x * ε) → ε * x * ε = 0)
    (hreg : ∀ x, ∃ y, ε * x * ε = (ε * x * ε) * (ε * y * ε) * (ε * x * ε)) {a : S}
    (ha : ε * a * ε = a) :
    ∃ y, ε * y * ε = y ∧ a * y * a = a ∧ a * y = y * a ∧
      ∀ b, ε * b * ε = b → a * y * b = b * (a * y) := by
  obtain ⟨y0, hy0⟩ := hreg a
  rw [ha] at hy0
  obtain ⟨y1, hy1def⟩ : ∃ y1, y1 = ε * y0 * ε := ⟨_, rfl⟩
  rw [← hy1def] at hy0
  have hy1 : ε * y1 * ε = y1 := by
    rw [hy1def, show ε * (ε * y0 * ε) * ε = (ε * ε) * y0 * (ε * ε) by simp only [mul_assoc],
      he.eq]
  have hεa := corner_left he ha
  have haε := corner_right he ha
  have hεy := corner_left he hy1
  have hyε := corner_right he hy1
  have hec : ε * (a * y1) * ε = a * y1 := by
    rw [← mul_assoc, hεa, mul_assoc, hyε]
  have hfc : ε * (y1 * a) * ε = y1 * a := by
    rw [← mul_assoc, hεy, mul_assoc, haε]
  have hee : a * y1 * (a * y1) = a * y1 := by
    rw [← mul_assoc, ← hy0]
  have hff : y1 * a * (y1 * a) = y1 * a := by
    rw [show y1 * a * (y1 * a) = y1 * (a * y1 * a) by simp only [mul_assoc], ← hy0]
  have hecomm : ∀ b, ε * b * ε = b → a * y1 * b = b * (a * y1) := fun b hb =>
    corner_idem_comm he hred hec hee hb
  have hfcomm : ∀ b, ε * b * ε = b → y1 * a * b = b * (y1 * a) := fun b hb =>
    corner_idem_comm he hred hfc hff hb
  have hef : a * y1 = y1 * a := by
    have h1 : a * y1 = y1 * a * (a * y1) := by
      rw [← mul_assoc, hfcomm a ha, ← mul_assoc a y1 a, ← hy0]
    have h2 : y1 * a = y1 * a * (a * y1) := by
      rw [show y1 * a * (a * y1) = y1 * (a * (a * y1)) by simp only [mul_assoc],
        ← hecomm a ha, ← hy0]
    rw [h1, ← h2]
  have hay : a * (y1 * a * y1) = a * y1 := by
    rw [show a * (y1 * a * y1) = (a * y1 * a) * y1 by simp only [mul_assoc], ← hy0]
  refine ⟨y1 * a * y1, ?_, ?_, ?_, fun b hb => ?_⟩
  · rw [show ε * (y1 * a * y1) * ε = (ε * y1) * a * (y1 * ε) by simp only [mul_assoc], hεy, hyε]
  · rw [hay, ← hy0]
  · rw [hay, show y1 * a * y1 * a = y1 * (a * y1 * a) by simp only [mul_assoc], ← hy0, hef]
  · rw [hay]
    exact hecomm b hb

end Corner

section UnitData

variable {S : Type*} [Ring S]

/-- Matrix units `E_{a0} = v a`, `E_{0a} = w a` (`a < m ≤ n`, padded by `0`) of a central summand
`f` with regular reduced corner `ε = E₀₀`. -/
structure UnitData (f ε : S) (n m : ℕ) (v w : ℕ → S) : Prop where
  f_idem : IsIdempotentElem f
  f_center : f ∈ Subring.center S
  ε_idem : IsIdempotentElem ε
  m_pos : 0 < m
  m_le : m ≤ n
  wv : ∀ a b, w a * v b = if a = b ∧ a < m then ε else 0
  v_zero : ∀ a, m ≤ a → v a = 0
  w_zero : ∀ a, m ≤ a → w a = 0
  v0 : v 0 = ε
  w0 : w 0 = ε
  sum : ∑ a ∈ range n, v a * w a = f
  v_ε : ∀ a, v a * ε = v a
  ε_w : ∀ a, ε * w a = w a
  red : ∀ x, IsNilpotent (ε * x * ε) → ε * x * ε = 0
  reg : ∀ x, ∃ y, ε * x * ε = (ε * x * ε) * (ε * y * ε) * (ε * x * ε)

namespace UnitData

variable {f ε : S} {n m : ℕ} {v w : ℕ → S} (h : UnitData f ε n m v w)
include h

theorem f_comm (r : S) : r * f = f * r := Subring.mem_center_iff.mp h.f_center r

theorem w_f (c : ℕ) : w c * f = w c := by
  rw [← h.sum, mul_sum]
  simp_rw [← mul_assoc, h.wv, ite_mul, zero_mul]
  by_cases hc : c < m
  · simp only [hc, and_true]
    rw [sum_ite_eq]
    simp only [mem_range.mpr (lt_of_lt_of_le hc h.m_le), ↓reduceIte, h.ε_w]
  · simp [hc, h.w_zero c (not_lt.mp hc)]

theorem f_v (c : ℕ) : f * v c = v c := by
  rw [← h.sum, sum_mul]
  simp_rw [mul_assoc, h.wv, mul_ite, mul_zero]
  by_cases hc : c < m
  · rw [sum_eq_single c]
    · simp [hc, h.v_ε]
    · intro b _ hb; simp [hb]
    · intro hc'; exact absurd (mem_range.mpr (lt_of_lt_of_le hc h.m_le)) hc'
  · rw [h.v_zero c (not_lt.mp hc)]
    exact sum_eq_zero fun b _ => by simp only [ite_eq_right_iff, and_imp]; intro hb hb'
                                    ; exact absurd (hb ▸ hb') hc

/-- The scalar lift `ê = Σ v_c e w_c` of a corner-central idempotent `e`. -/
theorem hat {e : S} (he : ε * e * ε = e) (hee : e * e = e)
    (hc : ∀ b, ε * b * ε = b → e * b = b * e) :
    IsIdempotentElem (∑ c ∈ range n, v c * e * w c) ∧
      (∑ c ∈ range n, v c * e * w c) ∈ Subring.center S ∧
      ε * (∑ c ∈ range n, v c * e * w c) * ε = e ∧
      ∀ b, (∑ c ∈ range n, v c * e * w c) * v b = v b * e := by
  set E := ∑ c ∈ range n, v c * e * w c with hEdef
  have heε : e * ε = e := corner_right h.ε_idem he
  have hεe : ε * e = e := corner_left h.ε_idem he
  have hEv : ∀ b, E * v b = v b * e := by
    intro b
    rw [hEdef, sum_mul]
    simp_rw [mul_assoc, h.wv, mul_ite, mul_zero]
    by_cases hb : b < m
    · rw [sum_eq_single b]
      · simp [hb, heε]
      · intro c _ hcb; simp [hcb]
      · intro hb'; exact absurd (mem_range.mpr (lt_of_lt_of_le hb h.m_le)) hb'
    · rw [h.v_zero b (not_lt.mp hb), zero_mul]
      exact sum_eq_zero fun c _ => by simp only [ite_eq_right_iff, and_imp]; intro hcb hc'
                                      ; exact absurd (hcb ▸ hc') hb
  have hwE : ∀ b, w b * E = e * w b := by
    intro b
    rw [hEdef, mul_sum]
    simp_rw [← mul_assoc, h.wv, ite_mul, zero_mul]
    by_cases hb : b < m
    · simp only [hb, and_true]
      rw [sum_ite_eq]
      simp only [mem_range.mpr (lt_of_lt_of_le hb h.m_le), ↓reduceIte, hεe]
    · simp [hb, h.w_zero b (not_lt.mp hb)]
  refine ⟨?_, ?_, ?_, hEv⟩
  · change E * E = E
    conv_lhs => rw [hEdef]
    rw [sum_mul]
    refine sum_congr rfl fun c _ => ?_
    rw [mul_assoc, hwE, ← mul_assoc, mul_assoc (v c), hee]
  · rw [Subring.mem_center_iff]
    intro s
    have hEf : E * f = E := by
      rw [hEdef, sum_mul]; exact sum_congr rfl fun c _ => by rw [mul_assoc, h.w_f]
    have hfE : f * E = E := by
      rw [hEdef, mul_sum]; exact sum_congr rfl fun c _ => by rw [← mul_assoc, ← mul_assoc, h.f_v]
    calc s * E = f * s * E := by rw [← h.f_comm, mul_assoc, hfE]
      _ = ∑ c ∈ range n, ∑ d ∈ range n, v c * (w c * s * v d) * e * w d := by
          rw [← h.sum, sum_mul, sum_mul]
          refine sum_congr rfl fun c _ => ?_
          rw [hEdef, mul_sum]
          refine sum_congr rfl fun d _ => ?_
          simp only [mul_assoc]
      _ = ∑ c ∈ range n, ∑ d ∈ range n, v c * e * (w c * s * v d) * w d := by
          refine sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
          have hcorner : ε * (w c * s * v d) * ε = w c * s * v d := by
            rw [← mul_assoc, ← mul_assoc, h.ε_w, mul_assoc _ (v d), h.v_ε]
          rw [mul_assoc (v c), ← hc _ hcorner, ← mul_assoc]
      _ = E * s * f := by
          rw [← h.sum, mul_sum, hEdef]
          simp_rw [sum_mul]
          conv_rhs => rw [sum_comm]
          refine sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
          simp only [mul_assoc]
      _ = E * s := by rw [mul_assoc, h.f_comm, ← mul_assoc, hEf]
  · rw [← h.w0, hwE, h.w0, heε, heε]

end UnitData

open FPFPiRegular in
/-- Padded matrix units of a central matrix summand. -/
theorem exists_unitData {f : S} {n : ℕ} (h : IsMatrixCornerSummand f n) :
    ∃ (ε : S) (m : ℕ) (v w : ℕ → S), UnitData f ε n m v w := by
  classical
  obtain ⟨hfi, hfc, -, m, hm, E, hmn, hE, hsum, hreg, hred⟩ := h
  set o : Fin m := ⟨0, hm⟩
  let v : ℕ → S := fun a => if ha : a < m then E ⟨a, ha⟩ o else 0
  let w : ℕ → S := fun a => if ha : a < m then E o ⟨a, ha⟩ else 0
  have hoo : E o o * E o o = E o o := by rw [hE]; simp
  refine ⟨E o o, m, v, w, ⟨hfi, hfc, hoo, hm, hmn, fun a b => ?_, fun a ha => ?_,
    fun a ha => ?_, ?_, ?_, ?_, fun a => ?_, fun a => ?_, hred, hreg⟩⟩
  · by_cases ha : a < m
    · by_cases hb : b < m
      · simp only [w, v, ha, hb, dite_true, hE, Fin.mk.injEq, and_true]
      · have hab : ¬ (a = b) := fun h' => hb (h' ▸ ha)
        simp [w, v, hb, hab]
    · simp [w, ha]
  · simp [v, not_lt.mpr ha]
  · simp [w, not_lt.mpr ha]
  · simp [v, hm, o]
  · simp [w, hm, o]
  · rw [← hsum, ← sum_subset (range_subset_range.mpr hmn) fun a _ ha => by
      simp [v, not_lt.mp (fun h' => ha (mem_range.mpr h'))], ← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun a _ => ?_
    simp only [v, w, a.isLt, dite_true, hE, ↓reduceIte]
  · by_cases ha : a < m
    · simp only [v, ha, dite_true, hE, ↓reduceIte]
    · simp [v, ha]
  · by_cases ha : a < m
    · simp only [w, ha, dite_true, hE, ↓reduceIte]
    · simp [w, ha]

end UnitData

section Patch

variable {S : Type*} [Ring S]

theorem pi_mk'_eq_zero_iff {A : Type*} [Ring A] (P : TwoSidedIdeal A) (a : A) :
    P.ringCon.mk' a = 0 ↔ a ∈ P := by
  rw [TwoSidedIdeal.mem_iff, ← map_zero P.ringCon.mk']
  exact RingCon.eq _

theorem mk'_eq_mk'_iff {A : Type*} [Ring A] (P : TwoSidedIdeal A) (a b : A) :
    P.ringCon.mk' a = P.ringCon.mk' b ↔ a - b ∈ P := by
  rw [← sub_eq_zero, ← map_sub, pi_mk'_eq_zero_iff]

/-- In a ring, a central idempotent `g` and a two-sided ideal `𝓜` maximal among proper ones
(above itself): `g ∈ 𝓜` or `1 - g ∈ 𝓜`. -/
theorem mem_or_one_sub_mem {A : Type*} [Ring A] (𝓜 : TwoSidedIdeal A)
    (hmax : ∀ I : TwoSidedIdeal A, 𝓜 ≤ I → (1 : A) ∉ I → I ≤ 𝓜) {g : A}
    (hg : ∀ r, r * g = g * r) (hgg : g * g = g) : g ∈ 𝓜 ∨ 1 - g ∈ 𝓜 := by
  by_contra! H
  let I : TwoSidedIdeal A := TwoSidedIdeal.mk' {y | y * (1 - g) ∈ 𝓜}
    (by simp) (fun hx hy => by simpa [add_mul] using 𝓜.add_mem hx hy)
    (fun hx => by simpa [neg_mul] using 𝓜.neg_mem hx)
    (fun {x y} hy => by simpa [mul_assoc] using 𝓜.mul_mem_left x _ hy)
    (fun {x y} hx => by
      have hc : y * (1 - g) = (1 - g) * y := by rw [mul_sub, sub_mul, mul_one, one_mul, hg]
      have : x * y * (1 - g) = x * (1 - g) * y := by simp only [mul_assoc, hc]
      simpa [this] using 𝓜.mul_mem_right _ y hx)
  have hI : ∀ y, y ∈ I ↔ y * (1 - g) ∈ 𝓜 := fun y => TwoSidedIdeal.mem_mk' _ _ _ _ _ _ y
  have hle : 𝓜 ≤ I := fun y hy => (hI y).mpr (𝓜.mul_mem_right _ _ hy)
  have h1 : (1 : A) ∉ I := fun h1 => H.2 (by simpa using (hI 1).mp h1)
  apply H.1
  apply hmax I hle h1
  rw [hI, mul_sub, mul_one, hgg, sub_self]
  exact 𝓜.zero_mem

/-- Coordinatewise central idempotent families. -/
def PCen {L : Type*} (c : L → S) : Prop :=
  ∀ i, IsIdempotentElem (c i) ∧ c i ∈ Subring.center S

theorem PCen.comm {L : Type*} {c : L → S} (hc : PCen c) (r : L → S) : r * c = c * r :=
  funext fun i => Subring.mem_center_iff.mp (hc i).2 (r i)

theorem PCen.idem {L : Type*} {c : L → S} (hc : PCen c) : c * c = c :=
  funext fun i => (hc i).1.eq

theorem PCen.mul {L : Type*} {c c' : L → S} (hc : PCen c) (hc' : PCen c') : PCen (c * c') :=
  fun i => ⟨(hc i).1.mul_of_commute (Subring.mem_center_iff.mp (hc i).2 (c' i)).symm (hc' i).1,
    Subring.mul_mem _ (hc i).2 (hc' i).2⟩

theorem PCen.one_sub {L : Type*} {c : L → S} (hc : PCen c) : PCen (1 - c) :=
  fun i => ⟨(hc i).1.one_sub, Subring.sub_mem _ (Subring.one_mem _) (hc i).2⟩

/-- Join of central idempotents: the bookkeeping identity for `(c ∨ c') x ∈ S`. -/
theorem join_aux {F C C' X s s' t : S} (hF : ∀ r, r * F = F * r) (hC : ∀ r, r * C = C * r)
    (hC' : ∀ r, r * C' = C' * r) (hCi : C * C = C) (h1 : F * C * X = F * C * s)
    (h2 : F * C' * X = F * C' * s') (ht : F * t = F * C) :
    F * (1 - (1 - C) * (1 - C')) * X = F * (1 - (1 - C) * (1 - C')) * (t * s + (1 - t) * s') := by
  have e1 : F * (1 - (1 - C) * (1 - C')) = F * C + F * C' - F * C * C' := by noncomm_ring
  have e2 : F * C * C' * X = F * C * C' * s' :=
    calc F * C * C' * X = C * (F * C' * X) := by rw [← hF C]; simp only [mul_assoc]
      _ = C * (F * C' * s') := by rw [h2]
      _ = F * C * C' * s' := by rw [← hF C]; simp only [mul_assoc]
  have eFCt : F * C * t = F * C := by
    rw [mul_assoc, ← hC t, ← mul_assoc, ht, mul_assoc, hCi]
  have e3 : (F * C + F * C' - F * C * C') * t = F * C := by
    rw [sub_mul, add_mul, eFCt, mul_assoc F C', ← hC' t, ← mul_assoc, ht, mul_assoc (F * C) C',
      ← hC' t, ← mul_assoc, eFCt]
    abel
  rw [e1, sub_mul, add_mul, h1, h2, e2, mul_add, ← mul_assoc, e3, ← mul_assoc, mul_sub, mul_one,
    e3]
  noncomm_ring

variable {L : Type*} {f ε : L → S} {n : ℕ} {m : L → ℕ} {v w : L → ℕ → S}

/-- **E4: `S = P`.**  If `S` is π-regular and the family `fᵢ` (with padded matrix units and
regular reduced corners) satisfies the denominator identity, every family `x` is represented in
`S` on the `fᵢ`-components. -/
theorem exists_eq_of_denomIdentity (h46 : P_46 S)
    (hU : ∀ i, UnitData (f i) (ε i) n (m i) (v i) (w i)) (hden : DenomIdentity f)
    (x : L → S) : ∃ s, ∀ i, f i * s = f i * x i := by
  classical
  by_contra! hx
  have hfc : PCen f := fun i => ⟨(hU i).f_idem, (hU i).f_center⟩
  -- the families on which `x` is in `S`
  let Good : (L → S) → Prop := fun c => PCen c ∧ ∃ s, ∀ i, f i * c i * x i = f i * c i * s
  have good0 : Good 0 := ⟨fun i => ⟨IsIdempotentElem.zero, Subring.zero_mem _⟩, 0, by simp⟩
  have goodJoin : ∀ c c', Good c → Good c' → Good (1 - (1 - c) * (1 - c')) := by
    rintro c c' ⟨hc, s, hs⟩ ⟨hc', s', hs'⟩
    obtain ⟨t, ht⟩ := exists_eq_of_central (fun i => (hU i).f_center) hden c hc
    refine ⟨(hc.one_sub.mul hc'.one_sub).one_sub, t * s + (1 - t) * s', fun i => ?_⟩
    exact join_aux (hU i).f_comm (Subring.mem_center_iff.mp (hc i).2)
      (Subring.mem_center_iff.mp (hc' i).2) (hc i).1.eq (hs i) (hs' i) (ht i)
  -- the ideal `𝓙₀`
  let J0 : TwoSidedIdeal (L → S) := TwoSidedIdeal.mk'
    {y | ∃ c, Good c ∧ y * f * (1 - c) = 0} ⟨0, good0, by simp⟩
    (by
      rintro y y' ⟨c, hc, hyc⟩ ⟨c', hc', hyc'⟩
      refine ⟨_, goodJoin c c' hc hc', ?_⟩
      rw [sub_sub_cancel, add_mul, add_mul, ← mul_assoc, hyc, zero_mul, zero_add,
        ← (hc.1.one_sub).comm (1 - c'), ← mul_assoc, hyc', zero_mul])
    (by rintro y ⟨c, hc, hyc⟩; exact ⟨c, hc, by rw [neg_mul, neg_mul, hyc, neg_zero]⟩)
    (by rintro r y ⟨c, hc, hyc⟩; exact ⟨c, hc, by rw [mul_assoc, mul_assoc, ← mul_assoc y, hyc,
      mul_zero]⟩)
    (by
      rintro y r ⟨c, hc, hyc⟩
      refine ⟨c, hc, ?_⟩
      rw [mul_assoc y r, hfc.comm r, ← mul_assoc, mul_assoc _ r, hc.1.one_sub.comm r,
        ← mul_assoc, hyc, zero_mul])
  have hJ0mem : ∀ y, y ∈ J0 ↔ ∃ c, Good c ∧ y * f * (1 - c) = 0 := fun y =>
    TwoSidedIdeal.mem_mk' _ _ _ _ _ _ y
  have hJ0 : ∀ c, Good c → c ∈ J0 := fun c hc => (hJ0mem c).mpr ⟨c, hc, by
    rw [hfc.comm c, mul_assoc, mul_sub, mul_one, hc.1.idem, sub_self, mul_zero]⟩
  have h1J0 : (1 : L → S) ∉ J0 := by
    intro h1
    obtain ⟨c, ⟨hc, s, hs⟩, h⟩ := (hJ0mem 1).mp h1
    obtain ⟨i, hi⟩ := hx s
    apply hi
    have hfi : f i = f i * c i := by
      have := congrFun h i
      simp only [Pi.mul_apply, Pi.sub_apply, Pi.one_apply, one_mul, mul_sub, mul_one,
        Pi.zero_apply] at this
      exact sub_eq_zero.mp this
    calc f i * s = f i * c i * s := by rw [← hfi]
      _ = f i * c i * x i := (hs i).symm
      _ = f i * x i := by rw [← hfi]
  -- Zorn: a maximal proper two-sided ideal `𝓜 ⊇ J0`
  obtain ⟨𝓜, -, h𝓜⟩ := zorn_le_nonempty₀
    {I : TwoSidedIdeal (L → S) | J0 ≤ I ∧ (1 : L → S) ∉ I}
    (fun c hcB hc y hy => ⟨ChenExchange.chainSup c hc y hy,
      ⟨(hcB hy).1.trans fun a ha => ChenExchange.mem_chainSup.mpr ⟨y, hy, ha⟩,
        fun h1 => by
          obtain ⟨I, hI, h1I⟩ := ChenExchange.mem_chainSup.mp h1
          exact (hcB hI).2 h1I⟩,
      fun z hz a ha => ChenExchange.mem_chainSup.mpr ⟨z, hz, ha⟩⟩) J0 ⟨le_rfl, h1J0⟩
  have h1𝓜 : (1 : L → S) ∉ 𝓜 := h𝓜.prop.2
  have hmax : ∀ I : TwoSidedIdeal (L → S), 𝓜 ≤ I → (1 : L → S) ∉ I → I ≤ 𝓜 :=
    fun I hI h1I => h𝓜.2 ⟨h𝓜.prop.1.trans hI, h1I⟩ hI
  have hG𝓜 : ∀ c, Good c → c ∈ 𝓜 := fun c hc => h𝓜.prop.1 (hJ0 c hc)
  have h1f : 1 - f ∈ 𝓜 := h𝓜.prop.1 ((hJ0mem _).mpr ⟨0, good0, by
    rw [sub_zero, mul_one, sub_mul, one_mul, hfc.idem, sub_self]⟩)
  -- the quotient `Q = (L → S) ⧸ 𝓜`
  let π := 𝓜.ringCon.mk'
  have hπs : Function.Surjective π := 𝓜.ringCon.mk'_surjective
  have hπ0 : ∀ y, π y = 0 ↔ y ∈ 𝓜 := pi_mk'_eq_zero_iff 𝓜
  have hπeq : ∀ a b, π a = π b ↔ a - b ∈ 𝓜 := mk'_eq_mk'_iff 𝓜
  have hπf : ∀ y, π (f * y) = π y := fun y => (hπeq _ _).mpr (by
    rw [show f * y - y = -((1 - f) * y) by noncomm_ring]
    exact 𝓜.neg_mem (𝓜.mul_mem_right _ _ h1f))
  have hfy0 : ∀ y, f * y = 0 → y ∈ 𝓜 := fun y hy => by
    rw [← hπ0, ← hπf, hy, map_zero]
  let vh : ℕ → L → S := fun a i => v i a
  let wh : ℕ → L → S := fun a i => w i a
  have hfull : ∑ k : Fin n, vh k * ε * wh k = f := by
    funext i
    simp only [Finset.sum_apply, Pi.mul_apply, vh, wh]
    rw [Fin.sum_univ_eq_sum_range (fun a => v i a * ε i * w i a), ← (hU i).sum]
    exact sum_congr rfl fun a _ => by rw [(hU i).v_ε]
  have hεε : ε * ε = ε := funext fun i => (hU i).ε_idem.eq
  let B : Subring 𝓜.ringCon.Quotient := (π.comp (Pi.constRingHom L S)).range
  have hcorner : ∀ z : L → S, ε * (ε * z * ε) * ε = ε * z * ε := fun z => by
    rw [show ε * (ε * z * ε) * ε = (ε * ε) * z * (ε * ε) by simp only [mul_assoc], hεε]
  -- the hypotheses of the stalk lemma
  have hst : PIRegularStalk.StalkHyp B (π ε) (fun k : Fin n => π (vh k))
      (fun k : Fin n => π (wh k)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · change π ε * π ε = π ε
      rw [← map_mul, hεε]
    · intro h0
      apply h1𝓜
      have hε : ε ∈ 𝓜 := (hπ0 ε).mp h0
      have hf : f ∈ 𝓜 := by
        rw [← hfull]
        exact Finset.sum_induction _ (· ∈ 𝓜) (fun _ _ => 𝓜.add_mem) 𝓜.zero_mem
          fun k _ => 𝓜.mul_mem_right _ _ (𝓜.mul_mem_left _ _ hε)
      rw [show (1 : L → S) = (1 - f) + f by abel]
      exact 𝓜.add_mem h1f hf
    · intro z hz hz0
      obtain ⟨zt, rfl⟩ := hπs z
      set a := ε * zt * ε with hadef
      have hπa : π a = π zt := by rw [hadef, map_mul, map_mul]; exact hz
      have ha : ∀ i, ε i * a i * ε i = a i := fun i => congrFun (hcorner zt) i
      choose y hy using fun i => corner_inv (hU i).ε_idem (hU i).red (hU i).reg (ha i)
      have hhat := fun i => (hU i).hat (e := a i * y i)
        (corner_mul (hU i).ε_idem (ha i) (hy i).1)
        (by rw [← mul_assoc, (hy i).2.1]) (hy i).2.2.2
      let Eh : L → S := fun i => ∑ c ∈ range n, v i c * (a i * y i) * w i c
      have hEh : PCen Eh := fun i => ⟨(hhat i).1, (hhat i).2.1⟩
      have ha𝓜 : a ∉ 𝓜 := fun h => hz0 (by rw [← hπa, (hπ0 a).mpr h])
      have hEh𝓜 : Eh ∉ 𝓜 := by
        intro h
        apply ha𝓜
        have : a = ε * Eh * ε * a := funext fun i => by
          simp only [Pi.mul_apply, Eh]
          rw [(hhat i).2.2.1, (hy i).2.1]
        rw [this]
        exact 𝓜.mul_mem_right _ _ (𝓜.mul_mem_right _ _ (𝓜.mul_mem_left _ _ h))
      have h1E : 1 - Eh ∈ 𝓜 :=
        (mem_or_one_sub_mem 𝓜 hmax hEh.comm hEh.idem).resolve_left hEh𝓜
      have hay : π (a * y) = π ε := by
        symm
        rw [hπeq]
        have : ε - a * y = ε * (1 - Eh) * ε := funext fun i => by
          simp only [Pi.mul_apply, Pi.sub_apply, mul_sub, sub_mul, mul_one,
            (hU i).ε_idem.eq, Eh]
          rw [(hhat i).2.2.1]
        rw [this]
        exact 𝓜.mul_mem_right _ _ (𝓜.mul_mem_left _ _ h1E)
      refine ⟨π y, ?_, ?_, ?_⟩
      · rw [← map_mul, ← map_mul]
        congr 1
        exact funext fun i => (hy i).1
      · rw [← hπa, ← map_mul, hay]
      · rw [← hπa, ← map_mul, show y * a = a * y from funext fun i => ((hy i).2.2.1).symm, hay]
    · rw [← map_one π, ← hπf 1, mul_one, ← hfull, map_sum]
      simp only [map_mul]
    · rintro b ⟨s, rfl⟩
      obtain ⟨y, j, hj, hy⟩ := h46 s
      refine ⟨(π.comp (Pi.constRingHom L S)) y, ⟨y, rfl⟩, j, hj, ?_⟩
      rw [← map_pow, ← map_mul, ← map_mul, hy]
    · intro t q
      choose qt hqt using fun j => hπs (q j)
      obtain ⟨N, s, d, hrel, h1⟩ := hden t qt
      let cst := π.comp (Pi.constRingHom L S)
      have hqd : ∀ k j, q j * cst (d k 0) = cst (d k j.succ) := by
        intro k j
        rw [← hqt j]
        change π (qt j) * π (Pi.constRingHom L S (d k 0)) = π (Pi.constRingHom L S (d k j.succ))
        rw [← map_mul, hπeq]
        refine hfy0 _ (funext fun i => ?_)
        simp only [Pi.mul_apply, Pi.sub_apply, Pi.constRingHom_apply, Pi.zero_apply, mul_sub,
          Function.const_apply]
        rw [← mul_assoc, hrel k j i, sub_self]
      refine ⟨N, fun k => cst (s k 0) + ∑ j, cst (s k j.succ) * q j, fun k => cst (d k 0),
        fun k => ⟨⟨d k 0, rfl⟩, fun j => ⟨d k j.succ, (hqd k j).symm⟩⟩, ?_⟩
      rw [← map_one cst, ← h1, map_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [Fin.sum_univ_succ, add_mul, sum_mul, map_add, map_sum, map_mul]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      rw [mul_assoc, hqd, map_mul]
  -- `x ≡ s` modulo `𝓜`
  obtain ⟨s, hs⟩ := hst.mem (π x)
  set δ := x - Pi.constRingHom L S s with hδdef
  have hδ : δ ∈ 𝓜 := by
    rw [hδdef, ← hπeq]
    exact hs.symm
  -- support idempotents of the entries of `δ`
  have hcδ : ∀ (p : ℕ × ℕ) i, ε i * (w i p.1 * δ i * v i p.2) * ε i = w i p.1 * δ i * v i p.2 :=
    fun p i => by
      rw [← mul_assoc, ← mul_assoc, (hU i).ε_w, mul_assoc _ (v i p.2), (hU i).v_ε]
  choose Y hY using fun (p : ℕ × ℕ) i =>
    corner_inv (hU i).ε_idem (hU i).red (hU i).reg (hcδ p i)
  have hhat := fun (p : ℕ × ℕ) i => (hU i).hat (e := w i p.1 * δ i * v i p.2 * Y p i)
    (corner_mul (hU i).ε_idem (hcδ p i) (hY p i).1)
    (by rw [← mul_assoc, (hY p i).2.1]) (hY p i).2.2.2
  let Eh : ℕ × ℕ → L → S := fun p i =>
    ∑ c ∈ range n, v i c * (w i p.1 * δ i * v i p.2 * Y p i) * w i c
  have hEh : ∀ p, PCen (Eh p) := fun p i => ⟨(hhat p i).1, (hhat p i).2.1⟩
  have hEh𝓜 : ∀ p, Eh p ∈ 𝓜 := by
    intro p
    have : Eh p = ∑ k : Fin n, vh k * (wh p.1 * δ * vh p.2 * Y p) * wh k := funext fun i => by
      simp only [Finset.sum_apply, Pi.mul_apply, vh, wh, Eh]
      rw [Fin.sum_univ_eq_sum_range (fun c => v i c * (w i p.1 * δ i * v i p.2 * Y p i) * w i c)]
    rw [this]
    exact Finset.sum_induction _ (· ∈ 𝓜) (fun _ _ => 𝓜.add_mem) 𝓜.zero_mem
      fun k _ => 𝓜.mul_mem_right _ _ (𝓜.mul_mem_left _ _
      (𝓜.mul_mem_right _ _ (𝓜.mul_mem_right _ _ (𝓜.mul_mem_left _ _ hδ))))
  have hC : ∀ T : Finset (ℕ × ℕ), ∃ C : L → S, PCen C ∧ 1 - C ∈ 𝓜 ∧ ∀ p ∈ T, C * Eh p = 0 := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨1, fun i => ⟨IsIdempotentElem.one, Subring.one_mem _⟩, by simp, by simp⟩
    | insert p T _ ih =>
      obtain ⟨C, hC, hC1, hCT⟩ := ih
      refine ⟨C * (1 - Eh p), hC.mul (hEh p).one_sub, ?_, fun q hq => ?_⟩
      · rw [show 1 - C * (1 - Eh p) = (1 - C) + C * Eh p by noncomm_ring]
        exact 𝓜.add_mem hC1 (𝓜.mul_mem_left _ _ (hEh𝓜 p))
      · rcases Finset.mem_insert.mp hq with rfl | hq
        · rw [mul_assoc, sub_mul, one_mul, (hEh q).idem, sub_self, mul_zero]
        · rw [mul_assoc, (hEh q).comm, ← mul_assoc, hCT q hq, zero_mul]
  obtain ⟨C, hC, hC1, hCT⟩ := hC (range n ×ˢ range n)
  have hCδ : ∀ i, C i * (f i * δ i) = 0 := by
    intro i
    have hfδ : f i * δ i = ∑ a ∈ range n, ∑ b ∈ range n,
        v i a * (w i a * δ i * v i b) * w i b := by
      rw [show f i * δ i = f i * δ i * f i by
        rw [mul_assoc, (hU i).f_comm (δ i), ← mul_assoc, (hU i).f_idem.eq]]
      rw [← (hU i).sum, sum_mul, sum_mul]
      refine sum_congr rfl fun a _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun b _ => ?_
      simp only [mul_assoc]
    rw [hfδ, mul_sum]
    refine sum_eq_zero fun a ha => ?_
    rw [mul_sum]
    refine sum_eq_zero fun b hb => ?_
    have hE := (hhat (a, b) i).2.2.2 a
    have hY2 := (hY (a, b) i).2.1
    dsimp only at hE hY2
    have hEv : Eh (a, b) i * (v i a * (w i a * δ i * v i b)) =
        v i a * (w i a * δ i * v i b) := by
      rw [← mul_assoc]
      change (∑ c ∈ range n, v i c * (w i a * δ i * v i b * Y (a, b) i) * w i c) * v i a *
        (w i a * δ i * v i b) = _
      rw [hE, mul_assoc, hY2]
    have h0 : C i * Eh (a, b) i = 0 := congrFun (hCT (a, b) (mem_product.mpr ⟨ha, hb⟩)) i
    rw [← hEv, ← mul_assoc, ← mul_assoc, h0, zero_mul, zero_mul]
  have hgood : Good (f * C) := by
    refine ⟨hfc.mul hC, s, fun i => ?_⟩
    simp only [Pi.mul_apply]
    have hxi : x i = δ i + s := by simp [hδdef]
    rw [← mul_assoc (f i) (f i), (hU i).f_idem.eq, hxi, mul_add,
      show f i * C i * δ i = C i * (f i * δ i) by
        rw [Subring.mem_center_iff.mp (hC i).2 (f i)]; simp only [mul_assoc],
      hCδ i, zero_add]
  apply h1𝓜
  rw [show (1 : L → S) = f * C + (1 - f) + f * (1 - C) by noncomm_ring]
  exact 𝓜.add_mem (𝓜.add_mem (hG𝓜 _ hgood) h1f) (𝓜.mul_mem_left _ _ hC1)

end Patch

section Assembly

open FPFPiRegular

/-- **A dense maximal orthogonal family of central matrix summands** (Zorn). -/
theorem exists_maximal_family {S : Type u} [Ring S] (hJ : Ring.jacobson S = ⊥) (h46 : P_46 S)
    {n : ℕ} (hn : ∀ x : S, IsNilpotent x → x ^ n = 0) :
    ∃ X : Set S, (∀ x ∈ X, IsMatrixCornerSummand x n) ∧
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y → x * y = 0) ∧ ∀ s : S, (∀ x ∈ X, x * s = 0) → s = 0 := by
  let F : Set (Set S) :=
    {X | (∀ x ∈ X, IsMatrixCornerSummand x n) ∧ ∀ x ∈ X, ∀ y ∈ X, x ≠ y → x * y = 0}
  obtain ⟨X, hX⟩ := zorn_subset F fun c hcF hc => ⟨⋃₀ c,
    ⟨fun x ⟨A, hA, hxA⟩ => (hcF hA).1 x hxA,
      fun x ⟨A, hA, hxA⟩ y ⟨B, hB, hyB⟩ hxy => by
        rcases hc.total hA hB with h | h
        · exact (hcF hB).2 x (h hxA) y hyB hxy
        · exact (hcF hA).2 x hxA y (h hyB) hxy⟩,
    fun A hA => Set.subset_sUnion_of_mem hA⟩
  refine ⟨X, hX.prop.1, hX.prop.2, fun s hs => ?_⟩
  by_contra hs0
  have hcen : ∀ x ∈ X, ∀ r : S, r * x = x * r := fun x hx =>
    Subring.mem_center_iff.mp (hX.prop.1 x hx).2.1
  let U : TwoSidedIdeal S := TwoSidedIdeal.mk' {y | ∀ x ∈ X, x * y = 0} (fun x _ => mul_zero x)
    (fun hy hz x hx => by rw [mul_add, hy x hx, hz x hx, add_zero])
    (fun hy x hx => by rw [mul_neg, hy x hx, neg_zero])
    (fun {r y} hy x hx => by rw [← mul_assoc, ← hcen x hx r, mul_assoc, hy x hx, mul_zero])
    (fun {y r} hy x hx => by rw [← mul_assoc, hy x hx, zero_mul])
  have hUmem : ∀ y, y ∈ U ↔ ∀ x ∈ X, x * y = 0 := fun y => TwoSidedIdeal.mem_mk' _ _ _ _ _ _ y
  have hU : U ≠ ⊥ := by
    intro h
    apply hs0
    have : s ∈ U := (hUmem s).mpr hs
    rw [h] at this
    exact (TwoSidedIdeal.mem_bot S).mp this
  obtain ⟨g, hgU, hg⟩ := exists_matrixCornerSummand_le hJ h46 hn hU
  have hgX : ∀ x ∈ X, x * g = 0 := (hUmem g).mp hgU
  have hgnot : g ∉ X := fun h => hg.2.2.1 (by rw [← hg.1.eq]; exact hgX g h)
  have hins : insert g X ∈ F := ⟨fun x hx => by
      rcases hx with rfl | hx
      · exact hg
      · exact hX.prop.1 x hx,
    fun x hx y hy hxy => by
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact absurd rfl hxy
      · rw [hcen y hy x]; exact hgX y hy
      · exact hgX x hx
      · exact hX.prop.2 x hx y hy hxy⟩
  exact hgnot (hX.2 hins (Set.subset_insert g X) (Set.mem_insert g X))

/-- **`S = P`** for a π-regular left FPF ring `R` whose Jacobson quotient `S = R ⧸ J(R)` has
bounded index `n`: there is an orthogonal family `fᵢ` of central matrix summands of `S` (sizes
`≤ n`, strongly regular corners) that is dense and maps `S` onto `∏ fᵢ S`. -/
theorem exists_family_surjective_of_bdd {R : Type u} [Ring R] (h79 : P_79.{u}.left R)
    (h46 : P_46 R) {n : ℕ} (hn : ∀ x : R ⧸ Ring.jacobson R, IsNilpotent x → x ^ n = 0) :
    ∃ (L : Type u) (f : L → R ⧸ Ring.jacobson R),
      (∀ i, IsMatrixCornerSummand (f i) n) ∧ (∀ i j, i ≠ j → f i * f j = 0) ∧
      (∀ s, (∀ i, f i * s = 0) → s = 0) ∧
      ∀ x : L → R ⧸ Ring.jacobson R, ∃ s, ∀ i, f i * s = f i * x i := by
  have h46S := FPFPiRegularNil.P_46_quotient h46
  obtain ⟨X, hX1, hX2, hX3⟩ := exists_maximal_family FPFPiRegularNil.jacobson_quotient_eq_bot
    h46S hn
  let f : X → R ⧸ Ring.jacobson R := Subtype.val
  have hf : ∀ i : X, IsMatrixCornerSummand (f i) n := fun i => hX1 i i.property
  have horth : ∀ i j : X, i ≠ j → f i * f j = 0 := fun i j hij =>
    hX2 i i.property j j.property fun h => hij (Subtype.ext h)
  refine ⟨X, f, hf, horth, fun s hs => hX3 s fun x hx => hs ⟨x, hx⟩, fun x => ?_⟩
  choose ε m v w hU using fun i => exists_unitData (hf i)
  exact exists_eq_of_denomIdentity h46S hU
    (denomIdentity_of_fpf h79 (FPFPiRegularNil.idempotentsLiftModJacobson h46) f
      (fun i => (hf i).1) (fun i => (hf i).2.1) horth) x

/-- **`S = P`** for a π-regular PI left FPF ring `R`, `S = R ⧸ J(R)`: there are a bound `n` on
the index of nilpotence of `S` and an orthogonal family `fᵢ` of central matrix summands of `S`
(sizes `≤ n`, strongly regular corners) that is dense and maps `S` onto `∏ fᵢ S`. -/
theorem exists_family_surjective {R : Type u} [Ring R] (h79 : P_79.{u}.left R) (h46 : P_46 R)
    (h51 : P_51 R) :
    ∃ (n : ℕ) (L : Type u) (f : L → R ⧸ Ring.jacobson R),
      (∀ x : R ⧸ Ring.jacobson R, IsNilpotent x → x ^ n = 0) ∧
      (∀ i, IsMatrixCornerSummand (f i) n) ∧ (∀ i j, i ≠ j → f i * f j = 0) ∧
      (∀ s, (∀ i, f i * s = 0) → s = 0) ∧
      ∀ x : L → R ⧸ Ring.jacobson R, ∃ s, ∀ i, f i * s = f i * x i := by
  obtain ⟨n, hn⟩ := FPFPiRegularNil.exists_pow_eq_zero_quotient h46 h51
  obtain ⟨L, f, h⟩ := exists_family_surjective_of_bdd h79 h46 hn
  exact ⟨n, L, f, hn, h⟩

end Assembly

end FPFPiRegularPatch

end DartLean
