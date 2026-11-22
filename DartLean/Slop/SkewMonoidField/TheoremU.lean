module

public import DartLean.Slop.SkewMonoidField.TheoremS
public import DartLean.Slop.RingTheorems.T_165

@[expose] public section

/-! # `F ∗ M` is left uniform

For every `M`-field `F` (no universality) and every pair of nonzero `a, b ∈ R = F ∗ M` there are
`x, y ∈ R` with `x a = y b ≠ 0`. Hence `R` is **left uniform** (`P_105.left`) and has finite left
uniform dimension (`P_85.left`, via `T_165`).

As for `ColourFamilies`, the monoid combinatorics (atoms, colourings, grids, rigidity (T)) is
abstracted into one class, `UniformFamilies M`, which records exactly what the two dimension counts
use:

* **Isolation.** For a nonempty finite `E ⊆ S₀` (the support of `a`) a finite `B ⊆ M`
  and `n₀ ∈ E` with: `b n = b' n₀` (`b, b' ∈ B`, `n ∈ E`) forces `n = n₀`, and
  `#{b n : b ∈ B, n ∈ E, n ≠ n₀} < #{b n₀ : b ∈ B}`. Then some `(Σ h_b b) a ≠ 0` is supported in
  the "grid" `D = B n₀` (`exists_mul_ne_zero_support_subset`).
* **Transport.** For grids `D_a, D_b` from isolating families of `E_a, E_b` and any
  `δ_a ∈ D_a`, `δ_b ∈ D_b`: finite `V, W_a, W_b ⊆ M` with `W_a D_a ∪ W_b D_b ⊆ V`, the
  triangularity `w d = w' δ_a ⟹ d = δ_a` (`w, w' ∈ W_a`, `d ∈ D_a`; same for `b`), and
  `#V < #(W_a δ_a) + #(W_b δ_b)`. Then two elements supported in `D_a, D_b` have a common nonzero
  left multiple (`exists_mul_eq_mul_of_transport`): the `w a'` (`w ∈ W_a`) span a space of
  dimension `≥ #(W_a δ_a)` inside `F^V`, and the same for `b'`.

In `M_ord⁺`, `B = {b^{G₁}_c : c ∈ [N₁]^T}`, `W_a = {w_{γ^ν}}`, `V = {σ_μ : μ ∈ [N′ + 2N₁]^d}` and the
final count is `(N′ + 2N₁)^d < 2 N′^d`. The case `a ∉ U` uses
`m a ∈ U` for any `m ∈ S₀` and left cancellation.
-/

open SkewMonoidAlgebra

namespace DartLean

namespace SkewMonoidField

section Monoid

variable {M : Type*} [Monoid M]

open Classical in
/-- `B` and `n₀ ∈ E` form an **isolating family** for the finite set `E`:
`b * n = b' * n₀` with `b, b' ∈ B`, `n ∈ E` forces `n = n₀`, and the monomials `b * n` with
`n ∈ E ∖ {n₀}` are fewer than the monomials `b * n₀`. -/
def IsIsolating (E B : Finset M) (n₀ : M) : Prop :=
  (∀ b ∈ B, ∀ b' ∈ B, ∀ n ∈ E, b * n = b' * n₀ → n = n₀) ∧
    ((B ×ˢ E.erase n₀).image fun p => p.1 * p.2).card < (B.image (· * n₀)).card

/-- `W` **transports** the grid `D` into `V`, triangularly at `δ`:
`W * D ⊆ V`, and `w * d = w' * δ` with `w, w' ∈ W`, `d ∈ D` forces `d = δ`. -/
def IsTransport (D : Finset M) (δ : M) (W V : Finset M) : Prop :=
  (∀ w ∈ W, ∀ d ∈ D, w * d ∈ V) ∧ (∀ w ∈ W, ∀ w' ∈ W, ∀ d ∈ D, w * d = w' * δ → d = δ)

open Classical in
/-- **Uniform families** (abstract hypotheses for left uniformity): for nonempty
finite `E_a, E_b ⊆ S₀` there are isolating families `(B_a, n_a)`, `(B_b, n_b)` such that for all
`δ_a ∈ B_a n_a`, `δ_b ∈ B_b n_b` there are finite `V, W_a, W_b` transporting the two grids
`B_a n_a`, `B_b n_b` into the common `V` (triangularly at `δ_a`, `δ_b`) with
`#V < #(W_a δ_a) + #(W_b δ_b)`. -/
class UniformFamilies (M : Type*) [Monoid M] : Prop where
  exists_families : ∀ Ea Eb : Finset M, Ea.Nonempty → Eb.Nonempty → (∀ n ∈ Ea, n ≠ 1) →
    (∀ n ∈ Eb, n ≠ 1) →
    ∃ (Ba Bb : Finset M) (na nb : M), na ∈ Ea ∧ nb ∈ Eb ∧ IsIsolating Ea Ba na ∧
      IsIsolating Eb Bb nb ∧
      ∀ δa ∈ Ba.image (· * na), ∀ δb ∈ Bb.image (· * nb), ∃ V Wa Wb : Finset M,
        IsTransport (Ba.image (· * na)) δa Wa V ∧ IsTransport (Bb.image (· * nb)) δb Wb V ∧
        V.card < (Wa.image (· * δa)).card + (Wb.image (· * δb)).card

end Monoid

variable {F : Type*} [Field F] {M : Type*} [Monoid M] [MulSemiringAction M F]

/-! ### Monomial calculus -/

omit [MulSemiringAction M F] in
theorem exists_mul_eq_of_mem_support_single_mul [MulSemiringAction M F] {b : M} {c : F}
    {x : SkewMonoidAlgebra F M} {p : M} (hp : p ∈ (single b c * x).support) :
    ∃ n ∈ x.support, b * n = p := by
  classical
  obtain ⟨u, hu, n, hn, rfl⟩ := Finset.mem_mul.mp (support_mul _ _ hp)
  rw [Finset.mem_singleton.mp (support_single_subset hu)]
  exact ⟨n, hn, rfl⟩

/-- `single b c * x = c • (single b 1 * x)`. -/
theorem single_mul_eq_smul (b : M) (c : F) (x : SkewMonoidAlgebra F M) :
    single b c * x = c • (single b 1 * x) := by
  rw [single_eq_smul_single_one, smul_mul_assoc]

/-- Off `V`, a transported element has zero coefficients. -/
theorem coeff_single_mul_eq_zero_of_notMem {D V : Finset M} {w : M} (hw : ∀ d ∈ D, w * d ∈ V)
    {x : SkewMonoidAlgebra F M} (hx : x.support ⊆ D) (c : F) {p : M} (hp : p ∉ V) :
    (single w c * x).coeff p = 0 := by
  by_contra h
  obtain ⟨n, hn, rfl⟩ := exists_mul_eq_of_mem_support_single_mul (mem_support_iff.mpr h)
  exact hp (hw n (hx hn))

/-- Triangularity: the coefficient of `w x` at `w' δ`. -/
theorem coeff_single_mul_of_triangular [DecidableEq M] {D W : Finset M} {δ : M}
    (htr : ∀ w ∈ W, ∀ w' ∈ W, ∀ d ∈ D, w * d = w' * δ → d = δ)
    {x : SkewMonoidAlgebra F M} (hx : x.support ⊆ D) {w w' : M} (hw : w ∈ W) (hw' : w' ∈ W)
    (c : F) :
    (single w c * x).coeff (w' * δ) = if w * δ = w' * δ then c * w • x.coeff δ else 0 := by
  rw [coeff_single_mul_eq_sum]
  by_cases hδ : δ ∈ x.support
  · rw [Finset.sum_eq_single δ]
    · intro n hn hne
      exact ite_eq_right_iff.mpr fun h => absurd (htr w hw w' hw' n (hx hn) h) hne
    · intro h; exact absurd hδ h
  · rw [Finset.sum_eq_zero, notMem_support_iff.mp hδ, smul_zero, mul_zero, ite_self]
    intro n hn
    exact ite_eq_right_iff.mpr fun h => absurd (htr w hw w' hw' n (hx hn) h ▸ hn) hδ

/-- For `w : Q → W` with `w q * δ = q`, the coefficient of `Σ_q λ_q w_q x` at `q₀` is
`λ_{q₀} · w_{q₀}(x_δ)`. -/
theorem coeff_sum_single_mul_of_triangular {D W : Finset M} {δ : M}
    (htr : ∀ w ∈ W, ∀ w' ∈ W, ∀ d ∈ D, w * d = w' * δ → d = δ)
    {x : SkewMonoidAlgebra F M} (hx : x.support ⊆ D) {Q : Finset M} (w : Q → M)
    (hw : ∀ q, w q ∈ W) (hwq : ∀ q, w q * δ = q.val) (l : Q → F) (q₀ : Q) :
    (∑ q : Q, single (w q) (l q) * x).coeff q₀.val = l q₀ * w q₀ • x.coeff δ := by
  classical
  rw [coeff_finset_sum, ← hwq q₀]
  simp_rw [coeff_single_mul_of_triangular htr hx (hw _) (hw q₀), hwq]
  simp only [Subtype.coe_inj, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-! ### Step 2: isolation -/

open Classical in
/-- **Isolation**: for an isolating family `(B, n₀)` of `supp a`, some
`y a ≠ 0` is supported in the grid `B n₀`. The unknowns `h_δ` (one `b_δ ∈ B` per `δ = b_δ n₀`)
must kill the coefficients at the `#{b n : n ≠ n₀} < #{b n₀}` other monomials. -/
theorem exists_mul_ne_zero_support_subset {a : SkewMonoidAlgebra F M} {B : Finset M} {n₀ : M}
    (hn₀ : n₀ ∈ a.support) (hiso : IsIsolating a.support B n₀) :
    ∃ y : SkewMonoidAlgebra F M, y * a ≠ 0 ∧ (y * a).support ⊆ B.image (· * n₀) := by
  classical
  obtain ⟨hdist, hcard⟩ := hiso
  set D := B.image (· * n₀) with hD
  set P := (B ×ˢ a.support.erase n₀).image (fun p => p.1 * p.2) with hP
  have hs : ∀ δ : D, ∃ b ∈ B, b * n₀ = δ.val := fun δ => Finset.mem_image.mp δ.property
  choose s hsB hsδ using hs
  let K : Matrix P D F := fun p δ => (single (s δ) 1 * a).coeff p.val
  have hker : LinearMap.ker (Matrix.mulVecLin K) ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe, Fintype.card_coe]
    convert hcard
  obtain ⟨h, hhker, hh0⟩ := (Submodule.ne_bot_iff _).mp hker
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hhker
  set y : SkewMonoidAlgebra F M := ∑ δ : D, single (s δ) (h δ) with hy
  have hexp : y * a = ∑ δ : D, h δ • (single (s δ) 1 * a) := by
    rw [hy, Finset.sum_mul]
    exact Finset.sum_congr rfl fun δ _ => single_mul_eq_smul _ _ _
  refine ⟨y, ?_, ?_⟩
  · obtain ⟨δ₀, hδ₀⟩ : ∃ δ₀, h δ₀ ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hh0 (funext hcon)
    intro hya
    have hc := congrArg (fun z => z.coeff δ₀.val) hya
    simp only [coeff_zero, Finsupp.coe_zero, Pi.zero_apply, hy, Finset.sum_mul,
      coeff_finset_sum] at hc
    rw [Finset.sum_eq_single δ₀] at hc
    · rw [coeff_single_mul_eq_sum, Finset.sum_eq_single n₀] at hc
      · simp only [hsδ δ₀, ↓reduceIte] at hc
        exact mul_ne_zero hδ₀ (smul_ne_zero' _ (mem_support_iff.mp hn₀)) hc
      · intro n hn hne
        refine ite_eq_right_iff.mpr fun h' => absurd ?_ hne
        exact (hdist _ (hsB δ₀) _ (hsB δ₀) n hn (h'.trans (hsδ δ₀).symm))
      · intro h'; exact absurd hn₀ h'
    · intro δ _ hne
      rw [coeff_single_mul_eq_sum]
      refine Finset.sum_eq_zero fun n hn => ite_eq_right_iff.mpr fun h' => absurd ?_ hne
      have hn' : n = n₀ := hdist _ (hsB δ) _ (hsB δ₀) n hn (h'.trans (hsδ δ₀).symm)
      subst hn'
      exact Subtype.ext ((hsδ δ).symm.trans h')
    · intro h'; exact absurd (Finset.mem_univ δ₀) h'
  · intro p hp
    by_contra hpD
    apply mem_support_iff.mp hp
    rw [hexp, coeff_finset_sum]
    simp only [coeff_smul, Finsupp.smul_apply, smul_eq_mul]
    by_cases hpP : p ∈ P
    · have := congrFun hhker ⟨p, hpP⟩
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, K] at this
      rw [← this]
      exact Finset.sum_congr rfl fun δ _ => mul_comm _ _
    · refine Finset.sum_eq_zero fun δ _ => ?_
      rw [notMem_support_iff.mp, mul_zero]
      intro hmem
      obtain ⟨n, hn, rfl⟩ := exists_mul_eq_of_mem_support_single_mul hmem
      by_cases hnn : n = n₀
      · subst hnn
        exact hpD (Finset.mem_image.mpr ⟨s δ, hsB δ, rfl⟩)
      · exact hpP (Finset.mem_image.mpr
          ⟨(s δ, n), Finset.mem_product.mpr ⟨hsB δ, Finset.mem_erase.mpr ⟨hnn, hn⟩⟩, rfl⟩)

/-! ### Steps 3–4: common multiples of grid elements -/

open Classical in
/-- **Common left multiple**: if `a, b` are supported in grids `D_a, D_b`
which `W_a, W_b` transport into a common `V`, triangularly at `δ_a ∈ supp a`, `δ_b ∈ supp b`,
and `#V < #(W_a δ_a) + #(W_b δ_b)`, then `x a = y b ≠ 0` for some `x, y`. -/
theorem exists_mul_eq_mul_of_transport {Da Db V Wa Wb : Finset M} {δa δb : M}
    {a b : SkewMonoidAlgebra F M} (ha : a.support ⊆ Da) (hb : b.support ⊆ Db)
    (hδa : δa ∈ a.support) (hδb : δb ∈ b.support)
    (hta : IsTransport Da δa Wa V) (htb : IsTransport Db δb Wb V)
    (hcard : V.card < (Wa.image (· * δa)).card + (Wb.image (· * δb)).card) :
    ∃ x y : SkewMonoidAlgebra F M, x * a = y * b ∧ x * a ≠ 0 := by
  classical
  set Qa := Wa.image (· * δa) with hQa
  set Qb := Wb.image (· * δb) with hQb
  have hsa : ∀ q : Qa, ∃ w ∈ Wa, w * δa = q.val := fun q => Finset.mem_image.mp q.property
  have hsb : ∀ q : Qb, ∃ w ∈ Wb, w * δb = q.val := fun q => Finset.mem_image.mp q.property
  choose wa hwa hwaq using hsa
  choose wb hwb hwbq using hsb
  let K : Matrix V (Qa ⊕ Qb) F := fun v j =>
    Sum.elim (fun q => (single (wa q) 1 * a).coeff v.val)
      (fun q => -(single (wb q) 1 * b).coeff v.val) j
  have hker : LinearMap.ker (Matrix.mulVecLin K) ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, Fintype.card_coe]
    exact hcard
  obtain ⟨h, hhker, hh0⟩ := (Submodule.ne_bot_iff _).mp hker
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hhker
  set x : SkewMonoidAlgebra F M := ∑ q : Qa, single (wa q) (h (Sum.inl q)) with hx
  set y : SkewMonoidAlgebra F M := ∑ q : Qb, single (wb q) (h (Sum.inr q)) with hy
  have hxa : x * a = ∑ q : Qa, single (wa q) (h (Sum.inl q)) * a := by rw [hx, Finset.sum_mul]
  have hyb : y * b = ∑ q : Qb, single (wb q) (h (Sum.inr q)) * b := by rw [hy, Finset.sum_mul]
  have heq : x * a = y * b := by
    ext p
    rw [hxa, hyb, coeff_finset_sum, coeff_finset_sum]
    by_cases hpV : p ∈ V
    · have := congrFun hhker ⟨p, hpV⟩
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, K, Fintype.sum_sum_type,
        Sum.elim_inl, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib] at this
      simp only [single_mul_eq_smul _ (h _), coeff_smul, Finsupp.smul_apply, smul_eq_mul]
      rw [← sub_eq_zero, ← this]
      simp only [sub_eq_add_neg, mul_comm]
    · rw [Finset.sum_eq_zero fun q _ => coeff_single_mul_eq_zero_of_notMem
          (hta.1 _ (hwa q)) ha _ hpV,
        Finset.sum_eq_zero fun q _ => coeff_single_mul_eq_zero_of_notMem
          (htb.1 _ (hwb q)) hb _ hpV]
  refine ⟨x, y, heq, ?_⟩
  obtain ⟨j, hj⟩ : ∃ j, h j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hh0 (funext hcon)
  rcases j with q₀ | q₀
  · intro h0
    have := congrArg (fun z => z.coeff q₀.val) h0
    simp only [hxa, coeff_sum_single_mul_of_triangular hta.2 ha wa hwa hwaq, coeff_zero,
      Finsupp.coe_zero, Pi.zero_apply] at this
    exact mul_ne_zero hj (smul_ne_zero' _ (mem_support_iff.mp hδa)) this
  · intro h0
    rw [heq] at h0
    have := congrArg (fun z => z.coeff q₀.val) h0
    simp only [hyb, coeff_sum_single_mul_of_triangular htb.2 hb wb hwb hwbq, coeff_zero,
      Finsupp.coe_zero, Pi.zero_apply] at this
    exact mul_ne_zero hj (smul_ne_zero' _ (mem_support_iff.mp hδb)) this

/-! ### Left uniformity -/

/-- Step 0: a nonzero `a` has a nonzero left multiple in `U`. -/
theorem exists_mul_mem_U_ne_zero [S0Ideal M] [CommonLeftIdentity M] [IsLeftCancelMul M]
    {a : SkewMonoidAlgebra F M} (ha : a ≠ 0) :
    ∃ z : SkewMonoidAlgebra F M, z * a ∈ U F M ∧ z * a ≠ 0 := by
  by_cases haU : a ∈ U F M
  · exact ⟨1, by rwa [one_mul], by rwa [one_mul]⟩
  · obtain ⟨m, hm⟩ := exists_ne_one (M := M)
    exact ⟨single m 1, (U F M).mul_mem_right _ _ (single_mem_U hm 1),
      fun h => ha (eq_zero_of_single_mul_eq_zero one_ne_zero h)⟩

/-- Any two nonzero elements of `F ∗ M` have
a common nonzero left multiple, for every `M`-field `F`. -/
theorem exists_mul_eq_mul_ne_zero [S0Ideal M] [CommonLeftIdentity M] [IsLeftCancelMul M]
    [UniformFamilies M] {a b : SkewMonoidAlgebra F M} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ x y : SkewMonoidAlgebra F M, x * a = y * b ∧ x * a ≠ 0 := by
  obtain ⟨za, hzaU, hza0⟩ := exists_mul_mem_U_ne_zero ha
  obtain ⟨zb, hzbU, hzb0⟩ := exists_mul_mem_U_ne_zero hb
  set a₁ := za * a
  set b₁ := zb * b
  have hne : ∀ {c : SkewMonoidAlgebra F M}, c ≠ 0 → c.support.Nonempty := fun hc => by
    rw [← Finset.ne_empty_iff_nonempty, Ne, support_eq_empty]; exact hc
  obtain ⟨Ba, Bb, na, nb, hna, hnb, hisoa, hisob, htr⟩ :=
    UniformFamilies.exists_families a₁.support b₁.support (hne hza0) (hne hzb0)
      (mem_U_iff_support.mp hzaU) (mem_U_iff_support.mp hzbU)
  obtain ⟨ya, hya0, hyaD⟩ := exists_mul_ne_zero_support_subset (F := F) hna hisoa
  obtain ⟨yb, hyb0, hybD⟩ := exists_mul_ne_zero_support_subset (F := F) hnb hisob
  obtain ⟨δa, hδa⟩ := hne hya0
  obtain ⟨δb, hδb⟩ := hne hyb0
  obtain ⟨V, Wa, Wb, hta, htb, hcard⟩ := htr δa (hyaD hδa) δb (hybD hδb)
  obtain ⟨x, y, hxy, hx0⟩ := exists_mul_eq_mul_of_transport hyaD hybD hδa hδb hta htb hcard
  refine ⟨x * ya * za, y * yb * zb, ?_, ?_⟩
  · simp only [mul_assoc] at hxy ⊢
    exact hxy
  · simpa only [mul_assoc] using hx0

/-- **`F ∗ M` is left uniform** (`P_105.left`), for every `M`-field `F`. -/
theorem P_105_left [S0Ideal M] [CommonLeftIdentity M] [IsLeftCancelMul M] [UniformFamilies M] :
    P_105.left (SkewMonoidAlgebra F M) := by
  refine ⟨inferInstance, fun I J hI hJ => ?_⟩
  obtain ⟨a, haI, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  obtain ⟨b, hbJ, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
  obtain ⟨x, y, hxy, hx0⟩ := exists_mul_eq_mul_ne_zero ha0 hb0
  intro h
  have hmem : x * a ∈ I ⊓ J :=
    ⟨I.mul_mem_left x haI, hxy ▸ J.mul_mem_left y hbJ⟩
  rw [h] at hmem
  exact hx0 ((Submodule.mem_bot _).mp hmem)

/-- **`F ∗ M` has finite left uniform dimension** (`P_85.left`), from `P_105.left` by `T_165`. -/
theorem P_85_left [S0Ideal M] [CommonLeftIdentity M] [IsLeftCancelMul M] [UniformFamilies M] :
    P_85.left (SkewMonoidAlgebra F M) :=
  T_165 P_105_left

end SkewMonoidField

end DartLean
