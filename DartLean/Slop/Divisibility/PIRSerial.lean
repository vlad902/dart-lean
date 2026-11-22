module

public import DartLean.Slop.QuasiFrobenius.UtumiArtinianQF
public import DartLean.Slop.QuasiFrobenius.PFRing
public import DartLean.Slop.Distributive.AzumayaExchange
public import DartLean.Slop.RingProperties.P_77.Def
public import Mathlib.RingTheory.Length

@[expose] public section

universe u

open MulOpposite

namespace DartLean

/-! # Artinian principal ideal rings are serial (Köthe–Asano), one-sided

The classical statement (Köthe 1935, Asano 1939/49; C. Faith, *Algebra II*, remark after
Def. 25.1.12, p. 227) is that a two-sided Artinian, two-sided principal ideal ring is serial.  The
proof here is one-sided and avoids the Asano primary decomposition and matrix units entirely:

**A left Artinian left principal ideal ring is left serial** (`P_77_left_of_isPrincipalIdealRing`).

Write `J = J(R)` and, for `x ∈ R`, `L x = {r | r x ∈ J x}` (`topKer`), so `R ⧸ L x ≅ Rx / Jx` is
the *top* of the cyclic module `Rx`.  Let `e` be an idempotent whose top `Re/Je` is simple.

* **Length count** (`length_topKer_le_one`).  For a left ideal `P ≤ Re`, the left ideal
  `P ⊕ R(1-e)` is principal, `= R t`.  Then `p = t e` generates `P`, `q = t (1 - e)` generates
  `R(1-e)`, and `L p ⊔ L q = ⊤` (Chinese remainder: `p = r t` gives `r p = p`, `r q = 0`).  So
  `R/J ↠ R/L p × R/L q`, while `R/J ≅ R/L e × R/L (1-e)` and `R/L q ↠ R/L (1-e)`.  Comparing
  (finite) lengths, `length (R/L p) ≤ length (R/L e) = 1`: **every submodule of `Re` has a simple
  (or zero) top**.
* **Chain** (`chain_of_le_span`).  For `N, N' ≤ Re` write `N ⊔ N' = R p` with `p` as above.  Since
  `L p` is maximal (or `⊤`), one of the generators of `N`, `N'` maps onto the top of `R p`, and the
  elementwise Nakayama step (`1 - j` is a unit for `j ∈ J`) gives `R p ≤ N` or `R p ≤ N'`.
* A complete orthogonal family of idempotents with simple tops exists in any semiprimary ring
  (`DartLean.exists_completeOrthogonalIdempotents_isMaximal_topKernel`), whence the
  serial decomposition `R = ⨁ R eᵢ`.  (Any complete orthogonal family with simple tops will do,
  and it already forces `R/J` to have finite length: `length_ne_top_of_completeOrthogonalIdempotents`;
  so semiperfect suffices, see `T_100836`.)

**Blocks** (`mul_eq_zero_of_forall_mul_mem_jacobson`): in a left Artinian left PIR, for idempotents
`e, f`, `f R e ⊆ J` forces `f R e = 0` (`BlockCond`, a cancellation count in `R/J`,
`mul_one_sub_eq_zero`).  Consequently two local idempotents are either orthogonal blocks or
isomorphic (`dichotomy`).

**Serial + block condition ⟹ QF** (`P_19_of_serial`, Faith *Algebra II* 25.4.6B): uniseriality
transports to every local idempotent (`lchain_of_P_77`); the local corners have equal left and right
socles (`mul_corner_eq_zero`); `r(J) ∩ eR ⊆ l(J)` (`mul_jacobson_eq_zero_of_jacobson_mul`); hence the
elementwise Dieudonné condition `EQCond` on both sides, which feeds the annihilator-length engine
(`rAnn_wcovBy'`/`lAnn_wcovBy'`, copied from `UtumiQF` with `exists_eq_mul` abstracted,
`P_19_of_eqCond`).  Conversely a left dual ring that is a right Artinian right PIR is left serial
(`P_77_left_of_dual`).
-/

namespace PIRSerial

variable {R : Type u} [Ring R]

/-! ### Tops of cyclic left ideals -/

/-- `topKer x = {r | r x ∈ J x}`: `R ⧸ topKer x` is the top `Rx / Jx` of the cyclic module `Rx`. -/
def topKer (x : R) : Ideal R where
  carrier := {r | ∃ j ∈ Ring.jacobson R, r * x = j * x}
  add_mem' := by
    rintro a b ⟨j, hj, hja⟩ ⟨k, hk, hkb⟩
    exact ⟨j + k, add_mem hj hk, by rw [add_mul, add_mul, hja, hkb]⟩
  zero_mem' := ⟨0, zero_mem _, by simp⟩
  smul_mem' := by
    rintro c a ⟨j, hj, hja⟩
    exact ⟨c * j, (Ring.jacobson R).mul_mem_left c hj, by
      rw [smul_eq_mul, mul_assoc, hja, mul_assoc]⟩

theorem mem_topKer {x r : R} : r ∈ topKer x ↔ ∃ j ∈ Ring.jacobson R, r * x = j * x := Iff.rfl

theorem jacobson_le_topKer (x : R) : Ring.jacobson R ≤ topKer x := fun r hr => ⟨r, hr, rfl⟩

theorem mem_topKer_of_mul_eq_zero {x r : R} (h : r * x = 0) : r ∈ topKer x :=
  ⟨0, zero_mem _, by rw [h, zero_mul]⟩

/-- If `1 ∈ topKer x` then `x = 0` (elementwise Nakayama). -/
theorem eq_zero_of_one_mem_topKer {x : R} (h : (1 : R) ∈ topKer x) : x = 0 := by
  obtain ⟨j, hj, hjx⟩ := h
  refine (DartLean.isUnit_one_sub_of_mem_jacobson hj).mul_right_eq_zero.mp ?_
  rw [sub_mul, one_mul, ← hjx, one_mul, sub_self]

/-- For an idempotent `e`, `topKer e` is the left ideal `{r | r e ∈ J}` (`topKernel R e`). -/
theorem topKer_eq_topKernel {e : R} (he : IsIdempotentElem e) : topKer e = topKernel R e := by
  ext r
  rw [mem_topKer, mem_topKernel]
  constructor
  · rintro ⟨j, hj, hje⟩
    rw [hje]; exact (Ring.jacobson R).mul_mem_right e hj
  · intro h
    exact ⟨r * e, h, by rw [mul_assoc, he.eq]⟩

/-! ### Length bookkeeping -/

/-- The diagonal map `R ⧸ J → R ⧸ A × R ⧸ B` for left ideals `A, B ⊇ J`. -/
noncomputable def diag (A B : Ideal R) (hA : Ring.jacobson R ≤ A) (hB : Ring.jacobson R ≤ B) :
    (R ⧸ Ring.jacobson R) →ₗ[R] (R ⧸ A) × (R ⧸ B) :=
  (Ring.jacobson R).liftQ (LinearMap.prod A.mkQ B.mkQ) (by
    intro x hx
    simp [hA hx, hB hx])

theorem diag_mk (A B : Ideal R) (hA : Ring.jacobson R ≤ A) (hB : Ring.jacobson R ≤ B) (r : R) :
    diag A B hA hB (Submodule.Quotient.mk r) = (Submodule.Quotient.mk r, Submodule.Quotient.mk r) :=
  rfl

/-- Chinese remainder: if `A ⊔ B = ⊤` the diagonal map is onto. -/
theorem diag_surjective {A B : Ideal R} (hA : Ring.jacobson R ≤ A) (hB : Ring.jacobson R ≤ B)
    (hAB : A ⊔ B = ⊤) : Function.Surjective (diag A B hA hB) := by
  rintro ⟨a, b⟩
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective A a
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective B b
  have h1 : (1 : R) ∈ A ⊔ B := hAB ▸ Submodule.mem_top
  obtain ⟨α, hα, β, hβ, hαβ⟩ := Submodule.mem_sup.mp h1
  refine ⟨Submodule.Quotient.mk (a * β + b * α), ?_⟩
  rw [diag_mk, Prod.mk.injEq, Submodule.Quotient.eq, Submodule.Quotient.eq]
  constructor
  · have : a * β + b * α - a = (b - a) * α := by
      have h : a * α = a - a * β := by rw [eq_sub_iff_add_eq, ← mul_add, hαβ, mul_one]
      rw [sub_mul, h]; abel
    rw [this]; exact A.mul_mem_left _ hα
  · have : a * β + b * α - b = (a - b) * β := by
      have h : b * β = b - b * α := by rw [eq_sub_iff_add_eq, ← mul_add, add_comm, hαβ, mul_one]
      rw [sub_mul, h]; abel
    rw [this]; exact B.mul_mem_left _ hβ

theorem diag_injective {A B : Ideal R} (hA : Ring.jacobson R ≤ A) (hB : Ring.jacobson R ≤ B)
    (hAB : A ⊓ B ≤ Ring.jacobson R) : Function.Injective (diag A B hA hB) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro x hx
  obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [LinearMap.mem_ker, diag_mk, Prod.mk_eq_zero, Submodule.Quotient.mk_eq_zero,
    Submodule.Quotient.mk_eq_zero] at hx
  rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
  exact hAB ⟨hx.1, hx.2⟩

theorem length_add_le {A B : Ideal R} (hA : Ring.jacobson R ≤ A) (hB : Ring.jacobson R ≤ B)
    (hAB : A ⊔ B = ⊤) :
    Module.length R (R ⧸ A) + Module.length R (R ⧸ B) ≤ Module.length R (R ⧸ Ring.jacobson R) := by
  rw [← Module.length_prod]
  exact Module.length_le_of_surjective _ (diag_surjective hA hB hAB)

theorem length_le_add {A B : Ideal R} (hA : Ring.jacobson R ≤ A) (hB : Ring.jacobson R ≤ B)
    (hAB : A ⊓ B ≤ Ring.jacobson R) :
    Module.length R (R ⧸ Ring.jacobson R) ≤ Module.length R (R ⧸ A) + Module.length R (R ⧸ B) := by
  rw [← Module.length_prod]
  exact Module.length_le_of_injective _ (diag_injective hA hB hAB)

/-- If `R q = R y` in the weak form `q y = q`... concretely: if `q = q y` and `y = s q`, then the
top of `R y` is a quotient of the top of `R q`. -/
theorem length_le_of_mul {q y s : R} (hqy : q * y = q) (hsq : s * q = y) :
    Module.length R (R ⧸ topKer y) ≤ Module.length R (R ⧸ topKer q) := by
  let g : R →ₗ[R] R ⧸ topKer y := (topKer y).mkQ ∘ₗ LinearMap.toSpanSingleton R R q
  have hg : ∀ r, g r = Submodule.Quotient.mk (r * q) := fun r => rfl
  let g' : (R ⧸ topKer q) →ₗ[R] R ⧸ topKer y := (topKer q).liftQ g (by
    intro r hr
    obtain ⟨j, hj, hjr⟩ := hr
    rw [LinearMap.mem_ker, hg, Submodule.Quotient.mk_eq_zero]
    exact ⟨j * q, (Ring.jacobson R).mul_mem_right q hj, by
      rw [mul_assoc, hqy, hjr, mul_assoc, hqy]⟩)
  refine Module.length_le_of_surjective g' ?_
  intro z
  obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  refine ⟨Submodule.Quotient.mk (r * s), ?_⟩
  change g (r * s) = _
  rw [hg, Submodule.Quotient.eq]
  refine mem_topKer_of_mul_eq_zero ?_
  rw [sub_mul, mul_assoc (r * s), hqy, mul_assoc, hsq, sub_self]

/-! ### The length count -/

section Core

theorem topKer_inf_le (e : R) :
    topKer e ⊓ topKer (1 - e) ≤ Ring.jacobson R := by
  rintro r ⟨⟨j, hj, hje⟩, ⟨k, hk, hke⟩⟩
  have : r = j * e + k * (1 - e) := by
    rw [← hje, ← hke, mul_sub, mul_one, add_sub_cancel]
  rw [this]
  exact add_mem ((Ring.jacobson R).mul_mem_right _ hj) ((Ring.jacobson R).mul_mem_right _ hk)

theorem topKer_sup_eq_top {e : R} (he : IsIdempotentElem e) :
    topKer e ⊔ topKer (1 - e) = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  have h1 : (1 - e) ∈ topKer e := mem_topKer_of_mul_eq_zero (by rw [sub_mul, one_mul, he.eq, sub_self])
  have h2 : e ∈ topKer (1 - e) := mem_topKer_of_mul_eq_zero (by rw [mul_sub, mul_one, he.eq, sub_self])
  simpa using add_mem (Submodule.mem_sup_left h1) (Submodule.mem_sup_right h2)

theorem eq_top_or_isMaximal_of_length_le_one {I : Ideal R}
    (h : Module.length R (R ⧸ I) ≤ 1) : I = ⊤ ∨ I.IsMaximal := by
  rcases (show Module.length R (R ⧸ I) = 0 ∨ Module.length R (R ⧸ I) = 1 by
    rcases h.lt_or_eq with h' | h'
    · left; exact Order.lt_one_iff.mp h'
    · right; exact h') with h0 | h1
  · left
    rw [Module.length_eq_zero_iff] at h0
    exact Submodule.Quotient.subsingleton_iff.mp h0
  · right
    rw [Module.length_eq_one_iff] at h1
    exact Ideal.isMaximal_def.mpr (isSimpleModule_iff_isCoatom.mp h1)

/-- `R/J` has finite length as soon as `1` is a sum of orthogonal idempotents with simple tops:
`R/J ↪ ∏ᵢ R/topKernel eᵢ`, `r ↦ (r)ᵢ`. -/
theorem length_ne_top_of_completeOrthogonalIdempotents {n : ℕ} {e : Fin n → R}
    (hcomp : CompleteOrthogonalIdempotents e) (hmax : ∀ i, (topKernel R (e i)).IsMaximal) :
    Module.length R (R ⧸ Ring.jacobson R) ≠ ⊤ := by
  let φ : (R ⧸ Ring.jacobson R) →ₗ[R] (∀ i, R ⧸ topKernel R (e i)) :=
    (Ring.jacobson R).liftQ (LinearMap.pi fun i => (topKernel R (e i)).mkQ) (by
      intro x hx
      simp only [LinearMap.mem_ker]
      funext i
      simp only [LinearMap.pi_apply, Submodule.mkQ_apply, Pi.zero_apply,
        Submodule.Quotient.mk_eq_zero, mem_topKernel]
      exact (Ring.jacobson R).mul_mem_right _ hx)
  have hφ : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have h : ∀ i, r * e i ∈ Ring.jacobson R := fun i => by
      have := congrFun (LinearMap.mem_ker.mp hx) i
      change (Submodule.Quotient.mk r : R ⧸ topKernel R (e i)) = 0 at this
      exact mem_topKernel.mp ((Submodule.Quotient.mk_eq_zero _).mp this)
    rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
    have : r = ∑ i, r * e i := by rw [← Finset.mul_sum, hcomp.complete, mul_one]
    rw [this]
    exact Submodule.sum_mem _ fun i _ => h i
  refine ne_top_of_le_ne_top ?_ (Module.length_le_of_injective φ hφ)
  rw [Module.length_pi_of_fintype]
  have h1 : ∀ i, Module.length R (R ⧸ topKernel R (e i)) = 1 := fun i => by
    have : IsSimpleModule R (R ⧸ topKernel R (e i)) :=
      isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp (hmax i))
    exact Module.length_eq_one R _
  simp [h1]

variable [IsPrincipalIdealRing R] (hfin : Module.length R (R ⧸ Ring.jacobson R) ≠ ⊤)
include hfin

/-- **Good generators.**  If `e` is an idempotent with simple top `Re/Je`, every left ideal
`P ≤ Re` has a generator `p` whose top `R/L p` is simple or zero. -/
theorem exists_span_eq_topKer {e : R} (he : IsIdempotentElem e) (hmax : (topKernel R e).IsMaximal)
    {P : Ideal R} (hP : P ≤ Ideal.span {e}) :
    ∃ p, P = Ideal.span {p} ∧ (topKer p = ⊤ ∨ (topKer p).IsMaximal) := by
  obtain ⟨t, ht⟩ := (IsPrincipalIdealRing.principal (P ⊔ Ideal.span {1 - e})).principal
  have hT : ∀ x, x ∈ P ⊔ Ideal.span {1 - e} ↔ ∃ a, a * t = x := fun x => by
    rw [ht]; exact Ideal.mem_span_singleton'
  have hmulP : ∀ x ∈ P, x * e = x := fun x hx =>
    (TauCeti.mem_span_singleton_iff_mul_eq_self he).mp (hP hx)
  set p := t * e with hpdef
  set q := t * (1 - e) with hqdef
  have htmem : t ∈ P ⊔ Ideal.span {1 - e} := (hT t).mpr ⟨1, one_mul t⟩
  obtain ⟨m, hm, c', hc', hmc⟩ := Submodule.mem_sup.mp htmem
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hc'
  have hpm : p = m := by
    rw [hpdef, ← hmc, add_mul, hmulP m hm, mul_assoc, sub_mul, one_mul, he.eq, sub_self, mul_zero,
      add_zero]
  have hPp : P = Ideal.span {p} := by
    refine le_antisymm (fun x hx => ?_) ?_
    · obtain ⟨a, hat⟩ := (hT x).mp (Submodule.mem_sup_left hx)
      exact Ideal.mem_span_singleton'.mpr ⟨a, by rw [hpdef, ← mul_assoc, hat, hmulP x hx]⟩
    · rw [Ideal.span_le, Set.singleton_subset_iff, hpm]; exact hm
  refine ⟨p, hPp, eq_top_or_isMaximal_of_length_le_one ?_⟩
  -- the Chinese-remainder element
  obtain ⟨r, hr⟩ := (hT p).mp (Submodule.mem_sup_left (hpm ▸ hm))
  have hrp : r * p = p := by
    rw [hpdef, ← mul_assoc, hr, hpdef, mul_assoc, he.eq]
  have hrq : r * q = 0 := by
    rw [hqdef, ← mul_assoc, hr, hpdef, mul_assoc, mul_sub, mul_one, he.eq, sub_self, mul_zero]
  obtain ⟨s, hs⟩ := (hT (1 - e)).mp (Submodule.mem_sup_right (Ideal.subset_span rfl))
  have he' : IsIdempotentElem (1 - e) := he.one_sub
  have hsq : s * q = 1 - e := by rw [hqdef, ← mul_assoc, hs, he'.eq]
  have hqe : q * (1 - e) = q := by rw [hqdef, mul_assoc, he'.eq]
  have hsup : topKer p ⊔ topKer q = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    have h1 : 1 - r ∈ topKer p := mem_topKer_of_mul_eq_zero (by rw [sub_mul, one_mul, hrp, sub_self])
    have h2 : r ∈ topKer q := mem_topKer_of_mul_eq_zero hrq
    simpa using add_mem (Submodule.mem_sup_left h1) (Submodule.mem_sup_right h2)
  have h1 := length_add_le (jacobson_le_topKer p) (jacobson_le_topKer q) hsup
  have h2 := length_le_add (jacobson_le_topKer e) (jacobson_le_topKer (1 - e)) (topKer_inf_le e)
  have h3 : Module.length R (R ⧸ topKer e) = 1 := by
    rw [topKer_eq_topKernel he]
    have : IsSimpleModule R (R ⧸ topKernel R e) :=
      isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp hmax)
    exact Module.length_eq_one R _
  have h4 := length_le_of_mul hqe hsq
  have hqfin : Module.length R (R ⧸ topKer q) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (le_trans le_add_self h1)
  rw [h3] at h2
  have : Module.length R (R ⧸ topKer p) + Module.length R (R ⧸ topKer q) ≤
      1 + Module.length R (R ⧸ topKer q) :=
    h1.trans (h2.trans (by gcongr))
  exact (WithTop.add_le_add_iff_right hqfin).mp this

/-- **Submodules of `Re` form a chain** when `e` has a simple top (left PIR, left Artinian). -/
theorem chain_of_le_span {e : R} (he : IsIdempotentElem e) (hmax : (topKernel R e).IsMaximal)
    (N N' : Ideal R) (hN : N ≤ Ideal.span {e}) (hN' : N' ≤ Ideal.span {e}) : N ≤ N' ∨ N' ≤ N := by
  obtain ⟨p, hp, hL⟩ := exists_span_eq_topKer hfin he hmax (sup_le hN hN')
  obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal N).principal
  obtain ⟨b, hb⟩ := (IsPrincipalIdealRing.principal N').principal
  have hpmem : p ∈ N ⊔ N' := hp ▸ Ideal.subset_span rfl
  obtain ⟨n, hn, n', hn', hnn⟩ := Submodule.mem_sup.mp hpmem
  have haN : a ∈ N := ha ▸ Submodule.mem_span_singleton_self a
  have hbN' : b ∈ N' := hb ▸ Submodule.mem_span_singleton_self b
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp (hp ▸ Submodule.mem_sup_left haN : a ∈ Ideal.span {p})
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton'.mp (hp ▸ Submodule.mem_sup_right hbN' : b ∈ Ideal.span {p})
  obtain ⟨x, rfl⟩ := Ideal.mem_span_singleton'.mp (by rw [← ha]; exact hn : n ∈ Submodule.span R {a})
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp (by rw [← hb]; exact hn' : n' ∈ Submodule.span R {b})
  -- `p = (x u + y v) p`
  have hrel : (1 - (x * u + y * v)) ∈ topKer p := mem_topKer_of_mul_eq_zero (by
    rw [sub_mul, one_mul, add_mul, mul_assoc, mul_assoc, hu, hv, hnn, sub_self])
  -- if `w ∉ topKer p` then `p ∈ R (w p)`
  have key : ∀ w, w ∉ topKer p → (topKer p).IsMaximal → p ∈ Ideal.span {w * p} := by
    intro w hw hmx
    have h1 : (1 : R) ∈ topKer p ⊔ Ideal.span {w} :=
      (Ideal.isMaximal_iff.mp hmx).2 _ w le_sup_left hw (Submodule.mem_sup_right (Ideal.subset_span rfl))
    obtain ⟨l, hl, z, hz, hlz⟩ := Submodule.mem_sup.mp h1
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hz
    obtain ⟨j, hj, hjl⟩ := hl
    obtain ⟨g, hg⟩ := DartLean.isUnit_one_sub_of_mem_jacobson hj
    have : (g : R) * p = c * (w * p) := by
      rw [hg, sub_mul, one_mul, ← hjl, sub_eq_iff_eq_add, ← mul_assoc, ← add_mul, add_comm, hlz,
        one_mul]
    refine Ideal.mem_span_singleton'.mpr ⟨(↑g⁻¹ : R) * c, ?_⟩
    rw [mul_assoc, ← this, ← mul_assoc, Units.inv_mul, one_mul]
  rcases hL with htop | hmx
  · have hp0 : p = 0 := eq_zero_of_one_mem_topKer (htop ▸ Submodule.mem_top)
    left
    have : N ⊔ N' = ⊥ := by rw [hp, hp0, Ideal.span_singleton_eq_bot]
    exact le_trans le_sup_left (this ▸ bot_le)
  · by_cases hu' : u ∈ topKer p
    · by_cases hv' : v ∈ topKer p
      · exfalso
        refine hmx.ne_top ((Ideal.eq_top_iff_one _).mpr ?_)
        have := add_mem hrel (add_mem ((topKer p).mul_mem_left x hu') ((topKer p).mul_mem_left y hv'))
        simpa using this
      · left
        have hpb : p ∈ N' := by
          have := key v hv' hmx
          rw [hv] at this
          exact (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hbN')) this
        exact le_trans le_sup_left (hp ▸ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hpb)))
    · right
      have hpa : p ∈ N := by
        have := key u hu' hmx
        rw [hu] at this
        exact (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr haN)) this
      exact le_trans le_sup_right (hp ▸ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hpa)))

end Core

/-! ### Assembling the serial decomposition -/

/-- A complete orthogonal family of idempotents `eᵢ` with every `R eᵢ` uniserial gives a serial
decomposition `R = ⨁ R eᵢ`, i.e. `P_77.left`. -/
theorem P_77_left_of_completeOrthogonalIdempotents {n : ℕ} {e : Fin n → R}
    (he : CompleteOrthogonalIdempotents e)
    (hchain : ∀ i (N N' : Ideal R), N ≤ Ideal.span {e i} → N' ≤ Ideal.span {e i} →
      N ≤ N' ∨ N' ≤ N) :
    P_77.left R := by
  refine ⟨ULift.{u} (Fin n), fun i => Ideal.span {e i.down}, ?_, ?_,
    fun i J K hJ hK => hchain _ J K hJ hK⟩
  · intro i
    rw [disjoint_iff, eq_bot_iff]
    rintro y ⟨hy1, hy2⟩
    have hker : (⨆ m, ⨆ _ : m ≠ i, Ideal.span {e m.down}) ≤
        LinearMap.ker (LinearMap.toSpanSingleton R R (e i.down)) := by
      refine iSup_le fun m => iSup_le fun hmi => ?_
      rw [Ideal.span_le, Set.singleton_subset_iff]
      simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, smul_eq_mul]
      exact he.ortho fun h => hmi (ULift.down_injective h)
    have hy0 : y * e i.down = 0 := hker hy2
    have hyfix := (TauCeti.mem_span_singleton_iff_mul_eq_self (he.idem _)).mp hy1
    rw [Submodule.mem_bot, ← hyfix, hy0]
  · rw [eq_top_iff]
    intro x _
    have hx : x = ∑ i, x * e i := by rw [← Finset.mul_sum, he.complete, mul_one]
    rw [hx]
    refine Submodule.sum_mem _ fun i _ => ?_
    exact Submodule.mem_iSup_of_mem (ULift.up i) (Ideal.mul_mem_left _ x (Ideal.subset_span rfl))

/-- **A left Artinian left principal ideal ring is left serial** (Köthe–Asano, one-sided). -/
theorem P_77_left_of_isPrincipalIdealRing [IsArtinianRing R] [IsPrincipalIdealRing R] :
    P_77.left R := by
  obtain ⟨n, e, he, hmax⟩ :=
    DartLean.exists_completeOrthogonalIdempotents_isMaximal_topKernel R
  exact P_77_left_of_completeOrthogonalIdempotents he fun i =>
    chain_of_le_span (length_ne_top_of_completeOrthogonalIdempotents he hmax) (he.idem i) (hmax i)

/-! ### Blocks: `f R e ⊆ J` forces `f R e = 0` -/

section Blocks

/-- **A cancellation count in a left Artinian ring.**  Let `I` be a left ideal closed under right
multiplication with `I e = 0`, and let `q, s` satisfy `s q = 1 - e`, `q (1 - e) = q` (so
`h = q s` is an idempotent with `S h ≅ S (1 - e)`).  Then `I (1 - h) = 0`: indeed
`I ≅ I h ⊕ I (1 - h)` while `b ↦ b s` embeds `I` into `I h`, and lengths are finite. -/
theorem mul_one_sub_eq_zero {S : Type u} [Ring S] [IsArtinianRing S] (I : Ideal S)
    (hI : ∀ a ∈ I, ∀ b, a * b ∈ I) {e q s : S} (hIe : ∀ a ∈ I, a * e = 0)
    (hsq : s * q = 1 - e) (hqe : q * (1 - e) = q) : ∀ a ∈ I, a * (1 - q * s) = 0 := by
  have hh : q * s * (q * s) = q * s := by
    rw [mul_assoc, ← mul_assoc s, hsq, ← mul_assoc, hqe]
  set Ih : Submodule S S := I ⊓ Ideal.span {q * s} with hIh
  set Ik : Submodule S S := I ⊓ Ideal.span {1 - q * s} with hIk
  have hhid : IsIdempotentElem (q * s) := hh
  have hkid : IsIdempotentElem (1 - q * s) := hhid.one_sub
  have hmemIh : ∀ b ∈ I, b * s ∈ Ih := fun b hb => by
    refine ⟨hI b hb s, (TauCeti.mem_span_singleton_iff_mul_eq_self hhid).mpr ?_⟩
    rw [← mul_assoc, mul_assoc b, hsq, mul_sub, mul_one, hIe b hb, sub_zero]
  let φ : ↥I →ₗ[S] ↥Ih := LinearMap.codRestrict Ih
    ((LinearMap.toSpanSingleton S S s).comp I.subtype) (fun b => hmemIh b b.property)
  have hφ : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    rintro ⟨b, hb⟩ hφb
    have h0 : b * s = 0 := congrArg Subtype.val hφb
    have : b = b * (1 - e) := by rw [mul_sub, mul_one, hIe b hb, sub_zero]
    rw [Submodule.mem_bot, Submodule.mk_eq_zero, this, ← hsq, ← mul_assoc, h0, zero_mul]
  let ψ : (↥Ih × ↥Ik) →ₗ[S] ↥I := LinearMap.codRestrict I (Ih.subtype.coprod Ik.subtype)
    (fun uv => by simpa using I.add_mem uv.1.property.1 uv.2.property.1)
  have hψ : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ huv
    have h0 : u + v = 0 := by simpa [ψ] using congrArg Subtype.val huv
    have hu' : u * (q * s) = u := (TauCeti.mem_span_singleton_iff_mul_eq_self hhid).mp hu.2
    have hv' : v * (1 - q * s) = v := (TauCeti.mem_span_singleton_iff_mul_eq_self hkid).mp hv.2
    have hvh : v * (q * s) = 0 := by
      rw [← hv', mul_assoc, sub_mul, one_mul, hh, sub_self, mul_zero]
    have hu0 : u = 0 := by
      rw [← hu', show u = -v from eq_neg_of_add_eq_zero_left h0, neg_mul, hvh, neg_zero]
    have hv0 : v = 0 := by rw [hu0, zero_add] at h0; exact h0
    subst hu0 hv0
    rfl
  have h1 := Module.length_le_of_injective φ hφ
  have h2 := Module.length_le_of_injective ψ hψ
  rw [Module.length_prod] at h2
  have hfin : Module.length S ↥Ih ≠ ⊤ := Module.length_ne_top
  have h3 : Module.length S ↥Ih + Module.length S ↥Ik ≤ Module.length S ↥Ih + 0 := by
    rw [add_zero]; exact h2.trans h1
  have h4 : Module.length S ↥Ik = 0 :=
    le_antisymm ((WithTop.add_le_add_iff_left hfin).mp h3) bot_le
  rw [Module.length_eq_zero_iff] at h4
  intro a ha
  have hmem : a * (1 - q * s) ∈ Ik :=
    ⟨hI a ha _, (TauCeti.mem_span_singleton_iff_mul_eq_self hkid).mpr (by rw [mul_assoc, hkid.eq])⟩
  have := Subsingleton.elim (⟨_, hmem⟩ : ↥Ik) 0
  simpa using congrArg Subtype.val this

variable [IsArtinianRing R] [IsPrincipalIdealRing R]

/-- **Blocks of a left Artinian left principal ideal ring** (the type-sensitive half of the
Asano decomposition): for idempotents `e, f`, if `f R e ⊆ J` then `f R e = 0`.

Put `x = f r e`.  The left ideal `Rx ⊕ R(1-e)` is principal, `= R t`; with `p = t e`,
`q = t (1-e)` one gets `Rp = Rx`, `s q = 1 - e` and `r' p = p`, `r' q = 0` for some `r'`, so
`r' = r' (1 - q s)`.  The cancellation count in `R/J` (`mul_one_sub_eq_zero`, applied to the
ideal of `R/J` "killed by `· ē` on the right", which contains `f̄`) gives `f R (1 - q s) ⊆ J`, and
then `p ∈ J p`, so `p = 0` and `x = 0`. -/
theorem mul_eq_zero_of_forall_mul_mem_jacobson {e f : R} (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) (hfJ : ∀ r, f * r * e ∈ Ring.jacobson R) (r : R) : f * r * e = 0 := by
  set x := f * r * e with hxdef
  have hxe : x * e = x := by rw [hxdef, mul_assoc, he.eq]
  obtain ⟨t, ht⟩ := (IsPrincipalIdealRing.principal (Ideal.span {x} ⊔ Ideal.span {1 - e})).principal
  have hT : ∀ y, y ∈ Ideal.span {x} ⊔ Ideal.span {1 - e} ↔ ∃ a, a * t = y := fun y => by
    rw [ht]; exact Ideal.mem_span_singleton'
  have htmem : t ∈ Ideal.span {x} ⊔ Ideal.span {1 - e} := (hT t).mpr ⟨1, one_mul t⟩
  obtain ⟨m, hm, c', hc', hmc⟩ := Submodule.mem_sup.mp htmem
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hm
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hc'
  set p := t * e with hpdef
  have hp : p = a * x := by
    rw [hpdef, ← hmc, add_mul, mul_assoc, hxe, mul_assoc, sub_mul, one_mul, he.eq, sub_self,
      mul_zero, add_zero]
  obtain ⟨c₁, hc₁⟩ := (hT x).mp (Submodule.mem_sup_left (Ideal.subset_span rfl))
  have hxp : x = c₁ * p := by rw [hpdef, ← mul_assoc, hc₁, hxe]
  set q := t * (1 - e) with hqdef
  have he' : IsIdempotentElem (1 - e) := he.one_sub
  obtain ⟨s, hs⟩ := (hT (1 - e)).mp (Submodule.mem_sup_right (Ideal.subset_span rfl))
  have hsq : s * q = 1 - e := by rw [hqdef, ← mul_assoc, hs, he'.eq]
  have hqe : q * (1 - e) = q := by rw [hqdef, mul_assoc, he'.eq]
  have hpmem : p ∈ Ideal.span {x} ⊔ Ideal.span {1 - e} :=
    Submodule.mem_sup_left (Ideal.mem_span_singleton'.mpr ⟨a, hp.symm⟩)
  obtain ⟨r', hr'⟩ := (hT p).mp hpmem
  have hpe : p * e = p := by rw [hpdef, mul_assoc, he.eq]
  have hr'p : r' * p = p := by rw [hpdef, ← mul_assoc, hr', hpe]
  have hr'q : r' * q = 0 := by
    rw [hqdef, ← mul_assoc, hr', mul_sub, mul_one, hpe, sub_self]
  have hr'h : r' * (1 - q * s) = r' := by rw [mul_sub, mul_one, ← mul_assoc, hr'q, zero_mul, sub_zero]
  -- the cancellation count in `R ⧸ J`
  set π := Ideal.Quotient.mk (Ring.jacobson R) with hπ
  let I : Ideal (R ⧸ Ring.jacobson R) :=
    { carrier := {y | ∀ b, y * b * π e = 0}
      add_mem' := fun {y z} hy hz b => by rw [add_mul, add_mul, hy b, hz b, add_zero]
      zero_mem' := fun b => by rw [zero_mul, zero_mul]
      smul_mem' := fun c y hy b => by rw [smul_eq_mul, mul_assoc, mul_assoc, ← mul_assoc y, hy b,
        mul_zero] }
  have hIe : ∀ y ∈ I, y * π e = 0 := fun y hy => by simpa using hy 1
  have hI : ∀ y ∈ I, ∀ b, y * b ∈ I := fun y hy b b' => by rw [mul_assoc y b b']; exact hy (b * b')
  have hcancel := mul_one_sub_eq_zero I hI hIe (q := π q) (s := π s)
    (by rw [← map_mul, hsq, map_sub, map_one]) (by rw [← map_one π, ← map_sub, ← map_mul, hqe])
  have hfc : f * (c₁ * r') * (1 - q * s) ∈ Ring.jacobson R := by
    have hmemI : π f * π (c₁ * r') ∈ I := fun b => by
      obtain ⟨b', rfl⟩ := Ideal.Quotient.mk_surjective b
      rw [← map_mul, ← map_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, mul_assoc f]
      exact hfJ _
    have hz : π (f * (c₁ * r') * (1 - q * s)) = 0 := by
      have h := hcancel _ hmemI
      simp only [map_mul, map_sub, map_one] at h ⊢
      exact h
    exact Ideal.Quotient.eq_zero_iff_mem.mp hz
  have hfx : f * x = x := by rw [hxdef, ← mul_assoc, ← mul_assoc, hf.eq]
  have hpj : p = (a * (f * (c₁ * r') * (1 - q * s))) * p := by
    calc p = a * x := hp
    _ = a * (f * x) := by rw [hfx]
    _ = a * (f * (c₁ * p)) := by rw [← hxp]
    _ = a * (f * (c₁ * (r' * (1 - q * s) * p))) := by rw [hr'h, hr'p]
    _ = _ := by simp only [mul_assoc]
  have hp0 : p = 0 := eq_zero_of_one_mem_topKer
    ⟨_, (Ring.jacobson R).mul_mem_left a hfc, by rw [one_mul]; exact hpj⟩
  rw [hxp, hp0, mul_zero]

end Blocks

/-! ### Serial rings with the block condition are quasi-Frobenius -/

section SerialQF

/-- **The block condition**: for idempotents `e, f`, `e R f ⊆ J` forces `e R f = 0`.  Holds in a
left (or right) Artinian left (or right) principal ideal ring (`blockCond_of_isPrincipalIdealRing`);
the statement is left–right symmetric (`blockCond_op`). -/
def BlockCond (R : Type u) [Ring R] : Prop :=
  ∀ e f : R, IsIdempotentElem e → IsIdempotentElem f →
    (∀ r, e * r * f ∈ Ring.jacobson R) → ∀ r, e * r * f = 0

theorem blockCond_of_isPrincipalIdealRing [IsArtinianRing R] [IsPrincipalIdealRing R] :
    BlockCond R := fun _ _ he hf h r => mul_eq_zero_of_forall_mul_mem_jacobson hf he h r

theorem blockCond_op (h : BlockCond R) : BlockCond Rᵐᵒᵖ := by
  intro ε φ hε hφ hJ r
  have hε' : IsIdempotentElem ε.unop := by
    change ε.unop * ε.unop = ε.unop; rw [← unop_mul, hε.eq]
  have hφ' : IsIdempotentElem φ.unop := by
    change φ.unop * φ.unop = φ.unop; rw [← unop_mul, hφ.eq]
  have := h φ.unop ε.unop hφ' hε' (fun r' => by
    have := hJ (op r')
    rw [← op_unop ε, ← op_unop φ, ← op_mul, ← op_mul,
      TauCeti.Ring.op_mem_jacobson_mulOpposite_iff] at this
    simpa [mul_assoc] using this) r.unop
  apply unop_injective
  simpa [mul_assoc] using this

theorem blockCond_of_op (h : BlockCond Rᵐᵒᵖ) : BlockCond R := by
  intro e f he hf hJ r
  have hε : IsIdempotentElem (op e) := by change op e * op e = op e; rw [← op_mul, he.eq]
  have hφ : IsIdempotentElem (op f) := by change op f * op f = op f; rw [← op_mul, hf.eq]
  have := h (op f) (op e) hφ hε (fun r' => by
    rw [← op_unop r', ← op_mul, ← op_mul, TauCeti.Ring.op_mem_jacobson_mulOpposite_iff]
    simpa [mul_assoc] using hJ r'.unop) (op r)
  apply op_injective
  simpa [mul_assoc] using this

/-- Left ideals below `R e` form a chain. -/
def LChain (e : R) : Prop :=
  ∀ N N' : Ideal R, N ≤ Ideal.span {e} → N' ≤ Ideal.span {e} → N ≤ N' ∨ N' ≤ N

theorem dichotomy_aux {e f a₀ b : R} (he : IsLocalIdempotent e) (hf : IsLocalIdempotent f)
    (hea₀ : e * a₀ = a₀) (ha₀f : a₀ * f = a₀) (hbe : b * e = b) (hfb : f * b = b)
    (habJ : a₀ * b ∉ Ring.jacobson R) :
    ∃ a u : R, e * a = a ∧ a * f = a ∧ f * u = u ∧ u * e = u ∧ a * u = e ∧ u * a = f := by
  rcases he.mem_jacobson_or_isUnit (a₀ * b) (by rw [← mul_assoc, hea₀])
    (by rw [mul_assoc, hbe]) with hJ' | ⟨d, -, hde, habd, -⟩
  · exact absurd hJ' habJ
  refine ⟨a₀, b * d, hea₀, ha₀f, by rw [← mul_assoc, hfb], by rw [mul_assoc, hde],
    by rw [← mul_assoc, habd], ?_⟩
  have hid : IsIdempotentElem (b * d * a₀) := by
    change b * d * a₀ * (b * d * a₀) = b * d * a₀
    calc b * d * a₀ * (b * d * a₀) = b * d * (a₀ * b * d) * a₀ := by simp only [mul_assoc]
      _ = b * d * a₀ := by rw [habd, mul_assoc b, hde]
  refine ContKasch.eq_of_isIdempotentElem hf hid (by rw [← mul_assoc, ← mul_assoc, hfb])
    (by rw [mul_assoc, ha₀f]) fun h0 => he.ne_zero ?_
  calc e = a₀ * b * d * (a₀ * b * d) := by rw [habd, he.isIdempotentElem.eq]
    _ = a₀ * (b * d * a₀) * b * d := by simp only [mul_assoc]
    _ = 0 := by rw [h0, mul_zero, zero_mul, zero_mul]

/-- **Two local idempotents are orthogonal blocks or isomorphic**, given the block condition:
either `e R f = 0`, or there are `a ∈ eRf`, `u ∈ fRe` with `a u = e`, `u a = f`. -/
theorem dichotomy (hB : BlockCond R) {e f : R} (he : IsLocalIdempotent e)
    (hf : IsLocalIdempotent f) :
    (∀ r, e * r * f = 0) ∨ ∃ a u : R, e * a = a ∧ a * f = a ∧ f * u = u ∧ u * e = u ∧
      a * u = e ∧ u * a = f := by
  by_cases hJ : ∀ r, e * r * f ∈ Ring.jacobson R
  · exact Or.inl (hB e f he.isIdempotentElem hf.isIdempotentElem hJ)
  right
  push Not at hJ
  obtain ⟨r, hr⟩ := hJ
  have hea₀ : e * (e * r * f) = e * r * f := by
    rw [← mul_assoc, ← mul_assoc, he.isIdempotentElem.eq]
  have ha₀f : e * r * f * f = e * r * f := by rw [mul_assoc, hf.isIdempotentElem.eq]
  obtain ⟨r', hr'⟩ : ∃ r', e * r * f * r' * (e * r * f) ∉ Ring.jacobson R := by
    by_contra hcon
    push Not at hcon
    exact hr (ContKasch.mem_jacobson_of_forall_mul_mul hcon)
  refine dichotomy_aux he hf hea₀ ha₀f (b := f * r' * e)
    (by rw [mul_assoc, he.isIdempotentElem.eq])
    (by rw [← mul_assoc, ← mul_assoc, hf.isIdempotentElem.eq]) fun h => hr' ?_
  have : e * r * f * r' * (e * r * f) = e * r * f * (f * r' * e) * (e * r * f) := by
    calc e * r * f * r' * (e * r * f) = (e * r * f * f) * r' * (e * (e * r * f)) := by
          rw [ha₀f, hea₀]
      _ = _ := by simp only [mul_assoc]
  rw [this]
  exact (Ring.jacobson R).mul_mem_right _ h

/-- Transport of uniseriality along `R e ≅ R f` (`a ∈ R f`, `a u = e`). -/
theorem lchain_transport {e f a u : R} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (haf : a * f = a) (hau : a * u = e) (hch : LChain f) : LChain e := by
  have hmap : ∀ N : Ideal R, Submodule.map (LinearMap.toSpanSingleton R R a) N ≤ Ideal.span {f} := by
    intro N
    rintro _ ⟨y, -, rfl⟩
    rw [TauCeti.mem_span_singleton_iff_mul_eq_self hf]
    simp [LinearMap.toSpanSingleton_apply, mul_assoc, haf]
  have hback : ∀ N N' : Ideal R, N ≤ Ideal.span {e} →
      Submodule.map (LinearMap.toSpanSingleton R R a) N ≤ Submodule.map (LinearMap.toSpanSingleton R R a) N' →
      N' ≤ Ideal.span {e} → N ≤ N' := by
    intro N N' hN hle hN' y hy
    obtain ⟨y', hy', hyy'⟩ := hle ⟨y, hy, rfl⟩
    simp only [LinearMap.toSpanSingleton_apply, smul_eq_mul] at hyy'
    have h1 : y = y * a * u := by
      rw [mul_assoc, hau, (TauCeti.mem_span_singleton_iff_mul_eq_self he).mp (hN hy)]
    have h2 : y' = y' * a * u := by
      rw [mul_assoc, hau, (TauCeti.mem_span_singleton_iff_mul_eq_self he).mp (hN' hy')]
    rw [h1, ← hyy', ← h2]; exact hy'
  intro N N' hN hN'
  rcases hch _ _ (hmap N) (hmap N') with h | h
  · exact Or.inl (hback N N' hN h hN')
  · exact Or.inr (hback N' N hN' h hN)

/-- In a left serial ring with the block condition, **every** local idempotent `e` has `R e`
uniserial (not only the summands of the given decomposition). -/
theorem lchain_of_P_77 (hB : BlockCond R) (h77 : P_77.left R) {e : R}
    (he : IsLocalIdempotent e) : LChain e := by
  obtain ⟨ι, f, hind, hsup, hch⟩ := h77
  obtain ⟨s, c, hcmem, hsum, hidem, -⟩ :=
    AzumayaExchange.exists_finset_orthogonal_idempotents f hind hsup
  obtain ⟨l, hl, hlJ⟩ : ∃ l ∈ s, e * c l * e ∉ Ring.jacobson R := by
    by_contra hcon
    push Not at hcon
    refine he.not_mem_jacobson ?_
    have : e = ∑ l ∈ s, e * c l * e := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, hsum, mul_one, he.isIdempotentElem.eq]
    rw [this]
    exact Submodule.sum_mem _ hcon
  have hcid : IsIdempotentElem (c l) := hidem l hl
  have hchain : LChain (c l) := fun N N' hN hN' =>
    hch l N N' (hN.trans (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (hcmem l hl))))
      (hN'.trans (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (hcmem l hl))))
  have hc0 : c l ≠ 0 := fun h0 => hlJ (by rw [h0, mul_zero, zero_mul]; exact zero_mem _)
  have hcloc : IsLocalIdempotent (c l) := isLocalIdempotent_of_chain hcid hc0 hchain
  rcases dichotomy hB he hcloc with h0 | ⟨a, u, -, haf, -, -, hau, -⟩
  · refine absurd ?_ hlJ
    have h01 := h0 1
    rw [mul_one] at h01
    rw [h01, zero_mul]; exact zero_mem _
  · exact lchain_transport he.isIdempotentElem hcid haf hau hchain

/-- In a right Artinian ring, every local corner `eRe` has a nonzero element `w` with
`w · eJe = 0` (a minimal right ideal `wR` inside `eR`). -/
theorem exists_mul_corner_jacobson_eq_zero [IsArtinianRing Rᵐᵒᵖ] {e : R}
    (he : IsLocalIdempotent e) :
    ∃ w : R, w ≠ 0 ∧ e * w = w ∧ w * e = w ∧ ∀ j ∈ Ring.jacobson R, w * (e * j * e) = 0 := by
  let S : Set (Ideal Rᵐᵒᵖ) :=
    {N | ∃ w : R, w ≠ 0 ∧ e * w = w ∧ w * e = w ∧ N = Ideal.span {op w}}
  have hS : S.Nonempty := ⟨_, e, he.ne_zero, he.isIdempotentElem.eq, he.isIdempotentElem.eq, rfl⟩
  obtain ⟨N, ⟨w, hw0, hew, hwe, rfl⟩, hmin⟩ :=
    (wellFounded_lt (α := Ideal Rᵐᵒᵖ)).has_min S hS
  refine ⟨w, hw0, hew, hwe, fun j hj => ?_⟩
  by_contra hne
  set w' := w * (e * j * e) with hw'
  have hew' : e * w' = w' := by rw [hw', ← mul_assoc, hew]
  have hw'e : w' * e = w' := by
    simp only [hw', mul_assoc, he.isIdempotentElem.eq]
  have hle : Ideal.span {op w'} ≤ Ideal.span {op w} := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_span_singleton'.mpr ⟨op (e * j * e), by rw [hw']; exact (op_mul _ _).symm⟩
  have hnlt := hmin _ ⟨w', hne, hew', hw'e, rfl⟩
  have hge : Ideal.span {op w} ≤ Ideal.span {op w'} := by
    by_contra h'; exact hnlt (lt_of_le_of_ne hle fun h => h' h.ge)
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (hge (Ideal.subset_span rfl))
  have hwc : w = w' * c.unop := by
    have := congrArg unop hc; rw [unop_mul, unop_op, unop_op] at this; exact this.symm
  set k := e * j * e * c.unop * e with hk
  have hkJ : k ∈ Ring.jacobson R :=
    (Ring.jacobson R).mul_mem_right _ ((Ring.jacobson R).mul_mem_right _
      ((Ring.jacobson R).mul_mem_right _ ((Ring.jacobson R).mul_mem_left _ hj)))
  have hek : e * k = k := by
    rw [hk]; simp only [← mul_assoc, he.isIdempotentElem.eq]
  have hke : k * e = k := by rw [hk, mul_assoc, he.isIdempotentElem.eq]
  have hwk : w = w * k := by
    rw [hk]
    calc w = w * e := hwe.symm
      _ = w' * c.unop * e := by rw [← hwc]
      _ = w * (e * j * e * c.unop * e) := by rw [hw']; simp only [mul_assoc]
  obtain ⟨b, -, -, hb, -⟩ := exists_corner_inv_sub_of_mem_jacobson he.isIdempotentElem hek hke hkJ
  refine hw0 ?_
  calc w = w * e := hwe.symm
    _ = w * ((e - k) * b) := by rw [hb]
    _ = (w * e - w * k) * b := by rw [← mul_assoc, mul_sub]
    _ = 0 := by rw [hwe, ← hwk, sub_self, zero_mul]

/-- **Corner socles agree** (local `e`, `R e` uniserial, right Artinian): for `z ∈ eRe`,
`eJe · z = 0` implies `z · eJe = 0`. -/
theorem mul_corner_eq_zero [IsArtinianRing Rᵐᵒᵖ] {e : R} (he : IsLocalIdempotent e)
    (hch : LChain e) {z : R} (hez : e * z = z) (hze : z * e = z)
    (hz : ∀ j ∈ Ring.jacobson R, e * j * e * z = 0) :
    ∀ j ∈ Ring.jacobson R, z * (e * j * e) = 0 := by
  obtain ⟨w, hw0, hew, hwe, hw⟩ := exists_mul_corner_jacobson_eq_zero he
  have hmem : ∀ x, x * e = x → Ideal.span {x} ≤ Ideal.span {e} := fun x hx => by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_span_singleton'.mpr ⟨x, hx⟩
  intro j hj
  rcases hch _ _ (hmem z hze) (hmem w hwe) with h | h
  · obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp (h (Ideal.subset_span rfl))
    have : z = e * a * e * w := by rw [mul_assoc (e * a), hew, mul_assoc, ha, hez]
    rw [this, mul_assoc, hw j hj, mul_zero]
  · obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp (h (Ideal.subset_span rfl))
    have hwa : w = e * a * e * z := by rw [mul_assoc (e * a), hez, mul_assoc, ha, hew]
    rcases he.mem_jacobson_or_isUnit (e * a * e)
        (by simp only [← mul_assoc, he.isIdempotentElem.eq])
        (by rw [mul_assoc, he.isIdempotentElem.eq]) with hJ | ⟨b, -, -, -, hba⟩
    · exfalso; refine hw0 ?_
      have := hz _ hJ
      rwa [show e * (e * a * e) * e = e * a * e by
        simp only [← mul_assoc, he.isIdempotentElem.eq]; rw [mul_assoc (e * a), he.isIdempotentElem.eq],
        ← hwa] at this
    · have : z = b * w := by
        calc z = e * z := hez.symm
          _ = b * (e * a * e) * z := by rw [hba]
          _ = b * w := by rw [hwa]; simp only [mul_assoc]
      rw [this, mul_assoc, hw j hj, mul_zero]

variable (hB : BlockCond R) {n : ℕ} {c : Fin n → R} (hc1 : ∑ i, c i = 1)
  (hcl : ∀ i, IsLocalIdempotent (c i))
include hB hc1 hcl

/-- If `z = z e` and `z · eJe = 0` then `z J = 0` (block condition + a complete set of local
idempotents). -/
theorem mul_jacobson_eq_zero_of_corner {e z : R} (he : IsLocalIdempotent e) (hze : z * e = z)
    (hz : ∀ j ∈ Ring.jacobson R, z * (e * j * e) = 0) : ∀ y ∈ Ring.jacobson R, z * y = 0 := by
  intro y hy
  have : z * y = ∑ i, z * (e * y * c i) := by
    rw [← Finset.mul_sum, ← Finset.mul_sum, hc1, mul_one, ← mul_assoc, hze]
  rw [this]
  refine Finset.sum_eq_zero fun i _ => ?_
  rcases dichotomy hB he (hcl i) with h0 | ⟨a, u, hea, -, -, -, -, hua⟩
  · rw [h0 y, mul_zero]
  · have : e * y * c i = e * (y * u) * e * a := by
      rw [← hua, mul_assoc (e * (y * u)), hea]; simp only [mul_assoc]
    rw [this, ← mul_assoc, hz _ ((Ring.jacobson R).mul_mem_right u hy), zero_mul]

/-- **`r(J) ∩ eR ⊆ l(J)`**: if `x ∈ eR` and `J x = 0` then `x J = 0`. -/
theorem mul_jacobson_eq_zero_of_jacobson_mul [IsArtinianRing Rᵐᵒᵖ]
    (hL : ∀ e : R, IsLocalIdempotent e → LChain e) {e x : R} (he : IsLocalIdempotent e)
    (hex : e * x = x) (hx : ∀ j ∈ Ring.jacobson R, j * x = 0) :
    ∀ y ∈ Ring.jacobson R, x * y = 0 := by
  intro y hy
  have : x * y = ∑ i, x * c i * y := by rw [← Finset.sum_mul, ← Finset.mul_sum, hc1, mul_one]
  rw [this]
  refine Finset.sum_eq_zero fun i _ => ?_
  rcases dichotomy hB he (hcl i) with h0 | ⟨a, u, -, -, -, hue, -, hua⟩
  · have : x * c i = 0 := by rw [← hex]; exact h0 x
    rw [this, zero_mul]
  · have hez : e * (x * u) = x * u := by rw [← mul_assoc, hex]
    have hze : x * u * e = x * u := by rw [mul_assoc, hue]
    have hz : ∀ j ∈ Ring.jacobson R, e * j * e * (x * u) = 0 := fun j hj => by
      rw [← mul_assoc, hx _ ((Ring.jacobson R).mul_mem_right _ ((Ring.jacobson R).mul_mem_left _ hj)),
        zero_mul]
    have hcf := mul_corner_eq_zero he (hL e he) hez hze hz
    have hke := mul_jacobson_eq_zero_of_corner hB hc1 hcl he hze hcf
    rw [← hua, show x * (u * a) * y = x * u * (a * y) by simp only [mul_assoc]]
    exact hke _ ((Ring.jacobson R).mul_mem_left a hy)

omit hB hc1 hcl in
/-- A cyclic `x f R` with `x J = 0` and `f` local is simple: every nonzero `x f r` generates it. -/
theorem exists_mul_eq_of_mul_ne_zero {f x r : R} (hf : IsLocalIdempotent f)
    (hxJ : ∀ j ∈ Ring.jacobson R, x * j = 0) (h : x * f * r ≠ 0) : ∃ d, x * f = x * f * r * d := by
  have hfr : f * r ∉ Ring.jacobson R := fun hJ => h (by rw [mul_assoc]; exact hxJ _ hJ)
  obtain ⟨s', hs'⟩ : ∃ s', f * r * s' * (f * r) ∉ Ring.jacobson R := by
    by_contra hcon
    push Not at hcon
    exact hfr (ContKasch.mem_jacobson_of_forall_mul_mul hcon)
  have hk : f * r * s' * f ∉ Ring.jacobson R := fun hJ => hs' (by
    rw [show f * r * s' * (f * r) = f * r * s' * f * r by simp only [mul_assoc]]
    exact (Ring.jacobson R).mul_mem_right _ hJ)
  rcases hf.mem_jacobson_or_isUnit (f * r * s' * f)
      (by simp only [← mul_assoc, hf.isIdempotentElem.eq])
      (by rw [mul_assoc, hf.isIdempotentElem.eq]) with hJ | ⟨d, -, -, hd, -⟩
  · exact absurd hJ hk
  refine ⟨s' * f * d, ?_⟩
  calc x * f = x * (f * r * s' * f * d) := by rw [hd]
    _ = _ := by simp only [mul_assoc]

omit hB in
/-- If `y ∈ eR`, `y J = 0`, `y ≠ 0` (with `eR` uniserial), then `y = y cᵢ g` for some `i` with
`y cᵢ ≠ 0`. -/
theorem exists_eq_mul_mul (hRc : ∀ e : R, IsLocalIdempotent e → LChain (op e)) {e y : R}
    (he : IsLocalIdempotent e) (hey : e * y = y) (hyJ : ∀ j ∈ Ring.jacobson R, y * j = 0)
    (hy0 : y ≠ 0) : ∃ i, y * c i ≠ 0 ∧ ∃ g, y = y * c i * g := by
  have hysum : y = ∑ i, y * c i := by rw [← Finset.mul_sum, hc1, mul_one]
  obtain ⟨i₀, hi₀⟩ : ∃ i, y * c i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hy0 (by rw [hysum]; exact Finset.sum_eq_zero fun i _ => hcon i)
  have hmem : ∀ z, e * z = z → Ideal.span {op z} ≤ Ideal.span {op e} := fun z hz => by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_span_singleton'.mpr ⟨op z, by rw [← op_mul, hz]⟩
  have hey' : ∀ i, e * (y * c i) = y * c i := fun i => by rw [← mul_assoc, hey]
  have hg : ∀ i, ∃ g, y * c i = y * c i₀ * g := by
    intro i
    by_cases hi : y * c i = 0
    · exact ⟨0, by rw [hi, mul_zero]⟩
    rcases hRc e he _ _ (hmem _ (hey' i)) (hmem _ (hey' i₀)) with h | h
    · obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.mp (h (Ideal.subset_span rfl))
      exact ⟨g.unop, by have := congrArg unop hg; simpa using this.symm⟩
    · obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.mp (h (Ideal.subset_span rfl))
      have hg' : y * c i₀ = y * c i * g.unop := by
        have := congrArg unop hg; simpa using this.symm
      obtain ⟨d, hd⟩ := exists_mul_eq_of_mul_ne_zero (hcl i) hyJ (hg' ▸ hi₀)
      exact ⟨d, by rw [hd, ← hg']⟩
  choose g hg using hg
  refine ⟨i₀, hi₀, ∑ i, g i, ?_⟩
  rw [Finset.mul_sum]
  conv_lhs => rw [hysum]
  exact Finset.sum_congr rfl fun i _ => hg i

/-- **The Dieudonné condition, elementwise** (the hypothesis of `UtumiQF.exists_eq_mul`): for local
`e`, nonzero `a ∈ eR` and `b` with `J b = 0`, `e b ∈ a R`. -/
def EQCond (R : Type u) [Ring R] : Prop :=
  ∀ ⦃e a b : R⦄, IsLocalIdempotent e → a ≠ 0 → e * a = a →
    (∀ j ∈ Ring.jacobson R, j * b = 0) → ∃ c, e * b = a * c

theorem eqCond_of_chains [IsArtinianRing Rᵐᵒᵖ]
    (hL : ∀ e : R, IsLocalIdempotent e → LChain e)
    (hRc : ∀ e : R, IsLocalIdempotent e → LChain (op e)) : EQCond R := by
  intro e a b he ha0 hea hbJ
  have heb : e * (e * b) = e * b := by rw [← mul_assoc, he.isIdempotentElem.eq]
  have hJeb : ∀ j ∈ Ring.jacobson R, j * (e * b) = 0 := fun j hj => by
    rw [← mul_assoc]; exact hbJ _ ((Ring.jacobson R).mul_mem_right e hj)
  have hebJ := mul_jacobson_eq_zero_of_jacobson_mul hB hc1 hcl hL he heb hJeb
  by_cases hb0 : e * b = 0
  · exact ⟨0, by rw [hb0, mul_zero]⟩
  obtain ⟨i, hi, g, hg⟩ := exists_eq_mul_mul hc1 hcl hRc he heb hebJ hb0
  have hmem : ∀ z, e * z = z → Ideal.span {op z} ≤ Ideal.span {op e} := fun z hz => by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_span_singleton'.mpr ⟨op z, by rw [← op_mul, hz]⟩
  rcases hRc e he _ _ (hmem a hea) (hmem (e * b * c i) (by rw [← mul_assoc, ← mul_assoc,
      he.isIdempotentElem.eq])) with h | h
  · obtain ⟨m, hm⟩ := Ideal.mem_span_singleton'.mp (h (Ideal.subset_span rfl))
    have hm' : a = e * b * c i * m.unop := by have := congrArg unop hm; simpa using this.symm
    obtain ⟨d, hd⟩ := exists_mul_eq_of_mul_ne_zero (hcl i) hebJ (hm' ▸ ha0)
    exact ⟨d * g, by rw [hg, hd, ← hm', mul_assoc]⟩
  · obtain ⟨m, hm⟩ := Ideal.mem_span_singleton'.mp (h (Ideal.subset_span rfl))
    have hm' : e * b * c i = a * m.unop := by have := congrArg unop hm; simpa using this.symm
    exact ⟨m.unop * g, by rw [hg, hm', mul_assoc]⟩

end SerialQF

section Dieudonne

open IkedaDuality ContKasch UtumiQF

/-- **Dieudonné condition: right annihilators turn covers of left ideals into weak covers.** (Copied from `UtumiQF.rAnn_wcovBy` with `exists_eq_mul` abstracted to `EQCond`.) -/
theorem rAnn_wcovBy' (hR : IsSemiperfectRing R) (hEQ : EQCond R) {K L : Ideal R} (h : K ⋖ L) : rAnn L ⩿ rAnn K := by
  refine ⟨rAnn_antitone h.le, fun N hLN hNK => ?_⟩
  obtain ⟨t, htL, htK⟩ := IsConcreteLE.exists_of_lt h.lt
  -- the annihilator of `t + K` is a maximal left ideal
  let m : Ideal R := Submodule.comap (LinearMap.toSpanSingleton R R t) K
  have hmem : ∀ r, r ∈ m ↔ r * t ∈ K := fun r => by
    simp [m, LinearMap.toSpanSingleton_apply]
  have hm : m.IsMaximal := by
    rw [Ideal.isMaximal_iff]
    refine ⟨fun h1 => htK (by simpa using (hmem 1).mp h1), fun I r hmI hrm hrI => ?_⟩
    obtain ⟨k, hk, s, hs⟩ := mem_sup_span_of_covBy h (L.mul_mem_left r htL)
      ((hmem r).not.mp hrm) htL
    have h1 : 1 - s * r ∈ m := (hmem _).mpr (by
      rw [sub_mul, one_mul, mul_assoc, sub_eq_iff_eq_add.mpr hs]; exact hk)
    simpa using I.add_mem (hmI h1) (I.mul_mem_left s hrI)
  obtain ⟨e, he, h1e, -⟩ := exists_local_of_isMaximal hR hm
  have h1et : (1 - e) * t ∈ K := (hmem _).mp h1e
  set t' := e * t with ht'
  have ht'L : t' ∈ L := L.mul_mem_left e htL
  have ht'K : t' ∉ K := fun h0 => htK (by
    simpa [sub_mul, ht'] using K.add_mem h1et h0)
  have hJt : ∀ j ∈ Ring.jacobson R, j * t' ∈ K := by
    intro j hj
    by_contra hjt
    obtain ⟨k, hk, s, hs⟩ := mem_sup_span_of_covBy h (L.mul_mem_left j ht'L) hjt ht'L
    obtain ⟨u, hu⟩ := isUnit_one_sub_mul (s := s) hj
    have hut : (u : R) * t' = k := by
      rw [hu, sub_mul, one_mul, mul_assoc]; exact sub_eq_iff_eq_add.mpr hs
    exact ht'K (by
      have := K.mul_mem_left (↑u⁻¹ : R) (hut ▸ hk : (u : R) * t' ∈ K)
      rwa [← mul_assoc, Units.inv_mul, one_mul] at this)
  have key : ∀ w ∈ rAnn K, t' * w = 0 → w ∈ rAnn L := fun w hw htw x hx => by
    obtain ⟨k, hk, a, rfl⟩ := mem_sup_span_of_covBy h ht'L ht'K hx
    rw [add_mul, hw k hk, mul_assoc, htw, mul_zero, add_zero]
  obtain ⟨y, hyN, hyL⟩ := IsConcreteLE.exists_of_lt hLN
  have hyK : y ∈ rAnn K := hNK.le hyN
  have hty : t' * y ≠ 0 := fun h0 => hyL (key y hyK h0)
  refine hNK.not_ge fun z hz => ?_
  obtain ⟨c, hc⟩ := hEQ (b := t' * z) he hty
    (by rw [ht', ← mul_assoc, ← mul_assoc, he.isIdempotentElem.eq])
    fun j hj => by rw [← mul_assoc, hz _ (hJt j hj)]
  have hc' : t' * z = t' * y * c := by
    rw [← hc, ht', ← mul_assoc, ← mul_assoc, he.isIdempotentElem.eq]
  have hyc : y * c ∈ N := by
    have := N.smul_mem (op c) hyN
    rwa [MulOpposite.smul_eq_mul_unop, unop_op] at this
  have hzyc : z - y * c ∈ rAnn L := key _ (Submodule.sub_mem _ hz (hNK.le hyc))
    (by rw [mul_sub, hc', mul_assoc, sub_self])
  have := N.add_mem (hLN.le hzyc) hyc
  rwa [sub_add_cancel] at this

/-- **Dieudonné condition: left annihilators turn covers of right ideals into weak covers.** -/
theorem lAnn_wcovBy' (hR : IsSemiperfectRing R) (hEQop : EQCond Rᵐᵒᵖ) {T T' : Submodule Rᵐᵒᵖ R} (h : T ⋖ T') : lAnn T' ⩿ lAnn T := by
  refine ⟨lAnn_antitone h.le, fun N hLN hNK => ?_⟩
  obtain ⟨t, htT, htK⟩ := IsConcreteLE.exists_of_lt h.lt
  have hsmul : ∀ {x : R} (r : R), x ∈ T' → x * r ∈ T' := fun r hx => by
    have := T'.smul_mem (op r) hx
    rwa [MulOpposite.smul_eq_mul_unop, unop_op] at this
  -- the annihilator of `t + T` is a maximal right ideal, i.e. a maximal ideal of `Rᵐᵒᵖ`
  let m : Ideal Rᵐᵒᵖ := Submodule.comap (LinearMap.toSpanSingleton Rᵐᵒᵖ R t) T
  have hmem : ∀ r : Rᵐᵒᵖ, r ∈ m ↔ t * r.unop ∈ T := fun r => by
    simp [m, LinearMap.toSpanSingleton_apply, MulOpposite.smul_eq_mul_unop]
  have hm : m.IsMaximal := by
    rw [Ideal.isMaximal_iff]
    refine ⟨fun h1 => htK (by simpa using (hmem 1).mp h1), fun I r hmI hrm hrI => ?_⟩
    obtain ⟨k, hk, s, hs⟩ := mem_sup_span_of_covBy_op h (hsmul r.unop htT)
      ((hmem r).not.mp hrm) htT
    have h1 : 1 - op s * r ∈ m := (hmem _).mpr (by
      simp only [unop_sub, unop_one, unop_mul, unop_op]
      rw [mul_sub, mul_one, ← mul_assoc, sub_eq_iff_eq_add.mpr hs]; exact hk)
    simpa using I.add_mem (hmI h1) (I.mul_mem_left (op s) hrI)
  obtain ⟨ε, he, h1e, -⟩ := exists_local_of_isMaximal (isSemiperfectRing_op hR) hm
  set e := ε.unop with hedef
  have hee : e * e = e := by
    rw [hedef, ← unop_mul, he.isIdempotentElem.eq]
  have h1et : t * (1 - e) ∈ T := by simpa using (hmem _).mp h1e
  set t' := t * e with ht'
  have ht'T : t' ∈ T' := hsmul e htT
  have ht'K : t' ∉ T := fun h0 => htK (by
    simpa [mul_sub, ht'] using T.add_mem h1et h0)
  have hJt : ∀ j ∈ Ring.jacobson R, t' * j ∈ T := by
    intro j hj
    by_contra hjt
    obtain ⟨k, hk, s, hs⟩ := mem_sup_span_of_covBy_op h (hsmul j ht'T) hjt ht'T
    obtain ⟨u, hu⟩ := isUnit_one_sub_mul' (s := s) hj
    have hut : t' * (u : R) = k := by
      rw [hu, mul_sub, mul_one, ← mul_assoc]; exact sub_eq_iff_eq_add.mpr hs
    exact ht'K (by
      have := T.smul_mem (op (↑u⁻¹ : R)) (hut ▸ hk : t' * (u : R) ∈ T)
      rwa [MulOpposite.smul_eq_mul_unop, unop_op, mul_assoc, Units.mul_inv, mul_one] at this)
  have key : ∀ w ∈ lAnn T, w * t' = 0 → w ∈ lAnn T' := fun w hw htw x hx => by
    obtain ⟨k, hk, a, rfl⟩ := mem_sup_span_of_covBy_op h ht'T ht'K hx
    rw [mul_add, hw k hk, ← mul_assoc, htw, zero_mul, zero_add]
  obtain ⟨y, hyN, hyL⟩ := IsConcreteLE.exists_of_lt hLN
  have hyK : y ∈ lAnn T := hNK.le hyN
  have hty : y * t' ≠ 0 := fun h0 => hyL (key y hyK h0)
  refine hNK.not_ge fun z hz => ?_
  obtain ⟨c, hc⟩ := hEQop (a := op (y * t')) (b := op (z * t')) he
    (fun h0 => hty (op_injective (h0.trans op_zero.symm)))
    (by
      apply unop_injective
      rw [unop_mul, unop_op, ← hedef, ht', mul_assoc, mul_assoc, hee])
    fun j hj => by
      apply unop_injective
      have hj' : j.unop ∈ Ring.jacobson R :=
        TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mp (by simpa using hj)
      rw [unop_mul, unop_op, unop_zero, mul_assoc, hz _ (hJt _ hj')]
  have hc' : z * t' = c.unop * (y * t') := by
    have := congrArg unop hc
    rw [unop_mul, unop_mul, unop_op, unop_op, ← hedef, ht', mul_assoc, mul_assoc, hee] at this
    rw [ht']; exact this
  have hyc : c.unop * y ∈ N := N.smul_mem _ hyN
  have hzyc : z - c.unop * y ∈ lAnn T' := key _ (Submodule.sub_mem _ hz (hNK.le hyc))
    (by rw [sub_mul, hc', mul_assoc, sub_self])
  have := N.add_mem (hLN.le hzyc) hyc
  rwa [sub_add_cancel] at this


/-- **Dieudonné's criterion, elementwise**: a two-sided Artinian ring satisfying `EQCond` on
both sides is quasi-Frobenius. -/
theorem P_19_of_eqCond [IsArtinianRing R] [IsArtinianRing Rᵐᵒᵖ] (hEQ : EQCond R)
    (hEQop : EQCond Rᵐᵒᵖ) : P_19 R := by
  have : IsArtinian Rᵐᵒᵖ R := Dieudonne.isArtinian_op_self
  have : IsNoetherian Rᵐᵒᵖ R := Dieudonne.isNoetherian_op_self
  have hR : IsSemiperfectRing R := IsSemiprimaryRing.isSemiperfectRing
  have hl : IsLeftDualRing R := fun L =>
    galois_eq (α := Ideal R) (β := Submodule Rᵐᵒᵖ R)
      (fun _ _ h => height_eq_add_one_of_covBy h) (fun _ _ h => height_eq_add_one_of_covBy h)
      (fun a => (Submodule.height_lt_top a).ne) (fun b => (Submodule.height_lt_top b).ne)
      rAnn lAnn (fun _ _ h => rAnn_wcovBy' hR hEQ h) (fun _ _ h => lAnn_wcovBy' hR hEQop h)
      rAnn_bot rAnn_top lAnn_bot lAnn_top le_lAnn_rAnn L
  have hr : IsRightDualRing R := fun T =>
    galois_eq (α := Submodule Rᵐᵒᵖ R) (β := Ideal R)
      (fun _ _ h => height_eq_add_one_of_covBy h) (fun _ _ h => height_eq_add_one_of_covBy h)
      (fun a => (Submodule.height_lt_top a).ne) (fun b => (Submodule.height_lt_top b).ne)
      lAnn rAnn (fun _ _ h => lAnn_wcovBy' hR hEQop h) (fun _ _ h => rAnn_wcovBy' hR hEQ h)
      lAnn_bot lAnn_top rAnn_bot rAnn_top le_rAnn_lAnn T
  exact P_19_of_isNoetherianRing_of_dual inferInstance (isLeftDualRing_iff.mpr hl)
    (isRightDualRing_iff.mpr hr)

end Dieudonne

/-! ### Main consequences -/

section Main

/-- **A two-sided Artinian, two-sided serial ring with the block condition is quasi-Frobenius.** -/
theorem P_19_of_serial [IsArtinianRing R] [IsArtinianRing Rᵐᵒᵖ] (hB : BlockCond R)
    (hl : P_77.left R) (hr : P_77.right R) : P_19 R := by
  have key : ∀ (S : Type u) [Ring S] [IsArtinianRing S] [IsArtinianRing Sᵐᵒᵖ], BlockCond S →
      P_77.left S → P_77.right S → EQCond S := by
    intro S _ _ _ hB hl hr
    obtain ⟨k, hk⟩ : IsNilpotent (Ring.jacobson S) := IsSemiprimaryRing.isNilpotent
    obtain ⟨n, c, hc, hcl⟩ := FaithPage.exists_completeOrthogonalIdempotents_isLocalIdempotent S
      IsSemiprimaryRing.isSemisimpleRing fun x hx => ⟨k, by
        have := Ideal.pow_mem_pow hx k
        rwa [hk, Submodule.zero_eq_bot, Ideal.mem_bot] at this⟩
    exact eqCond_of_chains hB hc.complete hcl (fun e he => lchain_of_P_77 hB hl he)
      fun e he => lchain_of_P_77 (blockCond_op hB) hr (KaschCS.isLocalIdempotent_op he)
  have : IsArtinianRing Rᵐᵒᵖᵐᵒᵖ := (RingEquiv.opOp R).isArtinianRing
  exact P_19_of_eqCond (key R hB hl hr)
    (key Rᵐᵒᵖ (blockCond_op hB) hr (P_77.well_defined (RingEquiv.opOp R) hl))

/-- In a left dual ring (`l(r(L)) = L`), uniseriality of `eR` gives uniseriality of `Re`: left
ideals below `Re` are recovered from their right annihilators, which are determined by their
intersections with `eR`. -/
theorem lchain_of_dual (hd : IsLeftDualRing R) {e : R} (he : IsIdempotentElem e)
    (hc : LChain (op e)) : LChain e := by
  have hmemN : ∀ X : Ideal R, X ≤ Ideal.span {e} → ∀ y ∈ rAnn X,
      op (e * y) ∈ opIdeal (rAnn X) ⊓ Ideal.span {op e} := by
    intro X hX y hy
    refine ⟨fun a ha => ?_, Ideal.mem_span_singleton'.mpr ⟨op y, (op_mul _ _).symm⟩⟩
    rw [unop_op, ← mul_assoc, (TauCeti.mem_span_singleton_iff_mul_eq_self he).mp (hX ha)]
    exact hy a ha
  have htrans : ∀ X Y : Ideal R, X ≤ Ideal.span {e} → Y ≤ Ideal.span {e} →
      opIdeal (rAnn X) ⊓ Ideal.span {op e} ≤ opIdeal (rAnn Y) ⊓ Ideal.span {op e} → Y ≤ X := by
    intro X Y hX hY hle
    have hXY : rAnn X ≤ rAnn Y := by
      intro y hy
      have h1 : e * y ∈ rAnn Y := (hle (hmemN X hX y hy)).1
      have h2 : (1 - e) * y ∈ rAnn Y := fun b hb => by
        rw [← mul_assoc, mul_sub, mul_one, (TauCeti.mem_span_singleton_iff_mul_eq_self he).mp (hY hb),
          sub_self, zero_mul]
      have : y = e * y + (1 - e) * y := by rw [sub_mul, one_mul, add_sub_cancel]
      rw [this]; exact add_mem h1 h2
    calc Y = lAnn (rAnn Y) := (hd Y).symm
      _ ≤ lAnn (rAnn X) := lAnn_antitone hXY
      _ = X := hd X
  intro A B hA hB
  rcases hc _ _ (inf_le_right : opIdeal (rAnn A) ⊓ Ideal.span {op e} ≤ _)
    (inf_le_right : opIdeal (rAnn B) ⊓ Ideal.span {op e} ≤ _) with h | h
  · exact Or.inr (htrans A B hA hB h)
  · exact Or.inl (htrans B A hB hA h)

/-- **A two-sided Artinian left dual ring which is a right principal ideal ring is left serial.**
(Right serial comes from `P_77_left_of_isPrincipalIdealRing` on `Rᵐᵒᵖ`, and is transferred to the
left through the annihilator duality.) -/
theorem P_77_left_of_dual [IsArtinianRing R] [IsArtinianRing Rᵐᵒᵖ] [IsPrincipalIdealRing Rᵐᵒᵖ]
    (hd : IsLeftDualRing R) : P_77.left R := by
  obtain ⟨k, hk⟩ : IsNilpotent (Ring.jacobson R) := IsSemiprimaryRing.isNilpotent
  obtain ⟨n, c, hc, hcl⟩ := FaithPage.exists_completeOrthogonalIdempotents_isLocalIdempotent R
    IsSemiprimaryRing.isSemisimpleRing fun x hx => ⟨k, by
      have := Ideal.pow_mem_pow hx k
      rwa [hk, Submodule.zero_eq_bot, Ideal.mem_bot] at this⟩
  refine P_77_left_of_completeOrthogonalIdempotents hc fun i => lchain_of_dual hd (hc.idem i) ?_
  have hop := KaschCS.isLocalIdempotent_op (hcl i)
  exact chain_of_le_span Module.length_ne_top hop.isIdempotentElem
    (isMaximal_topKernel_of_isLocalIdempotent hop)

end Main

end PIRSerial

end DartLean
