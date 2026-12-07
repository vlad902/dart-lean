module

public import DartLean.Slop.ChainConditions.BezoutGoldieQuotient
public import DartLean.Slop.ChainConditions.SemisimpleLayerRep
public import DartLean.Slop.Injectivity.HullSemisimpleRep
public import DartLean.Slop.Regular.VonNeumannRegular
public import Mathlib.RingTheory.Length

@[expose] public section

/-! # Finite layers of a right Bézout left Goldie ring

Let `R` be right Bézout (`IsBezout Rᵐᵒᵖ`) and left Goldie, `P` its prime radical (nilpotent) and
`A = R ⧸ P`.  The main result is `layer_finite`: every layer `Pᵏ ⧸ Pᵏ⁺¹` has finite left uniform
dimension (used in `T_101326`).  The proof needs no localization of `R`:

* `exists_detect`: every `x ∈ Pʲ ∖ Pʲ⁺¹` has `x u ≠ 0` for some `u` with `Pʲ⁺¹ u = 0`.  Downward
  induction; the terminal case `x P ⊆ Pʲ⁺²` (`exists_detect_of_isTerm`) uses a complete orthogonal
  family of idempotents, LCC modulo `P`, whose images have simple rows in the semisimple classical
  right quotient ring `Q` of `A` (`exists_family`), the **row dichotomy** (`row_dichotomy`:
  the projective complement, with rank one supplied by cancellation of idempotents in `Q`,
  `rowSimple_of_equiv`, `exists_mul_eq_of_rowSimple`) and the centrality trick
  (`BezoutIdempotents.mul_comm_of_central_mod`) for the central block idempotent.
* `hasFiniteUniformDimension_quotient_of_detect` (general): a quotient `N ⧸ N'` all of whose
  nonzero elements are detected by right multiplications into `R` embeds in `R` by a single right
  multiplication; the uniform dimension of `N u` strictly grows when a right gcd absorbs a new
  detector (`hasIndepChain_succ_of_ker`, a nonsingularity argument over the semiprime left Goldie
  ring `R ⧸ I`).

Also `P_86_right_quotient`, `P_86_left_quotient` (`A` is semiprime Goldie on both sides).
-/

universe u

namespace DartLean

namespace BezoutLayerFinite

open MulOpposite

/-! ### Simple rows of a semisimple ring and cancellation -/

section RowSimple

variable {Q : Type*} [Ring Q]

/-- `E Q` is zero or a simple right ideal, stated elementwise: every nonzero `y ∈ E Q` generates
`E` on the right. -/
def RowSimple (E : Q) : Prop := ∀ y : Q, E * y = y → y ≠ 0 → ∃ q, y * q = E

/-- The right ideal `{y | E y = y}` (`= E Q` for idempotent `E`), as a `Qᵐᵒᵖ`-submodule of `Q`. -/
def rowSub (E : Q) : Submodule Qᵐᵒᵖ Q where
  carrier := {y | E * y = y}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    rw [mul_add, ha, hb]
  zero_mem' := by simp
  smul_mem' c y hy := by
    simp only [Set.mem_ofPred_eq] at *
    rw [MulOpposite.smul_eq_mul_unop, ← mul_assoc, hy]

theorem mem_rowSub {E y : Q} : y ∈ rowSub E ↔ E * y = y := Iff.rfl

theorem mem_rowSub_of_eq {E : Q} (hE : IsIdempotentElem E) (q : Q) : E * q ∈ rowSub E := by
  rw [mem_rowSub, ← mul_assoc, hE.eq]

theorem length_rowSub_le_one {E : Q} (h : RowSimple E) : Module.length Qᵐᵒᵖ (rowSub E) ≤ 1 := by
  by_cases h0 : rowSub E = ⊥
  · have : Subsingleton (rowSub E) := by
      rw [h0]; infer_instance
    rw [Module.length_eq_zero]; exact zero_le
  · have : IsSimpleModule Qᵐᵒᵖ (rowSub E) := by
      rw [isSimpleModule_iff_isAtom]
      refine ⟨h0, fun N hN => ?_⟩
      by_contra hN0
      obtain ⟨y, hyN, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN0
      obtain ⟨q, hq⟩ := h y (hN.le hyN) hy0
      have hEN : E ∈ N := by
        have := N.smul_mem (op q) hyN
        rwa [MulOpposite.smul_eq_mul_unop, unop_op, hq] at this
      refine hN.ne (le_antisymm hN.le fun z hz => ?_)
      have : z = op z • E := by
        rw [MulOpposite.smul_eq_mul_unop, unop_op]; exact (mem_rowSub.mp hz).symm
      rw [this]; exact N.smul_mem _ hEN
    rw [Module.length_eq_one]

theorem rowSimple_of_length_le_one {E : Q} (hE : IsIdempotentElem E)
    (h : Module.length Qᵐᵒᵖ (rowSub E) ≤ 1) : RowSimple E := by
  intro y hy hy0
  have hnt : Nontrivial (rowSub E) := ⟨⟨⟨y, hy⟩, 0, fun h' => hy0 (congrArg Subtype.val h')⟩⟩
  have h1 : Module.length Qᵐᵒᵖ (rowSub E) = 1 := by
    have := Module.length_pos (R := Qᵐᵒᵖ) (M := rowSub E)
    exact le_antisymm h (Order.one_le_iff_pos.mpr this)
  rw [Module.length_eq_one_iff, isSimpleModule_iff_isAtom] at h1
  have hspan : Qᵐᵒᵖ ∙ y ≤ rowSub E := (Submodule.span_singleton_le_iff_mem _ _).mpr hy
  have hne : Qᵐᵒᵖ ∙ y ≠ ⊥ := by
    rw [Ne, Submodule.span_singleton_eq_bot]; exact hy0
  have heq : Qᵐᵒᵖ ∙ y = rowSub E := by
    by_contra hne'
    exact hne (h1.2 _ (lt_of_le_of_ne hspan hne'))
  have hE' : E ∈ Qᵐᵒᵖ ∙ y := by rw [heq]; exact mem_rowSub.mpr hE.eq
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hE'
  exact ⟨unop a, by rw [← ha, MulOpposite.smul_eq_mul_unop]⟩

theorem isCompl_rowSub {E : Q} (hE : IsIdempotentElem E) : IsCompl (rowSub E) (rowSub (1 - E)) := by
  refine ⟨disjoint_iff.mpr (eq_bot_iff.mpr fun y ⟨h1, h2⟩ => ?_), codisjoint_iff.mpr
    (eq_top_iff.mpr fun y _ => ?_)⟩
  · change E * y = y at h1
    change (1 - E) * y = y at h2
    rw [Submodule.mem_bot, ← h2, sub_mul, one_mul, h1, sub_self]
  · have : y = E * y + (1 - E) * y := by rw [sub_mul, one_mul]; abel
    rw [this]
    exact Submodule.add_mem_sup (mem_rowSub_of_eq hE y) (mem_rowSub_of_eq hE.one_sub y)

/-- Left multiplication by `a`, as a `Qᵐᵒᵖ`-linear map. -/
def lmul (a : Q) : Q →ₗ[Qᵐᵒᵖ] Q where
  toFun y := a * y
  map_add' x y := mul_add a x y
  map_smul' c y := by simp only [MulOpposite.smul_eq_mul_unop, RingHom.id_apply, mul_assoc]

theorem length_rowSub_le {E F a b : Q} (hba : b * a = E) (hab : a * b = F) :
    Module.length Qᵐᵒᵖ (rowSub E) ≤ Module.length Qᵐᵒᵖ (rowSub F) := by
  let f : rowSub E →ₗ[Qᵐᵒᵖ] rowSub F :=
    ((lmul a).comp (rowSub E).subtype).codRestrict (rowSub F) fun y => by
      change F * (a * y) = a * y
      rw [← hab, mul_assoc, ← mul_assoc b, hba, mem_rowSub.mp y.property]
  refine Module.length_le_of_injective f fun y z hyz => ?_
  have h : a * (y : Q) = a * z := congrArg Subtype.val hyz
  apply Subtype.ext
  have hy := mem_rowSub.mp y.property
  have hz := mem_rowSub.mp z.property
  rw [← hy, ← hz]
  calc E * (y : Q) = b * (a * y) := by rw [← mul_assoc, hba]
    _ = E * z := by rw [h, ← mul_assoc, hba]

variable [IsSemisimpleRing Q]

theorem length_ne_top : Module.length Qᵐᵒᵖ Q ≠ ⊤ := by
  have : Module.Finite Qᵐᵒᵖ Q := ⟨⟨{1}, eq_top_iff.mpr fun y _ => by
    rw [Finset.coe_singleton, Submodule.mem_span_singleton]
    exact ⟨op y, by rw [MulOpposite.smul_eq_mul_unop, unop_op, one_mul]⟩⟩⟩
  exact Module.length_ne_top

omit [IsSemisimpleRing Q] in
theorem length_add {E : Q} (hE : IsIdempotentElem E) :
    Module.length Qᵐᵒᵖ (rowSub E) + Module.length Qᵐᵒᵖ (rowSub (1 - E)) =
      Module.length Qᵐᵒᵖ Q := by
  rw [← Module.length_prod, (Submodule.prodEquivOfIsCompl _ _ (isCompl_rowSub hE)).length_eq]

/-- **Cancellation in a semisimple ring.**  If `1 - E₁` and `1 - E₂` are equivalent idempotents
(`b a = 1 - E₁`, `a b = 1 - E₂`), then `E₁ Q` and `E₂ Q` have the same length; in particular if
`E₁ Q` is zero or simple, so is `E₂ Q`. -/
theorem rowSimple_of_equiv {E₁ E₂ a b : Q} (h₁ : IsIdempotentElem E₁) (h₂ : IsIdempotentElem E₂)
    (hba : b * a = 1 - E₁) (hab : a * b = 1 - E₂) (h : RowSimple E₁) : RowSimple E₂ := by
  refine rowSimple_of_length_le_one h₂ ((le_of_eq ?_).trans (length_rowSub_le_one h))
  have e1 : Module.length Qᵐᵒᵖ (rowSub (1 - E₁)) = Module.length Qᵐᵒᵖ (rowSub (1 - E₂)) := by
    exact le_antisymm (length_rowSub_le hba hab) (length_rowSub_le hab hba)
  have hfin := length_ne_top (Q := Q)
  have a1 := length_add h₁
  have a2 := length_add h₂
  rw [e1] at a1
  have hne : Module.length Qᵐᵒᵖ (rowSub (1 - E₂)) ≠ ⊤ := by
    intro htop; rw [htop, add_top] at a2; exact hfin a2.symm
  exact WithTop.add_right_cancel hne (a2.trans a1.symm)

omit [IsSemisimpleRing Q] in
/-- In a von Neumann regular ring an idempotent whose corner is a division ring (every nonzero
`c ∈ εQε` has a left inverse) has a simple row. -/
theorem rowSimple_of_hasCornerInverses (hreg : IsVonNeumannRegular Q) {ε : Q}
    (hε : IsIdempotentElem ε) (h : BezoutIdempotents.HasCornerInverses ε) : RowSimple ε := by
  intro y hy hy0
  obtain ⟨z, hz⟩ := hreg y
  set c := y * z * ε with hcdef
  have hεc : ε * c = c := by rw [hcdef, ← mul_assoc, ← mul_assoc, hy]
  have hcε : c * ε = c := by rw [hcdef, mul_assoc, hε.eq]
  have hc0 : c ≠ 0 := fun h0 => hy0 (by
    rw [hz]; calc y * z * y = y * z * (ε * y) := by rw [hy]
      _ = c * y := by rw [hcdef]; simp only [mul_assoc]
      _ = 0 := by rw [h0, zero_mul])
  obtain ⟨d, hd⟩ := h c (by rw [hεc, hcε]) hc0
  set d' := ε * d * ε with hd'def
  have hd' : d' * c = ε := by
    calc d' * c = ε * d * (ε * c) := by rw [hd'def]; simp only [mul_assoc]
      _ = ε := by rw [hεc, mul_assoc, hd, hε.eq]
  have hd'0 : d' ≠ 0 := fun h0 => hy0 (by
    rw [← hy, ← hd', h0, zero_mul, zero_mul])
  obtain ⟨d'', hd''⟩ := h d' (by rw [hd'def]; simp only [← mul_assoc, hε.eq]; rw [mul_assoc _ ε ε,
    hε.eq]) hd'0
  have h1 : d'' * ε = c := by rw [← hd', ← mul_assoc, hd'', hεc]
  have h2 : ε * d' = d' := by rw [hd'def, ← mul_assoc, ← mul_assoc, hε.eq]
  refine ⟨z * ε * d', ?_⟩
  calc y * (z * ε * d') = c * d' := by rw [hcdef]; simp only [mul_assoc]
    _ = d'' * ε * d' := by rw [h1]
    _ = ε := by rw [mul_assoc, h2, hd'']

omit [IsSemisimpleRing Q] in
/-- Simple rows are preserved by conjugation. -/
theorem RowSimple.conj {ε : Q} (h : RowSimple ε) (u : Qˣ) : RowSimple ((↑u⁻¹ : Q) * ε * u) := by
  intro y hy hy0
  have hy' : ε * ((u : Q) * y * ↑u⁻¹) = (u : Q) * y * ↑u⁻¹ := by
    conv_rhs => rw [← hy]
    simp only [mul_assoc, Units.mul_inv_cancel_left]
  obtain ⟨q, hq⟩ := h _ hy' (fun h0 => hy0 (by
    have : y = ↑u⁻¹ * ((u : Q) * y * ↑u⁻¹) * u := by simp [mul_assoc]
    rw [this, h0, mul_zero, zero_mul]))
  refine ⟨↑u⁻¹ * q * u, ?_⟩
  rw [← hq]
  simp [mul_assoc]

end RowSimple

section Rank

open GoldieSemiprime

variable {A : Type u} [Ring A] [OreLocalization.OreSet (nonZeroDivisors Aᵐᵒᵖ)]
  [IsSemisimpleRing (RightQuotient A)]

/-- **Rank one.**  Let `e, ε` be idempotents of `A` with `1 - e`, `1 - ε` equivalent and `κ e`
of simple row in the classical right quotient ring.  Then any two elements `α ≠ 0`, `β` of `ε A`
satisfy `β s = α c` with `s` regular. -/
theorem exists_mul_eq_of_rowSimple {e ε a b : A} (he : IsIdempotentElem e)
    (hε : IsIdempotentElem ε) (hba : b * a = 1 - e) (hab : a * b = 1 - ε)
    (hrow : RowSimple (κ e)) {α β : A} (hα : ε * α = α) (hα0 : α ≠ 0) (hβ : ε * β = β) :
    ∃ s ∈ nonZeroDivisors A, ∃ c, β * s = α * c := by
  have h2 : RowSimple (κ ε : RightQuotient A) :=
    rowSimple_of_equiv (he.map κ) (hε.map κ) (b := κ b) (a := κ a)
      (by rw [← map_mul, hba, map_sub, map_one]) (by rw [← map_mul, hab, map_sub, map_one]) hrow
  obtain ⟨q, hq⟩ := h2 (κ α) (by rw [← map_mul, hα]) (fun h0 => hα0 (κ_injective (by
    rw [h0, map_zero])))
  obtain ⟨c, s, hs, hcs⟩ := exists_mul_κ_eq (q * κ β)
  refine ⟨s, hs, c, κ_injective ?_⟩
  have hβ' : κ β = κ ε * κ β := by rw [← map_mul, hβ]
  calc κ (β * s) = κ ε * κ β * κ s := by rw [map_mul, ← hβ']
    _ = κ α * (q * κ β * κ s) := by rw [← hq]; simp only [mul_assoc]
    _ = κ (α * c) := by rw [hcs, map_mul]

end Rank

/-! ### A quotient detected by right multiplications has finite uniform dimension -/

section Detect

variable {R : Type u} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]
  {N : Type*} [AddCommGroup N] [Module R N]

/-- Independent chains pull back along an injective linear map. -/
theorem hasIndepChain_comap {f : M →ₗ[R] N} (hf : Function.Injective f) :
    ∀ {n : ℕ} {B : Submodule R N}, B ≤ LinearMap.range f → HasIndepChain n B →
      HasIndepChain n (B.comap f)
  | 0, _, _, _ => trivial
  | n + 1, B, hB, ⟨V, W, hV0, hVB, hWB, hd, hW⟩ => by
      refine ⟨V.comap f, W.comap f, ?_, Submodule.comap_mono hVB, Submodule.comap_mono hWB, ?_,
        hasIndepChain_comap hf (hWB.trans hB) hW⟩
      · intro h
        apply hV0
        rw [← Submodule.map_comap_eq_of_le (hVB.trans hB), h, Submodule.map_bot]
      · rw [Submodule.disjoint_def]
        intro x hxV hxW
        have : f x ∈ V ⊓ W := ⟨hxV, hxW⟩
        rw [disjoint_iff.mp hd, Submodule.mem_bot] at this
        exact hf (by rw [this, map_zero])

variable (I : TwoSidedIdeal R)

/-- **A surjection onto a torsion-free module with nonzero kernel loses uniform dimension.**  Let
`A = R ⧸ I` be semiprime left Goldie, `V ≤ M` a submodule killed by `I`, and `f : M → N` linear
with `V ⊓ ker f ≠ 0`, such that elements regular modulo `I` act injectively on `f(V)`.  Then an
independent chain of length `n` in `f(V)` gives one of length `n + 1` in `V`.

(A complement `C` of `K = V ⊓ ker f` in `V` maps injectively onto an essential submodule of
`f(V)`: for `v ∈ V` the left ideal `{r | r v ∈ K ⊕ C}` is essential modulo `I`, so it contains an
element regular modulo `I`, which acts injectively on `f(V)`.) -/
theorem hasIndepChain_succ_of_ker (h11 : P_11 (R ⧸ I.asIdeal)) (h86 : P_86.left (R ⧸ I.asIdeal))
    (V : Submodule R M) (f : M →ₗ[R] N) (hI : ∀ p ∈ I, ∀ v ∈ V, p • v = 0)
    (htf : ∀ c : R, Ideal.Quotient.mk I.asIdeal c ∈ nonZeroDivisors (R ⧸ I.asIdeal) →
      ∀ y ∈ V.map f, c • y = 0 → y = 0)
    (hker : V ⊓ LinearMap.ker f ≠ ⊥) {n : ℕ} (hn : HasIndepChain n (V.map f)) :
    HasIndepChain (n + 1) V := by
  set π : R →+* R ⧸ I.asIdeal := Ideal.Quotient.mk I.asIdeal with hπ
  have hπsurj : Function.Surjective π := Ideal.Quotient.mk_surjective
  have hπ0 : ∀ x : R, π x = 0 ↔ x ∈ I := fun x => by
    rw [hπ, Ideal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_asIdeal]
  have hns := Goldie.isLeftNonsingular_of_semiprime h11 h86.2
  set K := V ⊓ LinearMap.ker f with hKdef
  obtain ⟨C₀, hdisj, hess⟩ := exists_disjoint_sup_essential K
  set C := C₀ ⊓ V with hCdef
  have hKV : K ≤ V := inf_le_left
  have hCV : C ≤ V := inf_le_right
  have hKC : Disjoint K C := hdisj.mono_right inf_le_left
  -- `K ⊕ C` is essential in `V`
  have hessV : ∀ v ∈ V, v ≠ 0 → ∃ r : R, r • v ∈ K ⊔ C ∧ r • v ≠ 0 := by
    intro v hv hv0
    have hsp : (R ∙ v) ≠ ⊥ := by rwa [Ne, Submodule.span_singleton_eq_bot]
    obtain ⟨w, ⟨hwKC, hwv⟩, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hess _ hsp)
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hwv
    obtain ⟨k, hk, c, hc, hkc⟩ := Submodule.mem_sup.mp hwKC
    refine ⟨r, ?_, hw0⟩
    have hcV : c ∈ V := by
      have : c = r • v - k := by rw [← hkc]; abel
      rw [this]; exact V.sub_mem (V.smul_mem r hv) (hKV hk)
    rw [← hkc]; exact Submodule.add_mem_sup hk ⟨hc, hcV⟩
  -- `C` maps onto an essential submodule of `f(V)`
  have hessF : IsEssentialIn (C.map f) (V.map f) := by
    refine ⟨Submodule.map_mono hCV, fun L hL hL0 hcon => ?_⟩
    obtain ⟨y, hyL, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL0
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp (hL hyL)
    let Lr : Ideal R := Submodule.comap (LinearMap.toSpanSingleton R M v) (K ⊔ C)
    have hLr : IsEssential (Ideal.map π Lr) := by
      intro J hJ hJcon
      obtain ⟨k, hkJ, hk0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
      obtain ⟨k, rfl⟩ := hπsurj k
      by_cases hall : ∀ a : R, π a ∈ J → a • v ∈ K ⊔ C
      · have : π k ∈ Ideal.map π Lr ⊓ J :=
          ⟨Ideal.mem_map_of_mem π (show k • v ∈ K ⊔ C from hall k hkJ), hkJ⟩
        rw [hJcon, Submodule.mem_bot] at this
        exact hk0 this
      · push Not at hall
        obtain ⟨a, haJ, hav⟩ := hall
        have hav0 : a • v ≠ 0 := fun h0 => hav (h0 ▸ (K ⊔ C).zero_mem)
        obtain ⟨r, hr, hr0⟩ := hessV _ (V.smul_mem a hv) hav0
        have hb : π (r * a) ∈ Ideal.map π Lr ⊓ J := ⟨Ideal.mem_map_of_mem π (show (r * a) • v ∈ K ⊔ C
          by rw [mul_smul]; exact hr), by rw [map_mul]; exact Ideal.mul_mem_left J _ haJ⟩
        rw [hJcon, Submodule.mem_bot, hπ0] at hb
        exact hr0 (by rw [← mul_smul]; exact hI _ hb v hv)
    obtain ⟨c', hc'L, hc'reg⟩ := Goldie.exists_mem_nonZeroDivisors_of_isEssential h11 hns h86.1 hLr
    obtain ⟨c, hcL, rfl⟩ := (Ideal.mem_map_iff_of_surjective π hπsurj).mp hc'L
    have hcL' : c • v ∈ K ⊔ C := hcL
    obtain ⟨k, hk, d, hd, hkd⟩ := Submodule.mem_sup.mp hcL'
    have hfk : f k = 0 := hk.2
    have hcf : c • f v = f d := by rw [← map_smul, ← hkd, map_add, hfk, zero_add]
    have hne : c • f v ≠ 0 := fun h0 => hy0 (htf c hc'reg _ (hL hyL) h0)
    apply hne
    have : c • f v ∈ C.map f ⊓ L := ⟨hcf ▸ Submodule.mem_map_of_mem hd, L.smul_mem c hyL⟩
    rwa [hcon, Submodule.mem_bot] at this
  have h1 := hn.of_isEssentialIn hessF
  -- pull the chain back to `C`
  let g : C →ₗ[R] N := f.comp C.subtype
  have hg : Function.Injective g := by
    refine (injective_iff_map_eq_zero g).mpr fun c hc => Subtype.ext ?_
    have : (c : M) ∈ K ⊓ C := ⟨⟨hCV c.property, hc⟩, c.property⟩
    rw [disjoint_iff.mp hKC, Submodule.mem_bot] at this
    exact this
  have hmap : C.map f = (⊤ : Submodule R C).map g := by
    rw [Submodule.map_comp, Submodule.map_subtype_top]
  have h2 := hasIndepChain_comap hg (by rw [hmap]; exact LinearMap.map_le_range) h1
  rw [hmap, Submodule.comap_map_eq_of_injective hg] at h2
  have h3 : HasIndepChain n C := by
    have := h2.map C.injective_subtype
    rwa [Submodule.map_subtype_top] at this
  have h4 := HasIndepChain.add hKC (hasIndepChain_one_iff.mpr hker) h3
  rw [Nat.add_comm] at h4
  exact h4.mono (sup_le hKV hCV)

/-- **Finite uniform dimension of a layer detected by right multiplications.**  Let `R` be right
Bézout with finite left uniform dimension, `A = R ⧸ I` semiprime left Goldie, and elements regular
modulo `I` left cancellable in `R`.  Let `N' ≤ N` be left ideals with `I N ⊆ N'`, such that every
`x ∈ N ∖ N'` has `x u ≠ 0` for some `u` with `N' u = 0`.  Then `N ⧸ N'` has finite uniform
dimension: it embeds in `R` by `x ↦ x u` for a single such `u`.

(Choose `u` maximizing the uniform dimension of `N u`.  If `x u = 0` with `x ∉ N'`, pick `u'` with
`x u' ≠ 0` and a right gcd `g` of `u, u'`; then `N g → N u`, `y ↦ y p` (`u = g p`) has the
nonzero kernel element `x g`, so `N g` is strictly bigger (`hasIndepChain_succ_of_ker`).) -/
theorem hasFiniteUniformDimension_quotient_of_detect (hb : IsBezout Rᵐᵒᵖ)
    (h11 : P_11 (R ⧸ I.asIdeal)) (h86 : P_86.left (R ⧸ I.asIdeal))
    (hR : HasFiniteUniformDimension R R)
    (hcanc : ∀ c : R, Ideal.Quotient.mk I.asIdeal c ∈ nonZeroDivisors (R ⧸ I.asIdeal) →
      ∀ z : R, c * z = 0 → z = 0)
    (Nn Nn' : Ideal R) (hkill : ∀ p ∈ I, ∀ x ∈ Nn, p * x ∈ Nn')
    (hdet : ∀ x ∈ Nn, x ∉ Nn' → ∃ u, (∀ y ∈ Nn', y * u = 0) ∧ x * u ≠ 0) :
    HasFiniteUniformDimension R (↥Nn ⧸ Submodule.comap Nn.subtype Nn') := by
  classical
  let φ : R → (↥Nn →ₗ[R] R) := fun u => (LinearMap.mulRight R u).comp Nn.subtype
  have hφ : ∀ u (x : Nn), φ u x = x * u := fun _ _ => rfl
  set B := (udim R R).toNat with hB
  have hbound : ∀ u n, HasIndepChain n (LinearMap.range (φ u)) → n ≤ B := by
    intro u n hn
    have h := hasIndepChain_le_udim (hn.mono le_top)
    rw [udim_eq_toNat hR, ← hB] at h
    exact_mod_cast h
  let Sset : ℕ → Prop := fun n => ∃ u, (∀ y ∈ Nn', y * u = 0) ∧ HasIndepChain n (LinearMap.range (φ u))
  set n0 := Nat.findGreatest Sset B with hn0
  obtain ⟨u0, hu0, hch0⟩ : Sset n0 :=
    Nat.findGreatest_spec (P := Sset) (Nat.zero_le B)
      ⟨0, fun y _ => mul_zero y, hasIndepChain_zero _⟩
  have hker : ∀ x : Nn, (x : R) * u0 = 0 → (x : R) ∈ Nn' := by
    intro x hx0
    by_contra hxN
    obtain ⟨u1, hu1, hxu1⟩ := hdet x x.property hxN
    obtain ⟨g, p, q, s, t, hp, hq, hg⟩ := GoldieBezout.exists_right_gcd hb u0 u1
    have hgU : ∀ y ∈ Nn', y * g = 0 := fun y hy => by
      rw [hg, mul_add, ← mul_assoc, ← mul_assoc, hu0 y hy, hu1 y hy, zero_mul, zero_mul, add_zero]
    have hmap : (LinearMap.range (φ g)).map (LinearMap.mulRight R p) = LinearMap.range (φ u0) := by
      rw [← LinearMap.range_comp]
      congr 1
      ext y
      change (y : R) * g * p = y * u0
      rw [mul_assoc, ← hp]
    have hstep := hasIndepChain_succ_of_ker I h11 h86 (LinearMap.range (φ g))
      (LinearMap.mulRight R p) (fun p' hp' v hv => by
        obtain ⟨y, rfl⟩ := hv
        change p' * ((y : R) * g) = 0
        rw [← mul_assoc]; exact hgU _ (hkill p' hp' y y.property))
      (fun c hc y _ hcy => hcanc c hc y hcy)
      (by
        intro h0
        have hmem : (x : R) * g ∈ LinearMap.range (φ g) ⊓ LinearMap.ker (LinearMap.mulRight R p) :=
          ⟨⟨x, rfl⟩, by
            change (x : R) * g * p = 0
            rw [mul_assoc, ← hp, hx0]⟩
        rw [h0, Submodule.mem_bot] at hmem
        apply hxu1
        rw [hq, ← mul_assoc, hmem, zero_mul])
      (hmap ▸ hch0)
    have hle := hbound g _ hstep
    have := Nat.le_findGreatest (P := Sset) hle ⟨g, hgU, hstep⟩
    omega
  let F := (Submodule.comap Nn.subtype Nn').liftQ (φ u0) (fun y hy => hu0 _ hy)
  have hF : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot]
    exact Submodule.ker_liftQ_eq_bot _ _ _ fun y hy => hker y hy
  rw [← udim_lt_top_iff]
  exact (udim_le_of_injective hF).trans_lt (udim_lt_top_iff.mpr hR)

end Detect

/-! ### The layers of a right Bézout left Goldie ring -/

section Layers

open GoldieSemiprime BezoutIdempotents

variable {R : Type u} [Ring R]

/-- **`R ⧸ P` is semiprime right Goldie** for `R` left Goldie and right Bézout (through the
semisimple representation `HullSemisimpleRep.exists_rep_primeRadical`). -/
theorem P_86_right_quotient (hb : IsBezout Rᵐᵒᵖ) (hg : P_86.left R) :
    P_86.right (R ⧸ (primeRadical R).asIdeal) := by
  obtain ⟨T, _, _, φ, hφ⟩ := HullSemisimpleRep.exists_rep_primeRadical hg
  exact ⟨SemisimpleRep.P_85_right_quotient (ψ := φ) hφ hb,
    SemisimpleRep.wellFoundedGT_rightAnnihilator (ψ := φ) hφ⟩

/-- **`R ⧸ P` is semiprime left Goldie** for `R` left Goldie and right Bézout. -/
theorem P_86_left_quotient (hb : IsBezout Rᵐᵒᵖ) (hg : P_86.left R) :
    P_86.left (R ⧸ (primeRadical R).asIdeal) :=
  BezoutGoldieQuotient.P_86_left_quotient_of_P_86_right hb hg (P_86_right_quotient hb hg)

/-- `c Pᵏ⁺¹ = Pᵏ⁺¹` for `c` left cancellable modulo `P`. -/
theorem exists_mul_eq_of_mem_pow (hb : IsBezout Rᵐᵒᵖ) (hg : P_86.left R) {c : R}
    (hc : ∀ x, c * x ∈ primeRadical R → x ∈ primeRadical R) (k : ℕ) {z : R}
    (hz : z ∈ DartLean.Small.nilRad R ^ (k + 1)) : ∃ z' ∈ DartLean.Small.nilRad R ^ (k + 1), c * z' = z := by
  have : IsDedekindFiniteMonoid R := BezoutGoldieOre.isDedekindFiniteMonoid_of_P_85_left hg.1
  rw [Ideal.IsTwoSided.pow_succ] at hz ⊢
  refine Submodule.smul_induction_on hz (fun m hm n hn => ?_) (fun x y ⟨x', hx', hx⟩ ⟨y', hy', hy⟩ =>
    ⟨x' + y', Submodule.add_mem _ hx' hy', by rw [mul_add, hx, hy]⟩)
  obtain ⟨m', hm', rfl⟩ := BezoutGoldieOre.exists_mul_eq_of_mem hb (primeRadical R)
    (fun x hx => isNilpotent_of_mem_primeRadical hx) hc (TwoSidedIdeal.mem_asIdeal.mp hm)
  exact ⟨m' * n, Ideal.mul_mem_mul (TwoSidedIdeal.mem_asIdeal.mpr hm') hn,
    by rw [smul_eq_mul, mul_assoc]⟩

/-- An element left cancellable modulo `P` acts injectively on every layer `Pʲ ⧸ Pʲ⁺¹`. -/
theorem mem_pow_succ_of_mul_mem (hb : IsBezout Rᵐᵒᵖ) (hg : P_86.left R) {c : R}
    (hc : ∀ x, c * x ∈ primeRadical R → x ∈ primeRadical R) {j : ℕ} {y : R}
    (hcy : c * y ∈ DartLean.Small.nilRad R ^ (j + 1)) : y ∈ DartLean.Small.nilRad R ^ (j + 1) := by
  obtain ⟨z, hz, hcz⟩ := exists_mul_eq_of_mem_pow hb hg hc j hcy
  have : y - z = 0 := BezoutGoldieOre.eq_zero_of_mul_eq_zero hb hg (primeRadical R)
    (fun x hx => isNilpotent_of_mem_primeRadical hx) hc (by rw [mul_sub, hcz, sub_self])
  rw [sub_eq_zero.mp this]; exact hz

/-- A corner element `d ∈ eRe ∖ P` of an idempotent `e` which is LCC modulo `P` gives
`d + (1 - e)`, left cancellable modulo `P`. -/
theorem leftCanc_add_one_sub {e : R} (he : IsIdempotentElem e)
    (hL : ∀ c y : R, e * c * e = c → c ∉ primeRadical R → e * y = y → c * y ∈ primeRadical R →
      y ∈ primeRadical R)
    {d : R} (hd : e * d * e = d) (hdP : d ∉ primeRadical R) :
    ∀ y, (d + (1 - e)) * y ∈ primeRadical R → y ∈ primeRadical R := by
  set P := primeRadical R
  have hed : e * d = d := by rw [← hd, ← mul_assoc, ← mul_assoc, he.eq]
  have hfd : (1 - e) * d = 0 := by rw [sub_mul, one_mul, hed, sub_self]
  intro y hy
  have h1 : d * y ∈ P := by
    have := P.mul_mem_left e _ hy
    rwa [← mul_assoc, mul_add, hed, mul_sub, mul_one, he.eq, sub_self, add_zero] at this
  have h2 : (1 - e) * y ∈ P := by
    have := P.mul_mem_left (1 - e) _ hy
    rwa [← mul_assoc, mul_add, hfd, zero_add, he.one_sub.eq] at this
  have h3 : e * y ∈ P :=
    hL d (e * y) hd hdP (by rw [← mul_assoc, he.eq])
      (by rw [← mul_assoc, show d * e = d by rw [← hd, mul_assoc, he.eq]]; exact h1)
  have : y = e * y + (1 - e) * y := by rw [sub_mul, one_mul]; abel
  rw [this]; exact P.add_mem h3 h2

/-- `x` lies in `Pʲ` and `x P ⊆ Pʲ⁺²`: its class in the layer `Pʲ ⧸ Pʲ⁺¹` is killed by the first
layer. -/
def IsTerm (j : ℕ) (x : R) : Prop := x ∈ DartLean.Small.nilRad R ^ j ∧ ∀ p ∈ primeRadical R, x * p ∈ DartLean.Small.nilRad R ^ (j + 2)

theorem IsTerm.mul_left {j : ℕ} {x : R} (hx : IsTerm j x) (r : R) : IsTerm j (r * x) :=
  ⟨Ideal.mul_mem_left _ r hx.1, fun p hp => by rw [mul_assoc]; exact Ideal.mul_mem_left _ r (hx.2 p hp)⟩

variable [OreLocalization.OreSet (nonZeroDivisors (R ⧸ (primeRadical R).asIdeal)ᵐᵒᵖ)]
  [IsSemisimpleRing (RightQuotient (R ⧸ (primeRadical R).asIdeal))]

/-- **Row dichotomy** (the projective complement).  Let `e` be an idempotent whose
image in `A = R ⧸ P` has simple row in the classical right quotient ring.  If some `x ∈ e Pʲ ∖ Pʲ⁺¹`
has `x P ⊆ Pʲ⁺²`, then every `m ∈ e Pʲ` does.

Proof: a right gcd `γ` of `1 - e, x, m` gives `g = e γ` with `x, m ∈ g R`, and the idempotent
`ε = 1 - r₀ (1 - e) γ` (`1 - e = γ r₀`) with `g ε = g` and `1 - ε` equivalent to `1 - e`.  So
`x = g α`, `m = g β` with `α, β ∈ ε R`, and `ε̄` has simple row too (cancellation in the semisimple
quotient ring), whence `β v ≡ α u` modulo `P` with `v` regular modulo `P`.  Then
`m v ≡ x u (mod Pʲ⁺¹)` and `m P = m v P ⊆ x u P + Pʲ⁺² ⊆ Pʲ⁺²`. -/
theorem row_dichotomy (hb : IsBezout Rᵐᵒᵖ) (hg : P_86.left R) {e : R} (he : IsIdempotentElem e)
    (hrow : RowSimple (κ (Ideal.Quotient.mk (DartLean.Small.nilRad R) e))) {j : ℕ} {x m : R} (hx : IsTerm j x)
    (hex : e * x = x) (hx1 : x ∉ DartLean.Small.nilRad R ^ (j + 1)) (hm : m ∈ DartLean.Small.nilRad R ^ j) (hem : e * m = m) :
    IsTerm j m := by
  set π : R →+* R ⧸ DartLean.Small.nilRad R := Ideal.Quotient.mk (DartLean.Small.nilRad R) with hπ
  have hπ0 : ∀ y, π y = 0 ↔ y ∈ primeRadical R := fun y => by
    rw [hπ, Ideal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_asIdeal]
  refine ⟨hm, fun p hp => ?_⟩
  obtain ⟨γ, hdiv, a, hγ⟩ := exists_right_gcd_fintype hb ![1 - e, x, m]
  obtain ⟨r₀, h₀⟩ := hdiv 0
  obtain ⟨r₁, h₁⟩ := hdiv 1
  obtain ⟨r₂, h₂⟩ := hdiv 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons] at h₀ h₁ h₂
  rw [Fin.sum_univ_three] at hγ
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons] at hγ
  have hee : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]
  set g := e * γ with hgdef
  have hg' : g = x * a 1 + m * a 2 := by
    rw [hgdef, hγ, mul_add, mul_add, ← mul_assoc, hee, zero_mul, zero_add, ← mul_assoc, hex,
      ← mul_assoc, hem]
  have hgP : g ∈ DartLean.Small.nilRad R ^ j := by
    rw [hg']; exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hx.1) (Ideal.mul_mem_right _ _ hm)
  set w := r₀ * (1 - e) * γ with hwdef
  have hγr : γ * r₀ = 1 - e := h₀.symm
  have h3 : ∀ y, (1 - e) * ((1 - e) * y) = (1 - e) * y := fun y => by
    rw [← mul_assoc, he.one_sub.eq]
  have hww : w * w = w := by
    calc w * w = r₀ * (1 - e) * (γ * r₀) * (1 - e) * γ := by rw [hwdef]; simp only [mul_assoc]
      _ = w := by rw [hγr, hwdef]; simp only [mul_assoc, h3]
  set ε := 1 - w with hεdef
  have hε : IsIdempotentElem ε := (show IsIdempotentElem w from hww).one_sub
  have hgw : g * w = 0 := by
    calc g * w = e * (γ * r₀) * (1 - e) * γ := by rw [hgdef, hwdef]; simp only [mul_assoc]
      _ = 0 := by rw [hγr, hee, zero_mul, zero_mul]
  have hgε : g * ε = g := by rw [hεdef, mul_sub, mul_one, hgw, sub_zero]
  set α := ε * r₁
  set β := ε * r₂
  have hxα : x = g * α := by
    rw [← mul_assoc, hgε, hgdef, mul_assoc, ← h₁, hex]
  have hmβ : m = g * β := by
    rw [← mul_assoc, hgε, hgdef, mul_assoc, ← h₂, hem]
  have hαP : α ∉ primeRadical R := fun h => hx1 (by rw [hxα]; exact mem_pow_succ_of_mul_right (primeRadical R) hgP h)
  by_cases hβP : β ∈ primeRadical R
  · have : m ∈ DartLean.Small.nilRad R ^ (j + 1) := by rw [hmβ]; exact mem_pow_succ_of_mul_right (primeRadical R) hgP hβP
    exact mem_pow_succ_of_mul_right (primeRadical R) this hp
  -- rank one in `A`
  have hba : π ((1 - e) * γ) * π (r₀ * (1 - e)) = 1 - π e := by
    rw [← map_mul, show (1 - e) * γ * (r₀ * (1 - e)) = (1 - e) * (γ * r₀) * (1 - e) by
      simp only [mul_assoc], hγr, he.one_sub.eq, he.one_sub.eq, map_sub, map_one]
  have hab : π (r₀ * (1 - e)) * π ((1 - e) * γ) = 1 - π ε := by
    rw [← map_mul, hεdef, map_sub, map_one, sub_sub_cancel,
      show r₀ * (1 - e) * ((1 - e) * γ) = w by rw [hwdef]; simp only [mul_assoc, h3]]
  obtain ⟨s, hs, c, hsc⟩ := exists_mul_eq_of_rowSimple (he.map π) (hε.map π) hba hab hrow
    (α := π α) (β := π β) (by rw [← map_mul, ← mul_assoc, hε.eq])
    (fun h => hαP ((hπ0 α).mp h)) (by rw [← map_mul, ← mul_assoc, hε.eq])
  obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective s
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective c
  have hvu : β * v - α * u ∈ primeRadical R := by
    rw [← hπ0, map_sub, map_mul, map_mul]; exact sub_eq_zero.mpr hsc
  have hmx : m * v - x * u ∈ DartLean.Small.nilRad R ^ (j + 1) := by
    have key : m * v - x * u = g * (β * v - α * u) := by
      rw [hmβ, hxα]; simp only [mul_sub, mul_assoc]
    rw [key]
    exact mem_pow_succ_of_mul_right (primeRadical R) hgP hvu
  have hvc : ∀ y, v * y ∈ primeRadical R → y ∈ primeRadical R := fun y hy => by
    rw [← hπ0] at hy ⊢
    rw [map_mul] at hy
    exact hs.1 _ hy
  obtain ⟨p', hp', hvp⟩ := exists_mul_eq_of_mem_pow hb hg hvc 0
    (z := p) (by rw [zero_add, Submodule.pow_one]; exact TwoSidedIdeal.mem_asIdeal.mpr hp)
  rw [zero_add, Submodule.pow_one] at hp'
  have hp'P : p' ∈ primeRadical R := TwoSidedIdeal.mem_asIdeal.mp hp'
  have : m * p = (m * v - x * u) * p' + x * (u * p') := by
    rw [← hvp, sub_mul]; simp only [mul_assoc]; abel
  rw [this]
  exact Ideal.add_mem _ (mem_pow_succ_of_mul_right (primeRadical R) hmx hp'P)
    (hx.2 _ ((primeRadical R).mul_mem_left u p' hp'P))

/-- **An LCC family with simple rows**: a complete orthogonal family of idempotents of `R`, each
LCC modulo `P`, whose images in the classical right quotient ring of `A = R ⧸ P` have simple
rows (lifts of conjugates of diagonal matrix units, as in
`BezoutGoldieQuotient.P_86_left_quotient_of_P_86_right`). -/
theorem exists_family [IsDedekindFiniteMonoid (RightQuotient (R ⧸ DartLean.Small.nilRad R))] (hb : IsBezout Rᵐᵒᵖ) :
    ∃ (ι : Type u) (_ : Fintype ι) (e : ι → R), CompleteOrthogonalIdempotents e ∧
      (∀ k, ∀ c y : R, e k * c * e k = c → c ∉ primeRadical R → e k * y = y →
        c * y ∈ primeRadical R → y ∈ primeRadical R) ∧
      ∀ k, RowSimple (κ (Ideal.Quotient.mk (DartLean.Small.nilRad R) (e k))) := by
  classical
  set π : R →+* R ⧸ DartLean.Small.nilRad R := Ideal.Quotient.mk (DartLean.Small.nilRad R) with hπ
  have hπ0 : ∀ y, π y = 0 ↔ y ∈ primeRadical R := fun y => by
    rw [hπ, Ideal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_asIdeal]
  obtain ⟨ι, _, ε, hε, hεc⟩ :=
    exists_completeOrthogonalIdempotents_hasCornerInverses (R := RightQuotient (R ⧸ DartLean.Small.nilRad R))
  obtain ⟨s, hs, hx⟩ := exists_common_denom_right Finset.univ ε
  obtain ⟨u, hf⟩ := exists_conj_eq κ (BezoutGoldieQuotient.exists_right_gcd_quotient hb (DartLean.Small.nilRad R)) hε
    (isUnit_κ hs) (fun k => hx k (Finset.mem_univ k))
  choose f hf using hf
  have hfco : CompleteOrthogonalIdempotents f :=
    (CompleteOrthogonalIdempotents.map_injective_iff κ κ_injective).mp (by
      have : (κ ∘ f) = fun k => (↑u⁻¹ : RightQuotient _) * ε k * (u : RightQuotient _) := funext hf
      rw [this]; exact BezoutGoldieQuotient.completeOrthogonalIdempotents_conj hε u)
  have hLCC : ∀ k, IsLCC (f k) := fun k => isLCC_of_conj κ κ_injective (hεc k) u (hf k)
  obtain ⟨e, he, hef⟩ := CompleteOrthogonalIdempotents.lift_of_isNilpotent_ker π
    (fun x hx => isNilpotent_of_mem_primeRadical ((hπ0 x).mp hx)) hfco
    (fun k => Ideal.Quotient.mk_surjective (f k))
  have hef' : ∀ k, π (e k) = f k := fun k => congrFun hef k
  refine ⟨ι, inferInstance, e, he, fun k c y hc hcP hy hcy => ?_, fun k => ?_⟩
  · rw [← hπ0] at hcP hcy ⊢
    rw [map_mul] at hcy
    refine hLCC k (π c) (π y) ?_ hcP ?_ hcy
    · rw [← hef', ← map_mul, ← map_mul, hc]
    · rw [← hef', ← map_mul, hy]
  · rw [hef' k, hf k]
    exact (rowSimple_of_hasCornerInverses (isVonNeumannRegular_of_isSemisimpleRing _)
      (hε.idem k) (hεc k)).conj u

/-- **Terminal elements are detected by a central idempotent** (block decomposition).
If `x ∈ Pʲ ∖ Pʲ⁺¹` has `x P ⊆ Pʲ⁺²`, then `x u ≠ 0` for some `u` with `Pʲ⁺¹ u = 0`.

Proof: let `G` be the set of rows `k` of an LCC family with simple rows such that `e_k y ∉ Pʲ⁺¹`
for some such `y`.  By `row_dichotomy` each row `k ∈ G` has `e_k Pʲ` terminal, so
`e_k Pʲ⁺¹ ⊆ e_k Pʲ⁺²` and hence `e_k Pʲ⁺¹ = 0`.  `G` is closed under `e_l R e_k ⊄ P` (LCC corner
elements act injectively on the layers), a symmetric relation, so `E = Σ_G e_k` is central modulo
`P`, hence central (`BezoutIdempotents.mul_comm_of_central_mod`).  Then `Pʲ⁺¹ E = 0` and
`x E = E x ∉ Pʲ⁺¹`, since `(1 - E) x ∈ Pʲ⁺¹`. -/
theorem exists_detect_of_isTerm [IsDedekindFiniteMonoid (R ⧸ DartLean.Small.nilRad R)] (hb : IsBezout Rᵐᵒᵖ)
    (hg : P_86.left R) {ι : Type*} [Fintype ι] {e : ι → R} (he : CompleteOrthogonalIdempotents e)
    (hL : ∀ k, ∀ c y : R, e k * c * e k = c → c ∉ primeRadical R → e k * y = y →
        c * y ∈ primeRadical R → y ∈ primeRadical R)
    (hrow : ∀ k, RowSimple (κ (Ideal.Quotient.mk (DartLean.Small.nilRad R) (e k))))
    {j : ℕ} {x : R} (hx : IsTerm j x) (hx1 : x ∉ DartLean.Small.nilRad R ^ (j + 1)) :
    ∃ u, (∀ y ∈ DartLean.Small.nilRad R ^ (j + 1), y * u = 0) ∧ x * u ≠ 0 := by
  classical
  have hidem : ∀ k, e k * e k = e k := fun k => (he.idem k).eq
  have hidem' : ∀ k X, e k * (e k * X) = e k * X := fun k X => by rw [← mul_assoc, hidem]
  obtain ⟨h, hh⟩ := FisherNil.isNilpotent_of_goldie hg (DartLean.Small.nilRad R)
    (fun x hx => isNilpotent_of_mem_primeRadical (TwoSidedIdeal.mem_asIdeal.mp hx))
  rw [Ideal.zero_eq_bot] at hh
  have h11 : P_11 (R ⧸ DartLean.Small.nilRad R) := MarkovMaxPICore.P_11_quotient_primeRadical
  have hsemi : ∀ a : R, (∀ r, a * r * a ∈ primeRadical R) → a ∈ primeRadical R := fun a ha => by
    rw [← TwoSidedIdeal.mem_asIdeal, ← Ideal.Quotient.eq_zero_iff_mem]
    refine h11 _ fun r => ?_
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
    rw [← map_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_asIdeal]
    exact ha r
  let G : ι → Prop := fun k => ∃ y, IsTerm j y ∧ e k * y ∉ DartLean.Small.nilRad R ^ (j + 1)
  -- rows in `G` kill `Pʲ⁺¹`
  have hzero : ∀ k, G k → ∀ z ∈ DartLean.Small.nilRad R ^ (j + 1), e k * z = 0 := by
    rintro k ⟨y, hy, hky⟩ z hz
    have hterm : ∀ m ∈ DartLean.Small.nilRad R ^ j, e k * m = m → IsTerm j m := fun m hm hem =>
      row_dichotomy hb hg (he.idem k) (hrow k) (hy.mul_left (e k)) (hidem' k y) hky hm hem
    have step1 : ∀ z ∈ DartLean.Small.nilRad R ^ (j + 1), e k * z ∈ DartLean.Small.nilRad R ^ (j + 2) := by
      intro z hz
      rw [Ideal.IsTwoSided.pow_add, Submodule.pow_one] at hz
      refine Submodule.mul_induction_on hz (fun a ha b hb' => ?_)
        (fun a b ha hb' => by rw [mul_add]; exact Ideal.add_mem _ ha hb')
      rw [← mul_assoc]
      exact (hterm _ (Ideal.mul_mem_left _ _ ha) (hidem' k a)).2 b
        (TwoSidedIdeal.mem_asIdeal.mp hb')
    have step2 : ∀ t, ∀ z ∈ DartLean.Small.nilRad R ^ (j + 1 + t), e k * z ∈ DartLean.Small.nilRad R ^ (j + 2 + t) := by
      intro t z hz
      rw [Ideal.IsTwoSided.pow_add] at hz
      rw [Ideal.IsTwoSided.pow_add]
      refine Submodule.mul_induction_on hz (fun a ha b hb' => ?_)
        (fun a b ha hb' => by rw [mul_add]; exact Ideal.add_mem _ ha hb')
      rw [← mul_assoc]; exact Ideal.mul_mem_mul (step1 a ha) hb'
    have step3 : ∀ n, e k * z ∈ DartLean.Small.nilRad R ^ (j + 1 + n) := by
      intro n
      induction n with
      | zero => exact Ideal.mul_mem_left _ _ hz
      | succ n ih =>
        rw [← hidem' k z]
        have := step2 n _ ih
        rwa [show j + 2 + n = j + 1 + (n + 1) by omega] at this
    have hle : DartLean.Small.nilRad R ^ (j + 1 + h) ≤ DartLean.Small.nilRad R ^ h := Ideal.pow_le_pow_right (by omega)
    have := hle (step3 h)
    rwa [hh, Submodule.mem_bot] at this
  -- `G` is closed under `e_l R e_k ⊄ P`
  have hmove : ∀ k l r, G k → e l * r * e k ∉ primeRadical R → G l := by
    rintro k l r ⟨y, hy, hky⟩ hc
    obtain ⟨r'', hr''⟩ : ∃ r'', e l * r * e k * r'' * (e l * r * e k) ∉ primeRadical R := by
      by_contra hcon
      push Not at hcon
      exact hc (hsemi _ hcon)
    have hdP : e k * r'' * (e l * r * e k) ∉ primeRadical R := fun hd => hr'' (by
      have : e l * r * e k * r'' * (e l * r * e k) = e l * r * (e k * r'' * (e l * r * e k)) := by
        simp only [mul_assoc]
      rw [this]; exact (primeRadical R).mul_mem_left _ _ hd)
    have hd : e k * (e k * r'' * (e l * r * e k)) * e k = e k * r'' * (e l * r * e k) := by
      simp only [mul_assoc, hidem, hidem']
    have hcanc := leftCanc_add_one_sub (he.idem k) (hL k) hd hdP
    refine ⟨r * e k * y, hy.mul_left (r * e k), fun hmem => hky ?_⟩
    refine mem_pow_succ_of_mul_mem hb hg hcanc ?_
    have : (e k * r'' * (e l * r * e k) + (1 - e k)) * (e k * y) =
        e k * r'' * (e l * (r * e k * y)) := by
      rw [add_mul, sub_mul, one_mul, hidem', sub_self, add_zero]
      simp only [mul_assoc, hidem']
    rw [this]
    exact Ideal.mul_mem_left _ _ hmem
  have hsym : ∀ k l r, e k * r * e l ∉ primeRadical R → ∃ r', e l * r' * e k ∉ primeRadical R := by
    intro k l r hr
    by_contra hcon
    push Not at hcon
    apply hr
    refine hsemi _ fun r' => ?_
    have : e k * r * e l * r' * (e k * r * e l) = e k * r * (e l * r' * e k) * (r * e l) := by
      simp only [mul_assoc]
    rw [this]
    exact (primeRadical R).mul_mem_right _ _ ((primeRadical R).mul_mem_left _ _ (hcon r'))
  set E := ∑ k ∈ Finset.univ.filter G, e k with hEdef
  have hEidem : IsIdempotentElem E := he.toOrthogonalIdempotents.isIdempotentElem_sum
  have hcomp : 1 - E = ∑ k ∈ Finset.univ.filter (fun k => ¬ G k), e k := by
    rw [← he.complete, ← Finset.sum_filter_add_sum_filter_not Finset.univ G, hEdef,
      add_sub_cancel_left]
  have hexp : ∀ (s t : Finset ι) (r : R), (∑ k ∈ s, e k) * r * (∑ l ∈ t, e l) =
      ∑ k ∈ s, ∑ l ∈ t, e k * r * e l := by
    intro s t r
    rw [Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
  have hcent : ∀ r, E * r - r * E ∈ primeRadical R := by
    intro r
    have h1 : E * r * (1 - E) ∈ primeRadical R := by
      rw [hcomp, hEdef, hexp]
      refine sum_mem fun k hk => sum_mem fun l hl => ?_
      rw [Finset.mem_filter] at hk hl
      by_contra hkl
      obtain ⟨r', hr'⟩ := hsym k l r hkl
      exact hl.2 (hmove k l r' hk.2 hr')
    have h2 : (1 - E) * r * E ∈ primeRadical R := by
      rw [hcomp, hEdef, hexp]
      refine sum_mem fun k hk => sum_mem fun l hl => ?_
      rw [Finset.mem_filter] at hk hl
      by_contra hx
      exact hk.2 (hmove l k r hl.2 hx)
    have : E * r - r * E = E * r * (1 - E) - (1 - E) * r * E := by
      simp only [mul_sub, sub_mul, mul_one, one_mul, mul_assoc]; abel
    rw [this]; exact (primeRadical R).sub_mem h1 h2
  have hEc := mul_comm_of_central_mod hb (primeRadical R) hh hEidem hcent
  have hEz : ∀ z ∈ DartLean.Small.nilRad R ^ (j + 1), E * z = 0 := by
    intro z hz
    rw [hEdef, Finset.sum_mul]
    exact Finset.sum_eq_zero fun k hk => hzero k (Finset.mem_filter.mp hk).2 z hz
  refine ⟨E, fun y hy => by rw [← hEc]; exact hEz y hy, fun hxE => hx1 ?_⟩
  have h1 : (1 - E) * x ∈ DartLean.Small.nilRad R ^ (j + 1) := by
    rw [hcomp, Finset.sum_mul]
    refine sum_mem fun k hk => ?_
    by_contra hkx
    exact (Finset.mem_filter.mp hk).2 ⟨x, hx, hkx⟩
  have : x = E * x + (1 - E) * x := by rw [sub_mul, one_mul]; abel
  rw [this, hEc, hxE, zero_add]
  exact h1

end Layers

section Final

open GoldieSemiprime BezoutIdempotents

variable {R : Type u} [Ring R]

/-- **Every layer is detected by right multiplications into `R`.**  In a right Bézout left Goldie
ring, every `x ∈ Pʲ ∖ Pʲ⁺¹` has `x u ≠ 0` for some `u` with `Pʲ⁺¹ u = 0`.

Downward induction on `j`: if `x p ∉ Pʲ⁺²` for some `p ∈ P`, take `u = p v` with `v` detecting
`x p`; otherwise `x` is terminal and `exists_detect_of_isTerm` applies. -/
theorem exists_detect (hb : IsBezout Rᵐᵒᵖ) (hg : P_86.left R) (j : ℕ) {x : R}
    (hx : x ∈ DartLean.Small.nilRad R ^ j) (hx1 : x ∉ DartLean.Small.nilRad R ^ (j + 1)) :
    ∃ u, (∀ y ∈ DartLean.Small.nilRad R ^ (j + 1), y * u = 0) ∧ x * u ≠ 0 := by
  have h11 : P_11 (R ⧸ DartLean.Small.nilRad R) := MarkovMaxPICore.P_11_quotient_primeRadical
  have h86r := P_86_right_quotient hb hg
  let := oreSetRight h11 h86r
  have := isSemisimpleRing_rightQuotient h11 h86r
  have := isDedekindFiniteMonoid_rightQuotient h11 h86r
  have : IsDedekindFiniteMonoid (R ⧸ DartLean.Small.nilRad R) := ⟨fun {a b} hab => κ_injective (by
    rw [map_mul, map_one]; exact mul_eq_one_symm (by rw [← map_mul, hab, map_one]))⟩
  obtain ⟨ι, _, e, he, hL, hrow⟩ := exists_family hb
  obtain ⟨h, hh⟩ := FisherNil.isNilpotent_of_goldie hg (DartLean.Small.nilRad R)
    (fun x hx => isNilpotent_of_mem_primeRadical (TwoSidedIdeal.mem_asIdeal.mp hx))
  rw [Ideal.zero_eq_bot] at hh
  have key : ∀ n j, h ≤ j + 1 + n → ∀ x ∈ DartLean.Small.nilRad R ^ j, x ∉ DartLean.Small.nilRad R ^ (j + 1) →
      ∃ u, (∀ y ∈ DartLean.Small.nilRad R ^ (j + 1), y * u = 0) ∧ x * u ≠ 0 := by
    intro n
    induction n with
    | zero =>
      intro j hj x _ hx1
      refine ⟨1, fun y hy => ?_, ?_⟩
      · have : y ∈ DartLean.Small.nilRad R ^ h := Ideal.pow_le_pow_right (by omega) hy
        rw [hh, Submodule.mem_bot] at this
        rw [this, zero_mul]
      · rw [mul_one]
        rintro rfl
        exact hx1 (Submodule.zero_mem _)
    | succ n ih =>
      intro j hj x hx hx1
      by_cases hX : ∀ p ∈ primeRadical R, x * p ∈ DartLean.Small.nilRad R ^ (j + 2)
      · exact exists_detect_of_isTerm hb hg he hL hrow ⟨hx, hX⟩ hx1
      · push Not at hX
        obtain ⟨p, hp, hxp⟩ := hX
        obtain ⟨v, hv, hxv⟩ := ih (j + 1) (by omega) (x * p)
          (mem_pow_succ_of_mul_right _ hx hp) hxp
        refine ⟨p * v, fun y hy => ?_, by rwa [← mul_assoc]⟩
        rw [← mul_assoc]
        exact hv _ (mem_pow_succ_of_mul_right _ hy hp)
  exact key h j (by omega) x hx hx1

/-- **The layers `Pᵏ ⧸ Pᵏ⁺¹` of a right Bézout left Goldie ring have finite left uniform
dimension**: each embeds in `R` by `x ↦ x u` for a single `u`
with `Pᵏ⁺¹ u = 0` (`exists_detect`, `hasFiniteUniformDimension_quotient_of_detect`). -/
theorem layer_finite (hb : IsBezout Rᵐᵒᵖ) (hg : P_86.left R) (k : ℕ) :
    HasFiniteUniformDimension R
      (↥(DartLean.Small.nilRad R ^ k) ⧸ Submodule.comap (DartLean.Small.nilRad R ^ k).subtype (DartLean.Small.nilRad R ^ (k + 1))) := by
  have h11 : P_11 (R ⧸ DartLean.Small.nilRad R) := MarkovMaxPICore.P_11_quotient_primeRadical
  refine hasFiniteUniformDimension_quotient_of_detect (primeRadical R) hb h11
    (P_86_left_quotient hb hg) hg.1 (fun c hc z hcz => ?_) _ _ (fun p hp x hx => ?_)
    (fun x hx hx1 => exists_detect hb hg k hx hx1)
  · refine BezoutGoldieOre.eq_zero_of_mul_eq_zero hb hg (primeRadical R)
      (fun x hx => isNilpotent_of_mem_primeRadical hx) (fun y hy => ?_) hcz
    rw [← TwoSidedIdeal.mem_asIdeal, ← Ideal.Quotient.eq_zero_iff_mem] at hy ⊢
    rw [map_mul] at hy
    exact hc.1 _ hy
  · rw [Ideal.IsTwoSided.pow_succ]
    exact Ideal.mul_mem_mul (TwoSidedIdeal.mem_asIdeal.mpr hp) hx

end Final

end BezoutLayerFinite

end DartLean
