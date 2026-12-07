module

public import DartLean.Slop.FPF.FPFDeltaStar
public import DartLean.Slop.FPF.FPFStronglyRegularTop
public import DartLean.Slop.Injectivity.PInjectiveSingular
public import DartLean.RingProperties.P_24.Def
public import DartLean.Slop.RingProperties.P_31.Def

@[expose] public section

universe u

namespace DartLean

/-! # FPF ∧ P-injective ⟹ self-injective, for good tops `R ⧸ J`

Left-handed throughout ("FPF" is `P_79.left`, "P-injective" is `P_95.left`).

Over a left P-injective ring `J(R) = Z(_R R)` (`singularIdeal_eq_jacobson_of_pInjective`).  The
self-injectivity proof is the *rotation* argument: for a f.g. essential extension `j : R ↪ M`
(Baer's criterion via `FPFDeltaStar.injective_of_forall_retraction`) the values `θ (j 1)`,
`θ : M → R`, form a right ideal `D`, and a retraction exists iff `D + J = R`.  Embed `M` in the
injective hull `E` of `R`, *rotate* it by extensions `ρ_k : E → E` of right multiplication by
finitely many `r_k`, and apply FPF to `M' = M + Σ ρ_k M`: `1 = Σ gᵢ(vᵢ)`.  With `dᵢ = gᵢ(1)`:

* every `r_k dᵢ` lies in `D` (`gᵢ ∘ ρ_k`);
* if every `dᵢ c ∈ J = Z` then `c ∈ Z = J` (each `gᵢ(·) c` kills an essential left ideal, since
  `R ≤ₑ M'`).

`RotationCondition R` packages what is then needed of `R ⧸ J`; it holds when `R ⧸ J` is
semisimple (`rotationCondition_of_isSemisimpleRing`: the `r_k` lift the matrix units of a
Wedderburn–Artin decomposition, and semisimple rings are semiprime).

## Main results

* `injective_of_rotationCondition`: left FPF ∧ left P-injective ∧ `RotationCondition R` ⟹ left
  self-injective.
* `injective_of_semilocal`: left FPF ∧ left P-injective ∧ semilocal ⟹ left self-injective.
* `injective_of_topStronglyRegular`: left FPF ∧ left P-injective ∧ `R ⧸ J` strongly regular ⟹
  left self-injective (via `FPFTopSR.injective_of_fpf`, `J = Z` supplied by P-injectivity).
-/

namespace FPFPInjTop

open MulOpposite

section Semisimple

variable {S : Type*} [Ring S]

/-- Over a division ring, `U e_ab V = 0` for all matrix units forces `U X V = 0` for all `X`
(entrywise `U_pa V_bq = 0`). -/
theorem matrix_mul_mul_eq_zero {D : Type*} [DivisionRing D] {m : ℕ}
    (U V : Matrix (Fin m) (Fin m) D) (h : ∀ a b, U * Matrix.single a b 1 * V = 0)
    (X : Matrix (Fin m) (Fin m) D) : U * X * V = 0 := by
  have key : ∀ p a b q, U p a * V b q = 0 := by
    intro p a b q
    have := congrFun (congrFun (h a b) p) q
    rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single a
      (fun c _ hc => by simp [hc]) (by simp)] at this
    simpa using this
  ext p q
  simp only [Matrix.mul_apply, Matrix.zero_apply, Finset.sum_mul]
  refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun a _ => ?_
  rcases mul_eq_zero.mp (key p a b q) with h0 | h0 <;> simp [h0]

/-- A semisimple ring has a finite *rotation set* `E`: `u e d = 0` for all `e ∈ E` forces
`u s d = 0` for all `s` (`E` = the matrix units of a Wedderburn–Artin decomposition). -/
theorem exists_finset_rotation [IsSemisimpleRing S] :
    ∃ E : Finset S, ∀ u d : S, (∀ e ∈ E, u * e * d = 0) → ∀ s, u * s * d = 0 := by
  classical
  obtain ⟨n, D, m, _, -, ⟨φ⟩⟩ := IsSemisimpleRing.exists_ringEquiv_pi_matrix_divisionRing S
  refine ⟨(Finset.univ : Finset (Σ i, Fin (m i) × Fin (m i))).image
    (fun x => φ.symm (Pi.single x.1 (Matrix.single x.2.1 x.2.2 1))), ?_⟩
  intro u d h s
  apply φ.injective
  rw [map_mul, map_mul, map_zero]
  funext i
  refine matrix_mul_mul_eq_zero _ _ (fun a b => ?_) _
  have := congrFun (congrArg φ (h _ (Finset.mem_image_of_mem _ (Finset.mem_univ ⟨i, a, b⟩)))) i
  simpa [map_mul] using this

/-- Semisimple rings are semiprime: `x S x = 0 ⟹ x = 0`. -/
theorem eq_zero_of_mul_mul_self [IsSemisimpleRing S] {x : S} (h : ∀ t, x * t * x = 0) :
    x = 0 := by
  obtain ⟨e, he, hspan⟩ := IsSemisimpleRing.ideal_eq_span_idempotent (Ideal.span {x})
  have hxe : x ∈ Ideal.span {e} := hspan ▸ Ideal.mem_span_singleton_self x
  have hex : e ∈ Ideal.span {x} := hspan ▸ Ideal.mem_span_singleton_self e
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hex
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hxe
  have he0 : e = 0 := by
    rw [← he.eq, ← ha, show a * x * (a * x) = a * (x * a * x) by simp only [mul_assoc], h,
      mul_zero]
  rw [← hb, he0, mul_zero]

/-- **The semisimple rotation lemma.**  `S` semisimple with rotation set `E`; `L` a right ideal
(a left ideal of `Sᵐᵒᵖ`) containing every `e dᵢ` (`e ∈ E`), where the `dᵢ` have zero right
annihilator.  Then `1 ∈ L`. -/
theorem one_mem_of_rotation [IsSemisimpleRing S] {E : Finset S}
    (hE : ∀ u d : S, (∀ e ∈ E, u * e * d = 0) → ∀ s, u * s * d = 0)
    {n : ℕ} (d : Fin n → S) (hd : ∀ c, (∀ i, d i * c = 0) → c = 0)
    (L : Ideal Sᵐᵒᵖ) (hL : ∀ i, ∀ e ∈ E, op (e * d i) ∈ L) : (1 : Sᵐᵒᵖ) ∈ L := by
  obtain ⟨f, hf, hLf⟩ := IsSemisimpleRing.ideal_eq_span_idempotent L
  have hε : unop f * unop f = unop f := by rw [← unop_mul, hf.eq]
  have hu : ∀ x : S, op x ∈ L → (1 - unop f) * x = 0 := by
    intro x hx
    rw [hLf, Ideal.mem_span_singleton'] at hx
    obtain ⟨a, ha⟩ := hx
    have hx' : x = unop f * unop a := by rw [← unop_op x, ← ha, unop_mul]
    rw [hx', ← mul_assoc, sub_mul, one_mul, hε, sub_self, zero_mul]
  have h1 : ∀ i s, (1 - unop f) * s * d i = 0 := fun i => hE _ _ fun e he => by
    rw [mul_assoc]; exact hu _ (hL i e he)
  have h2 : ∀ i, d i * (1 - unop f) = 0 := fun i => eq_zero_of_mul_mul_self fun t => by
    calc d i * (1 - unop f) * t * (d i * (1 - unop f))
        = d i * ((1 - unop f) * t * d i) * (1 - unop f) := by simp only [mul_assoc]
      _ = 0 := by rw [h1, mul_zero, zero_mul]
  have h3 : unop f = 1 := (sub_eq_zero.mp (hd _ h2)).symm
  have hf1 : (1 : Sᵐᵒᵖ) = f := by rw [← op_unop f, h3, op_one]
  rw [hf1, hLf]
  exact Ideal.mem_span_singleton_self f

end Semisimple

/-- **The rotation condition** on `R ⧸ J`, stated in `R`: there are finitely many `r_k` such that
any right ideal `L` (a left ideal of `Rᵐᵒᵖ`) containing all `r_k dᵢ`, for a finite family `dᵢ`
with "zero right annihilator modulo `J`", contains an element `≡ 1 (mod J)`. -/
def RotationCondition (R : Type u) [Ring R] : Prop :=
  ∃ r : Finset R, ∀ (n : ℕ) (d : Fin n → R) (L : Ideal Rᵐᵒᵖ),
    (∀ c, (∀ i, d i * c ∈ Ring.jacobson R) → c ∈ Ring.jacobson R) →
    (∀ i, ∀ k ∈ r, op (k * d i) ∈ L) → ∃ x, op x ∈ L ∧ 1 - x ∈ Ring.jacobson R

/-- A ring with semisimple `R ⧸ J` satisfies the rotation condition (lift a rotation set). -/
theorem rotationCondition_of_isSemisimpleRing {R : Type u} [Ring R]
    [IsSemisimpleRing (R ⧸ Ring.jacobson R)] : RotationCondition R := by
  classical
  let π : R →+* R ⧸ Ring.jacobson R := Ideal.Quotient.mk (Ring.jacobson R)
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  obtain ⟨E, hE⟩ := exists_finset_rotation (S := R ⧸ Ring.jacobson R)
  refine ⟨E.image (Function.surjInv hπ), fun n d L hd hL => ?_⟩
  let πop : Rᵐᵒᵖ →+* (R ⧸ Ring.jacobson R)ᵐᵒᵖ := RingHom.op π
  have hπop_apply : ∀ x : R, πop (op x) = op (π x) := fun _ => rfl
  have hπop : Function.Surjective πop := fun y =>
    ⟨op (Function.surjInv hπ (unop y)), by rw [hπop_apply, Function.surjInv_eq hπ, op_unop]⟩
  have key := one_mem_of_rotation hE (fun i => π (d i)) ?_ (L.map πop) ?_
  · rw [Ideal.mem_map_iff_of_surjective πop hπop] at key
    obtain ⟨y, hy, hy1⟩ := key
    refine ⟨unop y, by rwa [op_unop], ?_⟩
    have h1 : π (unop y) = 1 := by
      rw [← op_unop y, hπop_apply] at hy1
      exact op_injective (by rw [hy1, op_one])
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change π (1 - unop y) = 0
    rw [map_sub, map_one, h1, sub_self]
  · intro c hc
    obtain ⟨c, rfl⟩ := hπ c
    refine Ideal.Quotient.eq_zero_iff_mem.mpr (hd c fun i => ?_)
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change π (d i * c) = 0
    rw [map_mul]
    exact hc i
  · intro i e he
    have hk : Function.surjInv hπ e ∈ E.image (Function.surjInv hπ) :=
      Finset.mem_image_of_mem _ he
    have := Ideal.mem_map_of_mem πop (hL i _ hk)
    rwa [hπop_apply, map_mul, Function.surjInv_eq hπ] at this

section Core

variable {R : Type u} [Ring R]

/-- If `ι : R ↪ N` is essential and `φ : N → R` sends `ι 1` into the left singular ideal, then
`φ` lands in the left singular ideal: `ker φ` is essential, and `l(φ x)` is its preimage under
`r ↦ r • x`. -/
theorem isEssential_leftAnnihilator_apply {N : Type*} [AddCommGroup N] [Module R N]
    {ι : R →ₗ[R] N} (hι : Function.Injective ι) (hess : IsEssential (LinearMap.range ι))
    (φ : N →ₗ[R] R) (h1 : IsEssential (leftAnnihilator {φ (ι 1)})) (x : N) :
    IsEssential (leftAnnihilator {φ x}) := by
  have hιs : ∀ s : R, ι s = s • ι 1 := fun s => by rw [← map_smul, smul_eq_mul, mul_one]
  have hker : IsEssential (LinearMap.ker φ) := by
    refine isEssential_of_forall_exists_smul fun z hz => ?_
    obtain ⟨s, hs0, ⟨y, hy⟩⟩ :=
      exists_smul_mem_of_isEssentialIn (isEssentialIn_top_iff.mpr hess) Submodule.mem_top hz
    have hy0 : y ≠ 0 := by rintro rfl; exact hs0 (by rw [← hy, map_zero])
    obtain ⟨t, ht0, ht⟩ :=
      exists_smul_mem_of_isEssentialIn (isEssentialIn_top_iff.mpr h1) Submodule.mem_top hy0
    have hts : (t * s) • z = ι (t * y) := by rw [mul_smul, ← hy, ← map_smul, smul_eq_mul]
    refine ⟨t * s, ?_, ?_⟩
    · rw [hts]
      intro h0
      exact ht0 (by rw [smul_eq_mul]; exact hι (by rw [h0, map_zero]))
    · rw [LinearMap.mem_ker, hts, hιs, map_smul, smul_eq_mul]
      exact mem_leftAnnihilator_singleton.mp ht
  refine IsEssential.mono ?_ (essential_comap (LinearMap.toSpanSingleton R N x) hker)
  intro r hr
  rw [Submodule.mem_comap, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, map_smul,
    smul_eq_mul] at hr
  exact mem_leftAnnihilator_singleton.mpr hr

/-- Over a left P-injective ring, `J` is the left singular ideal, elementwise. -/
theorem mem_jacobson_iff_of_pInjective (hpi : P_95.left R) (x : R) :
    x ∈ Ring.jacobson R ↔ IsEssential (leftAnnihilator {x}) := by
  rw [← SetLike.mem_coe, ← singularIdeal_eq_jacobson_of_pInjective hpi, SetLike.mem_coe,
    mem_singularIdeal]

/-- **The rotation step.**  `R` left FPF and left P-injective, `j : R ↪ M` a f.g. essential
extension, `r` a finite set.  There are `d₁, …, dₙ` with every `r_k dᵢ = θ (j 1)` for some
`θ : M → R`, and `dᵢ c ∈ J` for all `i` only if `c ∈ J`. -/
theorem exists_family (hfpf : P_79.{u}.left R) (hpi : P_95.left R) (r : Finset R)
    {M : Type u} [AddCommGroup M] [Module R M] [Module.Finite R M] {j : R →ₗ[R] M}
    (hj : Function.Injective j) :
    ∃ (n : ℕ) (d : Fin n → R), (∀ i, ∀ k ∈ r, ∃ θ : M →ₗ[R] R, θ (j 1) = k * d i) ∧
      ∀ c, (∀ i, d i * c ∈ Ring.jacobson R) → c ∈ Ring.jacobson R := by
  classical
  obtain ⟨E, _, _, ι, hhull⟩ := exists_isInjectiveHull (R := R) R
  obtain ⟨h, hh⟩ := hhull.injective_module.out j hj ι
  have hρ : ∀ k : R, ∃ ρ : E →ₗ[R] E, ∀ x, ρ (ι x) = (ι ∘ₗ LinearMap.mulRight R k) x :=
    fun k => hhull.injective_module.out ι hhull.injective_map (ι ∘ₗ LinearMap.mulRight R k)
  choose ρ hρ using hρ
  have hιs : ∀ s : R, ι s = s • ι 1 := fun s => by rw [← map_smul, smul_eq_mul, mul_one]
  let M' : Submodule R E := LinearMap.range h ⊔ ⨆ k : r, LinearMap.range (ρ k ∘ₗ h)
  have hrange : ∀ g : M →ₗ[R] E, (LinearMap.range g).FG := fun g => by
    rw [LinearMap.range_eq_map]; exact (Module.Finite.fg_top).map g
  have hfg : M'.FG := (hrange h).sup (Submodule.fg_iSup _ fun k => hrange _)
  have hmem1 : ∀ m, h m ∈ M' := fun m => Submodule.mem_sup_left (LinearMap.mem_range_self h m)
  have hmemk : ∀ (k : r) (m : M), ρ k (h m) ∈ M' := fun k m => Submodule.mem_sup_right
    ((le_iSup (fun k : r => LinearMap.range (ρ k ∘ₗ h)) k) (LinearMap.mem_range_self _ m))
  have hιM' : ∀ x, ι x ∈ M' := fun x => by rw [← hh x]; exact hmem1 _
  let ι' : R →ₗ[R] M' := LinearMap.codRestrict M' ι hιM'
  have hι' : Function.Injective ι' := fun a b hab =>
    hhull.injective_map (congrArg Subtype.val hab)
  have hι'ess : IsEssential (LinearMap.range ι') := by
    refine IsEssential.mono ?_ (essential_comap M'.subtype hhull.essential_range)
    rintro x ⟨y, hy⟩
    exact ⟨y, Subtype.ext hy⟩
  have : Module.Finite R M' := Module.Finite.iff_fg.mpr hfg
  have : FaithfulSMul R M' := ⟨fun {r₁ r₂} hr => hhull.injective_map (by
    have := congrArg Subtype.val (hr (ι' 1))
    rw [hιs r₁, hιs r₂]
    exact this)⟩
  obtain ⟨n, g, hg⟩ := hfpf M' inferInstance inferInstance
  obtain ⟨v, hv⟩ := hg 1
  let gi : Fin n → M' →ₗ[R] R := fun i => g ∘ₗ LinearMap.single R (fun _ : Fin n => M') i
  refine ⟨n, fun i => gi i (ι' 1), fun i k hk => ?_, fun c hc => ?_⟩
  · let α : M →ₗ[R] M' := LinearMap.codRestrict M' (ρ k ∘ₗ h) (hmemk ⟨k, hk⟩)
    refine ⟨gi i ∘ₗ α, ?_⟩
    have hα : α (j 1) = k • ι' 1 := Subtype.ext (by
      change ρ k (h (j 1)) = k • ι 1
      rw [hh, hρ, LinearMap.comp_apply, LinearMap.mulRight_apply, one_mul, hιs])
    rw [LinearMap.comp_apply, hα, map_smul, smul_eq_mul]
  · have hsum : g v = ∑ i, gi i (v i) := by
      conv_lhs => rw [← Finset.univ_sum_single v]
      rw [map_sum]
      rfl
    have hc' : c = ∑ i, gi i (v i) * c := by rw [← Finset.sum_mul, ← hsum, hv, one_mul]
    rw [hc']
    refine Ideal.sum_mem _ fun i _ => (mem_jacobson_iff_of_pInjective hpi _).mpr ?_
    exact isEssential_leftAnnihilator_apply hι' hι'ess (LinearMap.mulRight R c ∘ₗ gi i)
      ((mem_jacobson_iff_of_pInjective hpi _).mp (hc i)) (v i)

/-- **Rotation form.**  Left FPF ∧ left P-injective ∧ the rotation condition ⟹ left
self-injective. -/
theorem injective_of_rotationCondition (hfpf : P_79.{u}.left R) (hpi : P_95.left R)
    (hrc : RotationCondition R) : Module.Injective R R := by
  obtain ⟨r, hr⟩ := hrc
  refine FPFDeltaStar.injective_of_forall_retraction fun M _ _ _ j hj _ => ?_
  obtain ⟨n, d, hθ, hd⟩ := exists_family hfpf hpi r hj
  let L : Ideal Rᵐᵒᵖ :=
    { carrier := {y | ∃ θ : M →ₗ[R] R, θ (j 1) = unop y}
      add_mem' := by
        rintro a b ⟨θa, ha⟩ ⟨θb, hb⟩
        exact ⟨θa + θb, by rw [LinearMap.add_apply, ha, hb, unop_add]⟩
      zero_mem' := ⟨0, by rw [LinearMap.zero_apply, unop_zero]⟩
      smul_mem' := by
        rintro c a ⟨θ, ha⟩
        refine ⟨LinearMap.mulRight R (unop c) ∘ₗ θ, ?_⟩
        rw [LinearMap.comp_apply, LinearMap.mulRight_apply, ha, smul_eq_mul, unop_mul] }
  obtain ⟨x, ⟨θ, hθx⟩, hx⟩ := hr n d L hd fun i k hk => hθ i k hk
  obtain ⟨u, hu⟩ : IsUnit x := by simpa using TauCeti.Ring.isUnit_one_sub_of_mem_jacobson hx
  refine ⟨LinearMap.toSpanSingleton R R (↑u⁻¹ : R) ∘ₗ θ, fun s => ?_⟩
  rw [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply,
    show j s = s • j 1 by rw [← map_smul, smul_eq_mul, mul_one], map_smul, hθx, unop_op, ← hu,
    smul_eq_mul, smul_eq_mul, mul_assoc, Units.mul_inv, mul_one]

/-- **R1 (left-handed).**  Semilocal ∧ left FPF ∧ left P-injective ⟹ left self-injective. -/
theorem injective_of_semilocal (h24 : P_24 R) (hfpf : P_79.{u}.left R) (hpi : P_95.left R) :
    Module.Injective R R := by
  have : IsArtinianRing (R ⧸ Ring.jacobson R) := h24
  have : IsSemisimpleRing (R ⧸ Ring.jacobson R) :=
    IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (Ring.jacobson_quotient_jacobson R)
  exact injective_of_rotationCondition hfpf hpi rotationCondition_of_isSemisimpleRing

/-- **R2 (left-handed core).**  Top regular ∧ `R ⧸ J` reduced ∧ left FPF ∧ left P-injective ⟹
left self-injective: `FPFTopSR.injective_of_fpf`, with `J = Z` from P-injectivity. -/
theorem injective_of_topStronglyRegular (h31 : P_31 R)
    (hred : ∀ a : R, a * a ∈ Ring.jacobson R → a ∈ Ring.jacobson R)
    (hfpf : P_79.{u}.left R) (hpi : P_95.left R) : Module.Injective R R := by
  refine FPFTopSR.injective_of_fpf hfpf (fun w hw => (mem_jacobson_iff_of_pInjective hpi w).mpr hw)
    (fun c hc => (mem_jacobson_iff_of_pInjective hpi c).mp hc) (fun a => ?_) hred
  obtain ⟨y, hy⟩ := h31 (Ideal.Quotient.mk _ a)
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨b, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_mul, ← hy, sub_self]

/-- "`R ⧸ J` reduced" (elementwise) passes to `Rᵐᵒᵖ`. -/
theorem mem_jacobson_of_mul_self_op
    (hred : ∀ a : R, a * a ∈ Ring.jacobson R → a ∈ Ring.jacobson R) (a : Rᵐᵒᵖ)
    (ha : a * a ∈ Ring.jacobson Rᵐᵒᵖ) : a ∈ Ring.jacobson Rᵐᵒᵖ := by
  rw [← op_unop a, TauCeti.Ring.op_mem_jacobson_mulOpposite_iff]
  rw [← op_unop a, ← op_mul, TauCeti.Ring.op_mem_jacobson_mulOpposite_iff] at ha
  exact hred _ ha

end Core

end FPFPInjTop

end DartLean
