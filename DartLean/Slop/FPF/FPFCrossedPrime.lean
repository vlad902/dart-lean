module

public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.ChainConditions.InvertibleIdealLenagan
public import DartLean.Slop.ChainConditions.ReducedRankNilpotent
public import DartLean.Slop.FPF.FPFNiceIdeals
public import DartLean.Slop.FPF.FPFOneSidedHereditary
public import DartLean.Slop.FPF.FPFOreGraph
public import DartLean.Slop.FPF.LeftPIRRightFPFPrime
public import DartLean.Slop.Injectivity.BimoduleRegular
public import DartLean.Slop.Injectivity.VRingNoetherian
public import DartLean.Slop.RingProperties.P_9.Def
public import DartLean.Slop.RingTheorems.T_30

@[expose] public section

/-! # Prime left Noetherian right FPF rings are right Noetherian

The main result is `P_64_right`. The first part gives the Ore condition for the elements regular
modulo a prime ideal, the second studies the powers of a maximal ideal, and the third concludes. -/

universe u

namespace DartLean.CrossedPrime

section Ore

/-! ## Prime left Noetherian right FPF rings: bounded, regular, Ore

Let `R` be a prime left Noetherian ring that is right FPF (`CrossedPrime.Hyp`).

* `Hyp.bounded`: an essential right ideal contains `R x` for some `x ≠ 0`.
* `Hyp.regular_of_isRegMod`: for a proper two-sided ideal `M`, an element regular modulo `M` is
  regular in `R`.
* `Hyp.exists_ore`: for a proper prime ideal `M`, the set of elements regular modulo `M` satisfies
  the left Ore condition in `R`.
-/

open MulOpposite NilRank

variable {R : Type u} [Ring R]

/-- The standing hypotheses: `R` is prime, left Noetherian and right FPF. -/
structure Hyp (R : Type u) [Ring R] : Prop where
  prime : P_9 R
  noeth : P_64.left R
  fpf : P_79.{u}.right R

/-- A nonzero two-sided ideal of a prime left Noetherian ring contains a regular element. -/
theorem Hyp.exists_regular (h : Hyp R) (I : Ideal R) [I.IsTwoSided] (hI : I ≠ ⊥) :
    ∃ c ∈ I, c ∈ nonZeroDivisors R :=
  Goldie.exists_mem_nonZeroDivisors_of_isEssential_of_isNoetherianRing
    (Goldie.semiprime_of_prime h.prime) h.noeth
    (Goldie.isEssential_of_prime h.prime (fun _ ha r => Ideal.mul_mem_right r I ha) hI)

/-- A prime left Noetherian ring is right nonsingular: a nonzero right singular ideal would
contain a regular element. -/
theorem Hyp.right_nonsingular [Nontrivial R] (h : Hyp R) : P_73.right R := by
  intro x hx
  let I : Ideal R :=
    { carrier := {r | op r ∈ singularIdeal Rᵐᵒᵖ}
      add_mem' := fun ha hb => by
        simpa only [Set.mem_ofPred_eq, op_add] using (singularIdeal Rᵐᵒᵖ).add_mem ha hb
      zero_mem' := by
        simpa only [Set.mem_ofPred_eq, op_zero] using (singularIdeal Rᵐᵒᵖ).zero_mem
      smul_mem' := fun c r hr => by
        simpa only [Set.mem_ofPred_eq, smul_eq_mul, op_mul] using
          (singularIdeal Rᵐᵒᵖ).mul_mem_right _ (op c) hr }
  have : I.IsTwoSided := ⟨fun {a} b ha => by
    change op (a * b) ∈ singularIdeal Rᵐᵒᵖ
    rw [op_mul]
    exact (singularIdeal Rᵐᵒᵖ).mul_mem_left (op b) _ ha⟩
  by_contra hx0
  have hxI : x.unop ∈ I := by
    change op x.unop ∈ singularIdeal Rᵐᵒᵖ
    rw [op_unop]
    exact mem_singularIdeal.mpr hx
  have hI : I ≠ ⊥ := fun hbot => hx0 (by
    rw [hbot, Submodule.mem_bot] at hxI
    exact unop_injective hxI)
  obtain ⟨d, hdI, hd⟩ := h.exists_regular I hI
  have hess : IsEssential (leftAnnihilator {op d}) := mem_singularIdeal.mp hdI
  have hbot : leftAnnihilator {op d} = ⊥ := (Submodule.eq_bot_iff _).mpr fun y hy => by
    rw [mem_leftAnnihilator_singleton] at hy
    have : d * y.unop = 0 := by
      rw [← op_inj, op_mul, op_unop, op_zero]
      exact hy
    exact unop_injective (hd.1 _ this)
  rw [hbot] at hess
  exact hess ⊤ top_ne_bot (bot_inf_eq _)

/-- **Right boundedness**: an essential right ideal contains `R x` for some `x ≠ 0`. -/
theorem Hyp.bounded [Nontrivial R] (h : Hyp R) (E : Ideal Rᵐᵒᵖ) (hE : IsEssential E) :
    ∃ x : R, x ≠ 0 ∧ ∀ r : R, op (r * x) ∈ E :=
  LPIRFPFPrime.exists_core h.fpf h.right_nonsingular E hE

/-- If the left annihilator of `c` lies in a proper two-sided ideal `M`, then `c R` contains a
nonzero two-sided ideal.  Otherwise `R ⧸ c R` is faithful and its trace lies in `M`. -/
theorem Hyp.exists_ideal_le_mul (h : Hyp R) {M : Ideal R} [M.IsTwoSided] (hM : M ≠ ⊤)
    {c : R} (hc : ∀ x, x * c = 0 → x ∈ M) :
    ∃ K : Ideal R, K.IsTwoSided ∧ K ≠ ⊥ ∧ ∀ x ∈ K, ∃ b, x = c * b := by
  -- the largest two-sided ideal inside `c R`
  let K : Ideal R :=
    { carrier := {x | ∀ r : R, ∃ b, r * x = c * b}
      add_mem' := fun {x y} hx hy r => by
        obtain ⟨a, ha⟩ := hx r
        obtain ⟨b, hb⟩ := hy r
        exact ⟨a + b, by rw [mul_add, mul_add, ha, hb]⟩
      zero_mem' := fun r => ⟨0, by simp⟩
      smul_mem' := fun s x hx r => by
        simpa only [smul_eq_mul, mul_assoc] using hx (r * s) }
  have : K.IsTwoSided := ⟨fun {x} s hx r => by
    obtain ⟨a, ha⟩ := hx r
    exact ⟨a * s, by rw [← mul_assoc, ha, mul_assoc]⟩⟩
  refine ⟨K, this, fun hbot => hM ((Ideal.eq_top_iff_one M).mpr ?_), fun x hx => by
    simpa using hx 1⟩
  obtain ⟨n, x, y, hy, hsum⟩ := FPFSocle.exists_one_eq_sum (R := Rᵐᵒᵖ) h.fpf
    (Ideal.span {op c}) (fun x hx => by
      have : x.unop ∈ K := fun r => by
        obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp (hx (op r))
        exact ⟨a.unop, by simpa using (congrArg unop ha).symm⟩
      rw [hbot, Submodule.mem_bot] at this
      exact unop_injective this)
  have hyM (k : Fin n) : (y k).unop ∈ M := by
    refine hc _ ?_
    simpa using congrArg unop (hy k (op c) (Ideal.mem_span_singleton_self _))
  have := congrArg unop hsum
  rw [unop_one, Finset.unop_sum] at this
  rw [← this]
  exact M.sum_mem fun k _ => Ideal.mul_mem_right _ _ (hyM k)

/-- Both factors of a regular product are regular. -/
theorem Hyp.regular_of_mul (h : Hyp R) {a b : R} (hab : a * b ∈ nonZeroDivisors R) :
    a ∈ nonZeroDivisors R ∧ b ∈ nonZeroDivisors R :=
  have : IsNoetherianRing R := h.noeth
  GoldieBezout.mem_nonZeroDivisors_of_mul (Goldie.semiprime_of_prime h.prime)
    (T_10 (R := R) h.noeth).2 GoldieQuotient.hasFiniteUniformDimension_of_isNoetherianRing hab

/-- An element whose left annihilator lies in a proper two-sided ideal is regular. -/
theorem Hyp.regular_of_leftAnnihilator (h : Hyp R) {M : Ideal R} [M.IsTwoSided] (hM : M ≠ ⊤)
    {c : R} (hc : ∀ x, x * c = 0 → x ∈ M) : c ∈ nonZeroDivisors R := by
  obtain ⟨K, _, hK, hKc⟩ := h.exists_ideal_le_mul hM hc
  obtain ⟨d, hdK, hd⟩ := h.exists_regular K hK
  obtain ⟨b, rfl⟩ := hKc d hdK
  exact (h.regular_of_mul hd).1

/-- An element regular modulo a proper two-sided ideal is regular. -/
theorem Hyp.regular_of_isRegMod (h : Hyp R) {M : Ideal R} [M.IsTwoSided] (hM : M ≠ ⊤)
    {c : R} (hc : IsRegMod M c) : c ∈ nonZeroDivisors R :=
  h.regular_of_leftAnnihilator hM fun x hx => hc.2 x (hx ▸ M.zero_mem)

/-- A prime left Noetherian ring `A` has a finite-dimensional irreducible representation which
is faithful, in which regular elements act invertibly, and such that a left ideal with zero common
kernel contains a regular element: the simple module of the Goldie quotient ring. -/
private theorem exists_faithful_test {A : Type u} [Ring A] [Nontrivial A] [IsNoetherianRing A]
    (hprime : ∀ a b : A, (∀ r : A, a * r * b = 0) → a = 0 ∨ b = 0) :
    ∃ t : CrossedFPFOre.Test A, Function.Injective t.π ∧
      ∀ L : Ideal A, (∀ v : t.V, (∀ a ∈ L, t.π a v = 0) → v = 0) →
        ∃ s ∈ L, s ∈ nonZeroDivisors A := by
  have hsemi := Goldie.semiprime_of_prime hprime
  let := GoldieQuotient.oreSet hsemi
  have := GoldieQuotient.isSimpleRing hprime
  have := GoldieQuotient.isSemisimpleRing hsemi
  have := GoldieQuotient.isArtinianRing hsemi
  obtain ⟨n, _, D, _, ⟨e⟩⟩ := IsSimpleRing.exists_ringEquiv_matrix_divisionRing
    (OreLocalization (nonZeroDivisors A) A)
  have : Module.Finite Dᵐᵒᵖ D :=
    ⟨⟨{1}, eq_top_iff.mpr fun x _ => by
      simpa using Submodule.mem_span_singleton.mpr ⟨op x, by simp⟩⟩⟩
  -- `Q ≃ Mₙ(D)` acting on the columns `Dⁿ`
  let f : Matrix (Fin n) (Fin n) D ≃+* Module.End Dᵐᵒᵖ (Fin n → D) :=
    (RingEquiv.moduleEndSelfOp D).mapMatrix.trans (CrossedFPFOre.Test.endVec Dᵐᵒᵖ D n)
  let ρ : OreLocalization (nonZeroDivisors A) A ≃+* Module.End Dᵐᵒᵖ (Fin n → D) := e.trans f
  let π : A →+* Module.End Dᵐᵒᵖ (Fin n → D) := ρ.toRingHom.comp GoldieQuotient.ι
  have hf (X : Matrix (Fin n) (Fin n) D) (v : Fin n → D) : f X v = X.mulVec v := rfl
  have hirr : ∀ W : Submodule Dᵐᵒᵖ (Fin n → D), (∀ a : A, ∀ v ∈ W, π a v ∈ W) →
      W = ⊥ ∨ W = ⊤ := by
    intro W hW
    -- invariance under `A` gives invariance under `Q`
    have hQ (q : OreLocalization (nonZeroDivisors A) A) : ∀ v ∈ W, ρ q v ∈ W := by
      intro v hv
      obtain ⟨a, s, hsq⟩ := GoldieQuotient.exists_mul_eq q
      have hinj : Function.Injective ((π (s : A)).restrict (hW (s : A))) := by
        have hu : IsUnit (π (s : A)) := (GoldieQuotient.isUnit_ι s).map ρ
        intro x y hxy
        exact Subtype.ext (((Module.End.isUnit_iff _).mp hu).injective (congrArg Subtype.val hxy))
      obtain ⟨w, hw⟩ := LinearMap.surjective_of_injective hinj ⟨π a v, hW a v hv⟩
      have hw' : π (s : A) w = π a v := congrArg Subtype.val hw
      have : ρ q v = w := by
        refine ((Module.End.isUnit_iff _).mp ((GoldieQuotient.isUnit_ι s).map ρ)).injective ?_
        change (ρ (GoldieQuotient.ι (s : A)) * ρ q) v = π (s : A) w
        rw [← map_mul, hsq, hw']
        rfl
      rw [this]
      exact w.property
    refine or_iff_not_imp_left.mpr fun hbot => eq_top_iff.mpr fun v _ => ?_
    obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hw0
    have := hQ (e.symm (Matrix.of fun i k => if k = j then v i * (w j)⁻¹ else 0)) w hwW
    have hv : ρ (e.symm (Matrix.of fun i k => if k = j then v i * (w j)⁻¹ else 0)) w = v := by
      change f (e (e.symm _)) w = v
      rw [e.apply_symm_apply, hf]
      funext i
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      exact inv_mul_cancel_right₀ hj _
    rwa [hv] at this
  refine ⟨{ D := Dᵐᵒᵖ, V := Fin n → D, π := π, irreducible := hirr },
    ρ.injective.comp GoldieQuotient.ι_injective, fun L hL => ?_⟩
  -- `Q L = Q e` for an idempotent `e`, and `1 - e` lands in the common kernel of `L`
  obtain ⟨p, hp, hJ⟩ := IsSemisimpleRing.ideal_eq_span_idempotent (GoldieQuotient.extend L)
  have hρ : ρ (1 - p) = 0 := by
    refine LinearMap.ext fun w => hL _ fun a ha => ?_
    have haJ : GoldieQuotient.ι a ∈ Ideal.span {p} := hJ ▸ GoldieQuotient.ι_mem_extend ha
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp haJ
    have : GoldieQuotient.ι a * (1 - p) = 0 := by
      rw [← hy, mul_sub, mul_one, mul_assoc, hp.eq, sub_self]
    change (ρ (GoldieQuotient.ι a) * ρ (1 - p)) w = 0
    rw [← map_mul, this, map_zero]
    rfl
  have hp1 : p = 1 := (sub_eq_zero.mp (ρ.injective (hρ.trans (map_zero ρ).symm))).symm
  have h1 : (1 : OreLocalization (nonZeroDivisors A) A) ∈ GoldieQuotient.extend L := by
    rw [hJ, hp1]
    exact Ideal.mem_span_singleton_self 1
  obtain ⟨s, c, hcL, hsc⟩ := GoldieQuotient.mem_extend.mp h1
  rw [mul_one] at hsc
  exact ⟨c, hcL, GoldieQuotient.ι_injective hsc ▸ s.property⟩

/-- **The left Ore condition** for the elements regular modulo a proper prime ideal `M`. -/
theorem Hyp.exists_ore (h : Hyp R) {M : Ideal R} [M.IsTwoSided]
    (hMp : Lenagan.IsPrimeTS M) (hM : M ≠ ⊤) (r : R) {c : R} (hc : IsRegMod M c) :
    ∃ s, IsRegMod M s ∧ ∃ a, s * r = a * c := by
  have : IsNoetherianRing R := h.noeth
  have : Nontrivial (R ⧸ M) := Ideal.Quotient.nontrivial_iff.mpr hM
  have : IsNoetherianRing (R ⧸ M) :=
    isNoetherianRing_of_surjective R _ (Ideal.Quotient.mk M) Ideal.Quotient.mk_surjective
  have hprime : ∀ x y : R ⧸ M, (∀ r, x * r * y = 0) → x = 0 ∨ y = 0 := by
    intro x y hxy
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    simp only [Ideal.Quotient.eq_zero_iff_mem]
    exact hMp x y fun r => Ideal.Quotient.eq_zero_iff_mem.mp
      (by simpa only [map_mul] using hxy (Ideal.Quotient.mk M r))
  obtain ⟨t, hinj, hreg⟩ := exists_faithful_test hprime
  -- the representation of `R` through `R ⧸ M`
  let t' : CrossedFPFOre.Test R :=
    { D := t.D, V := t.V, π := t.π.comp (Ideal.Quotient.mk M)
      irreducible := fun W hW => t.irreducible W fun a v hv => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
        exact hW a v hv }
  have hker (x : R) : t'.π x = 0 ↔ x ∈ M := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    exact map_eq_zero_iff t.π hinj
  have hcreg := h.regular_of_isRegMod hM hc
  have hℓ : t'.LeftRegular c := fun y hy => (hker y).mpr (hc.2 y ((hker _).mp hy))
  obtain ⟨s, hsL, hs⟩ := hreg ((CrossedFPFOre.colon r c).map (Ideal.Quotient.mk M))
    fun v hv => CrossedFPFOre.colon_kernel_of_leftRegular h.fpf t' hcreg.1 hℓ r fun x hx =>
      hv _ (Ideal.mem_map_of_mem _ hx)
  obtain ⟨x, hx, rfl⟩ :=
    (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hsL
  obtain ⟨a, ha⟩ := CrossedFPFOre.mem_colon.mp hx
  refine ⟨x, ⟨fun y hy => ?_, fun y hy => ?_⟩, a, ha⟩
  · rw [← Ideal.Quotient.eq_zero_iff_mem] at hy ⊢
    exact hs.1 _ (by rwa [← map_mul])
  · rw [← Ideal.Quotient.eq_zero_iff_mem] at hy ⊢
    exact hs.2 _ (by rwa [← map_mul])

end Ore

section Layers

/-! ## Prime left Noetherian right FPF rings: powers of a maximal ideal

Let `R` be a prime left Noetherian ring that is right FPF, and let `M` be a two-sided ideal with
`R ⧸ M` simple.  Write `C(M)` for the elements regular modulo `M`; it is a left Ore set of regular
elements (`Hyp.exists_ore`, `Hyp.regular_of_isRegMod`).  No localization at `C(M)` is formed: `sat`
plays the role of extending a left ideal to the localization and contracting it.

* `Hyp.exists_left_inv`, `Hyp.isSemisimpleRing_quotient`: `R ⧸ M` is simple Artinian.  For
  `c ∈ C(M)` the ideal `c R` contains an ideal `K ≠ 0`.  The maps `K → R` which are left
  multiplications by fractions `s⁻¹ a`, modulo those with `s⁻¹ a ∈ R + s⁻¹ M`, form a Noetherian
  left `R`-module on which `R ⧸ M` acts from the right.  There `c` acts injectively and kills the
  class of `c⁻¹`.
* `Hyp.eq_bot_of_le_sat_mul`: Nakayama's lemma for `C(M)`.
* `Hyp.exists_common_multiple`: an Ore equation `u b = w s` with `u ≡ 1 mod M`, from the trace of
  a right FPF ring and the descending chain condition in `R ⧸ M`.
* `Hyp.exists_uniformizer`: if `M ≠ 0`, some `p ∈ M` generates `M` as a right ideal modulo `M²`.
* `Hyp.exists_pow_le`: a power of `M` lies in the saturation of any nonzero ideal.
* `Hyp.isArtinian_op_quotient_pow`: `R ⧸ Mᵏ` is right Artinian.
-/

open MulOpposite NilRank

variable {R : Type u} [Ring R] {M : Ideal R} [M.IsTwoSided]

/-! ### Elements regular modulo `M` -/

theorem ne_top_of_isSimpleRing (hs : IsSimpleRing (R ⧸ M)) : M ≠ ⊤ :=
  Ideal.Quotient.nontrivial_iff.mp (isSimpleRing_iff_isTwoSided_imp.mp hs).1

theorem isPrimeTS_of_isSimpleRing (hs : IsSimpleRing (R ⧸ M)) : Lenagan.IsPrimeTS M :=
  CrossedFPF.isPrimeTS_of_le_or_eq_top fun _ _ => CrossedFPF.le_or_eq_top_of_isSimpleRing hs

/-- Regularity modulo `M` only depends on the class modulo `M`. -/
theorem isRegMod_of_sub_mem {c d : R} (hc : IsRegMod M c) (hcd : c - d ∈ M) : IsRegMod M d := by
  refine ⟨fun x hx => hc.1 x ?_, fun x hx => hc.2 x ?_⟩
  · simpa [sub_mul] using M.add_mem (M.mul_mem_right x hcd) hx
  · simpa [mul_sub] using M.add_mem (M.mul_mem_left x hcd) hx

theorem isRegMod_of_one_sub_mem {u : R} (hu : 1 - u ∈ M) : IsRegMod M u :=
  isRegMod_of_sub_mem (isRegMod_one M) hu

/-- The Ore condition with a numerator in `M`. -/
theorem Hyp.exists_ore_mem (h : Hyp R) (hs : IsSimpleRing (R ⧸ M)) {m : R} (hm : m ∈ M) {c : R}
    (hc : IsRegMod M c) : ∃ s, IsRegMod M s ∧ ∃ a ∈ M, s * m = a * c := by
  obtain ⟨s, hsr, a, ha⟩ :=
    h.exists_ore (isPrimeTS_of_isSimpleRing hs) (ne_top_of_isSimpleRing hs) m hc
  exact ⟨s, hsr, a, hc.2 a (ha ▸ M.mul_mem_left s hm), ha⟩

/-- **Elements regular modulo `M` are left invertible modulo `M`.** -/
theorem Hyp.exists_left_inv (h : Hyp R) (hs : IsSimpleRing (R ⧸ M)) {c : R}
    (hc : IsRegMod M c) : ∃ r, 1 - r * c ∈ M := by
  have hMp := isPrimeTS_of_isSimpleRing hs
  have hM := ne_top_of_isSimpleRing hs
  have : IsNoetherianRing R := h.noeth
  obtain ⟨K, _, hK, hKc⟩ := h.exists_ideal_le_mul hM fun x hx => hc.2 x (hx ▸ M.zero_mem)
  obtain ⟨d, hdK, hd⟩ := h.exists_regular K hK
  -- the maps `K → R` given by fractions with denominator in `C(M)`
  let H : Submodule R (K → R) :=
    { carrier := {f | ∃ s, IsRegMod M s ∧ ∃ a, ∀ y : K, s * f y = a * y}
      zero_mem' := ⟨1, isRegMod_one M, 0, fun y => by simp⟩
      add_mem' := by
        rintro f g ⟨s, hs, a, ha⟩ ⟨t, ht, b, hb⟩
        obtain ⟨u, hu, v, huv⟩ := h.exists_ore hMp hM s ht
        refine ⟨u * s, hu.mul hs, u * a + v * b, fun y => ?_⟩
        rw [Pi.add_apply, mul_add, mul_assoc, ha, huv, mul_assoc, hb, add_mul,
          mul_assoc, mul_assoc]
      smul_mem' := by
        rintro r f ⟨s, hs, a, ha⟩
        obtain ⟨u, hu, v, huv⟩ := h.exists_ore hMp hM r hs
        refine ⟨u, hu, v * a, fun y => ?_⟩
        rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc, huv, mul_assoc, ha, mul_assoc] }
  -- those given by fractions in `R + C(M)⁻¹ M`
  let N : Submodule R H :=
    { carrier := {f | ∃ s, IsRegMod M s ∧ ∃ r, ∃ m ∈ M, ∀ y : K, s * f.val y = (s * r + m) * y}
      zero_mem' := ⟨1, isRegMod_one M, 0, 0, M.zero_mem, fun y => by simp⟩
      add_mem' := by
        rintro f g ⟨s, hs, r, m, hm, ha⟩ ⟨t, ht, r', m', hm', hb⟩
        obtain ⟨u, hu, v, huv⟩ := h.exists_ore hMp hM s ht
        refine ⟨u * s, hu.mul hs, r + r', u * m + v * m',
          M.add_mem (M.mul_mem_left u hm) (M.mul_mem_left v hm'), fun y => ?_⟩
        have h1 : u * s * f.val y = u * (s * r + m) * y := by rw [mul_assoc, ha, mul_assoc]
        have h2 : u * s * g.val y = v * (t * r' + m') * y := by
          rw [huv, mul_assoc, hb, mul_assoc]
        have h3 : v * (t * r') = u * s * r' := by rw [huv, mul_assoc]
        change u * s * (f.val y + g.val y) = _
        rw [mul_add, h1, h2, ← add_mul, mul_add, mul_add, h3]
        noncomm_ring
      smul_mem' := by
        rintro r f ⟨s, hs, r', m, hm, ha⟩
        obtain ⟨u, hu, v, huv⟩ := h.exists_ore hMp hM r hs
        refine ⟨u, hu, r * r', v * m, M.mul_mem_left v hm, fun y => ?_⟩
        change u * (r * f.val y) = _
        rw [← mul_assoc, huv, mul_assoc, ha, ← mul_assoc, mul_add, ← mul_assoc, ← mul_assoc, huv] }
  have hadd (f : H) (x y : K) : f.val (x + y) = f.val x + f.val y := by
    obtain ⟨s, hs, a, ha⟩ := f.property
    refine sub_eq_zero.mp ((h.regular_of_isRegMod hM hs).1 _ ?_)
    rw [mul_sub, mul_add, ha, ha, ha, ← mul_add]
    exact sub_self _
  have hzero (f : H) : f.val 0 = 0 := by simpa using hadd f 0 0
  have : IsNoetherian R H := by
    let ev : H →ₗ[R] R :=
      { toFun := fun f => f.val ⟨d, hdK⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    refine isNoetherian_of_injective ev ((injective_iff_map_eq_zero ev).mpr ?_)
    rintro ⟨f, s, hs, a, ha⟩ hf
    have hf : f ⟨d, hdK⟩ = 0 := hf
    have ha0 : a = 0 := hd.2 a (by rw [← ha ⟨d, hdK⟩, hf, mul_zero])
    refine Subtype.ext (funext fun y => (h.regular_of_isRegMod hM hs).1 _ ?_)
    change s * f y = 0
    rw [ha, ha0, zero_mul]
  -- the right action of `R`, by translation of the argument
  let τ : R → H →ₗ[R] H := fun r =>
    { toFun := fun f => ⟨fun y => f.val ⟨r * y, K.mul_mem_left r y.property⟩, by
        obtain ⟨s, hs, a, ha⟩ := f.property
        exact ⟨s, hs, a * r, fun y => by
          rw [mul_assoc]; exact ha ⟨r * y, K.mul_mem_left r y.property⟩⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hτ (r : R) (f : H) (y : K) :
      (τ r f).val y = f.val ⟨r * y, K.mul_mem_left r y.property⟩ := rfl
  have hτN (r : R) : N ≤ N.comap (τ r) := by
    rintro f ⟨s, hs, r', m, hm, ha⟩
    refine ⟨s, hs, r' * r, m * r, M.mul_mem_right r hm, fun y => ?_⟩
    rw [hτ, ha, ← mul_assoc, add_mul, mul_assoc s]
  let ψ : R →+* (Module.End R (H ⧸ N))ᵐᵒᵖ :=
    { toFun := fun r => op (N.mapQ N (τ r) (hτN r))
      map_one' := unop_injective (Submodule.linearMap_qext _ (LinearMap.ext fun f => by
        refine congrArg N.mkQ (Subtype.ext (funext fun y => ?_))
        rw [hτ]; exact congrArg f.val (Subtype.ext (one_mul _))))
      map_zero' := unop_injective (Submodule.linearMap_qext _ (LinearMap.ext fun f => by
        refine (congrArg N.mkQ (Subtype.ext (funext fun y => ?_))).trans (map_zero N.mkQ)
        rw [hτ]
        exact (congrArg f.val (Subtype.ext (zero_mul _))).trans (hzero f)))
      map_mul' := fun a b => unop_injective (Submodule.linearMap_qext _ (LinearMap.ext fun f => by
        refine congrArg N.mkQ (Subtype.ext (funext fun y => ?_))
        exact congrArg f.val (Subtype.ext (mul_assoc _ _ _))))
      map_add' := fun a b => unop_injective (Submodule.linearMap_qext _ (LinearMap.ext fun f => by
        refine congrArg N.mkQ (Subtype.ext (funext fun y => ?_))
        exact (congrArg f.val (Subtype.ext (add_mul _ _ _))).trans (hadd f _ _))) }
  -- it factors through `R ⧸ M`
  let g : R ⧸ M →+* (Module.End R (H ⧸ N))ᵐᵒᵖ := Ideal.Quotient.lift M ψ fun m hm =>
    unop_injective (Submodule.linearMap_qext _ (LinearMap.ext fun f => by
      refine (Submodule.Quotient.mk_eq_zero N).mpr ?_
      obtain ⟨s, hs, a, ha⟩ := f.property
      refine ⟨s, hs, 0, a * m, M.mul_mem_left a hm, fun y => ?_⟩
      rw [hτ, ha, mul_zero, zero_add, mul_assoc]))
  let ρ : (R ⧸ M)ᵐᵒᵖ →+* Module.End R (H ⧸ N) :=
    (RingEquiv.opOp _).symm.toRingHom.comp (RingHom.op g)
  have hρ (r : R) (f : H) :
      ρ (op (Ideal.Quotient.mk M r)) (Submodule.Quotient.mk f) =
        Submodule.Quotient.mk (τ r f) := rfl
  have : IsNoetherianRing (R ⧸ M) :=
    isNoetherianRing_of_surjective R _ (Ideal.Quotient.mk M) Ideal.Quotient.mk_surjective
  have hcreg := h.regular_of_isRegMod hM hc
  have hinj := BimoduleRegular.injective_of_mem_nonZeroDivisors ρ (isRegMod_iff.mp hc)
  -- left multiplication by `c⁻¹`
  choose q hq using fun y : K => hKc y y.property
  let f : H := ⟨q, c, hc, 1, fun y => by rw [one_mul]; exact (hq y).symm⟩
  have hfN : f ∈ N := by
    refine (Submodule.Quotient.mk_eq_zero N).mp (hinj ?_)
    rw [map_zero, hρ]
    refine (Submodule.Quotient.mk_eq_zero N).mpr ⟨1, isRegMod_one M, 1, 0, M.zero_mem, fun y => ?_⟩
    rw [hτ, one_mul, one_mul, add_zero, one_mul]
    refine sub_eq_zero.mp (hcreg.1 _ ?_)
    rw [mul_sub, sub_eq_zero]
    exact (hq _).symm
  obtain ⟨s, hs, r, m, hm, hf⟩ := hfN
  have hd' : d = c * q ⟨d, hdK⟩ := hq ⟨d, hdK⟩
  have hqd : q ⟨d, hdK⟩ ∈ nonZeroDivisors R := (h.regular_of_mul (hd' ▸ hd)).2
  have key : s - (s * r + m) * c = 0 := hqd.2 _ (by
    have := hf ⟨d, hdK⟩
    change s * q ⟨d, hdK⟩ = (s * r + m) * d at this
    rw [sub_mul, this, mul_assoc, ← hd', sub_self])
  refine ⟨r, hs.1 _ ?_⟩
  have : s * (1 - r * c) = m * c := by
    rw [mul_sub, mul_one, sub_eq_iff_eq_add, ← mul_assoc, add_comm, ← add_mul]
    exact sub_eq_zero.mp key
  rw [this]
  exact M.mul_mem_right c hm

/-- **The quotient by a maximal two-sided ideal is Artinian.** -/
theorem Hyp.isSemisimpleRing_quotient (h : Hyp R) (hs : IsSimpleRing (R ⧸ M)) :
    IsSemisimpleRing (R ⧸ M) := by
  have : IsNoetherianRing R := h.noeth
  have : IsNoetherianRing (R ⧸ M) :=
    isNoetherianRing_of_surjective R _ (Ideal.Quotient.mk M) Ideal.Quotient.mk_surjective
  have hsemi : ∀ a : R ⧸ M, (∀ r, a * r * a = 0) → a = 0 :=
    Goldie.semiprime_of_prime T_214Aux.prime_of_isSimpleRing
  obtain ⟨hdim, hacc⟩ := T_10 (R := R ⧸ M) (show IsNoetherianRing (R ⧸ M) from inferInstance)
  refine Goldie.isSemisimpleRing_of_forall_isUnit hsemi
    (Goldie.isLeftNonsingular_of_semiprime hsemi hacc) hdim fun c hc =>
      Lenagan.isUnit_of_forall_leftInv hsemi (fun c hc => ?_) hc
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
  obtain ⟨r, hr⟩ := h.exists_left_inv hs (isRegMod_iff.mpr hc)
  exact ⟨Ideal.Quotient.mk M r, by
    rw [← map_mul, ← map_one (Ideal.Quotient.mk M)]
    exact (Ideal.Quotient.eq.mpr hr).symm⟩

/-- A left factor in `C(M)` can be cancelled from membership in a power of `M`. -/
theorem Hyp.mem_pow_of_mul_mem (h : Hyp R) (hs : IsSimpleRing (R ⧸ M)) {v x : R}
    (hv : IsRegMod M v) (k : ℕ) (hx : v * x ∈ M ^ k) : x ∈ M ^ k := by
  obtain ⟨t, ht⟩ := h.exists_left_inv hs hv
  have key : ∀ j ≤ k, x ∈ M ^ j := by
    intro j
    induction j with
    | zero => simp [Submodule.pow_zero]
    | succ j ih =>
      intro hj
      have h1 : x = t * (v * x) + (1 - t * v) * x := by noncomm_ring
      rw [h1]
      refine add_mem (Ideal.mul_mem_left _ t (Ideal.pow_le_pow_right hj hx)) ?_
      rw [Ideal.IsTwoSided.pow_succ]
      exact Ideal.mul_mem_mul ht (ih (by omega))
  exact key k le_rfl

/-! ### Saturation and Nakayama's lemma -/

/-- The **saturation** of a left ideal `T`: the elements which some `s ∈ C(M)` multiplies
into `T`. -/
def Hyp.sat (h : Hyp R) (hs : IsSimpleRing (R ⧸ M)) (T : Ideal R) : Ideal R where
  carrier := {x | ∃ s, IsRegMod M s ∧ s * x ∈ T}
  zero_mem' := ⟨1, isRegMod_one M, by simp⟩
  add_mem' := by
    rintro x y ⟨s, hs', hx⟩ ⟨t, ht, hy⟩
    obtain ⟨u, hu, v, huv⟩ :=
      h.exists_ore (isPrimeTS_of_isSimpleRing hs) (ne_top_of_isSimpleRing hs) s ht
    refine ⟨u * s, hu.mul hs', ?_⟩
    rw [mul_add]
    refine T.add_mem ?_ ?_
    · rw [mul_assoc]; exact T.mul_mem_left u hx
    · rw [huv, mul_assoc]; exact T.mul_mem_left v hy
  smul_mem' := by
    rintro r x ⟨s, hs', hx⟩
    obtain ⟨u, hu, v, huv⟩ :=
      h.exists_ore (isPrimeTS_of_isSimpleRing hs) (ne_top_of_isSimpleRing hs) r hs'
    refine ⟨u, hu, ?_⟩
    rw [smul_eq_mul, ← mul_assoc, huv, mul_assoc]
    exact T.mul_mem_left v hx

theorem Hyp.mem_sat {h : Hyp R} {hs : IsSimpleRing (R ⧸ M)} {T : Ideal R} {x : R} :
    x ∈ h.sat hs T ↔ ∃ s, IsRegMod M s ∧ s * x ∈ T := Iff.rfl

instance (h : Hyp R) (hs : IsSimpleRing (R ⧸ M)) (T : Ideal R) [T.IsTwoSided] :
    (h.sat hs T).IsTwoSided :=
  ⟨fun b ⟨s, hs', hx⟩ => ⟨s, hs', by rw [← mul_assoc]; exact T.mul_mem_right b hx⟩⟩

theorem Hyp.le_sat (h : Hyp R) (hs : IsSimpleRing (R ⧸ M)) (T : Ideal R) : T ≤ h.sat hs T :=
  fun x hx => ⟨1, isRegMod_one M, by rwa [one_mul]⟩

theorem Hyp.sat_mono (h : Hyp R) (hs : IsSimpleRing (R ⧸ M)) {T T' : Ideal R} (hT : T ≤ T') :
    h.sat hs T ≤ h.sat hs T' := fun _ ⟨s, hs', hx⟩ => ⟨s, hs', hT hx⟩

theorem Hyp.sat_sat (h : Hyp R) (hs : IsSimpleRing (R ⧸ M)) (T : Ideal R) :
    h.sat hs (h.sat hs T) = h.sat hs T := by
  refine le_antisymm ?_ (h.le_sat hs _)
  rintro x ⟨s, hs', t, ht, hx⟩
  exact ⟨t * s, ht.mul hs', by rwa [mul_assoc]⟩

/-- `M · sat T ⊆ sat (M T)`. -/
theorem Hyp.mul_sat_le (h : Hyp R) (hs : IsSimpleRing (R ⧸ M)) (T : Ideal R) :
    M * h.sat hs T ≤ h.sat hs (M * T) := by
  refine Ideal.mul_le.mpr ?_
  rintro m hm x ⟨s, hs', hx⟩
  obtain ⟨u, hu, a, ha, hua⟩ := h.exists_ore_mem hs hm hs'
  refine ⟨u, hu, ?_⟩
  rw [← mul_assoc, hua, mul_assoc]
  exact Ideal.mul_mem_mul ha hx

/-- **Nakayama's lemma** for the Ore set `C(M)`. -/
theorem Hyp.eq_bot_of_le_sat_mul (h : Hyp R) (hs : IsSimpleRing (R ⧸ M)) (I : Ideal R)
    (hI : I ≤ h.sat hs (M * I)) : I = ⊥ := by
  classical
  have hM := ne_top_of_isSimpleRing hs
  have key : ∀ t : Finset R, (t : Set R) ⊆ I → I ≤ h.sat hs (Ideal.span t) → I = ⊥ := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _ hle
      refine (Submodule.eq_bot_iff _).mpr fun x hx => ?_
      obtain ⟨s, hs', hx⟩ := hle hx
      rw [Finset.coe_empty, Ideal.span_empty, Submodule.mem_bot] at hx
      exact (h.regular_of_isRegMod hM hs').1 x hx
    | insert a t _ ih =>
      intro ht hle
      refine ih (fun x hx => ht (Finset.mem_insert_of_mem hx)) ?_
      -- the generator `a` lies in the saturation of `span t`
      have ha : a ∈ h.sat hs (Ideal.span t) := by
        have h1 : a ∈ h.sat hs (M * Ideal.span (insert a t : Finset R)) := by
          rw [← h.sat_sat]
          refine h.sat_mono hs ?_ (hI (ht (Finset.mem_insert_self a t)))
          exact (Ideal.mul_mono_right hle).trans (h.mul_sat_le hs _)
        obtain ⟨s, hs', hsa⟩ := h1
        have h2 : ∀ x ∈ M * Ideal.span (insert a t : Finset R),
            ∃ m ∈ M, x - m * a ∈ Ideal.span (t : Set R) := by
          intro x hx
          induction hx using Submodule.mul_induction_on' with
          | mem_mul_mem m hm z hz =>
            rw [Finset.coe_insert] at hz
            obtain ⟨r, y, hy, rfl⟩ := Ideal.mem_span_insert.mp hz
            refine ⟨m * r, M.mul_mem_right r hm, ?_⟩
            rw [mul_add, mul_assoc, add_sub_cancel_left]
            exact Ideal.mul_mem_left _ m hy
          | add x _ y _ hx hy =>
            obtain ⟨m, hm, hx⟩ := hx
            obtain ⟨n, hn, hy⟩ := hy
            refine ⟨m + n, M.add_mem hm hn, ?_⟩
            rw [show x + y - (m + n) * a = (x - m * a) + (y - n * a) by noncomm_ring]
            exact add_mem hx hy
        obtain ⟨m, hm, hma⟩ := h2 _ hsa
        exact ⟨s - m, isRegMod_of_sub_mem hs' (by simpa using hm), by rwa [sub_mul]⟩
      refine hle.trans ?_
      rw [← h.sat_sat hs (Ideal.span t)]
      refine h.sat_mono hs (Ideal.span_le.mpr ?_)
      rw [Finset.coe_insert]
      exact Set.insert_subset ha (Ideal.subset_span.trans (h.le_sat hs _))
  have : IsNoetherianRing R := h.noeth
  obtain ⟨t, ht⟩ := IsNoetherian.noetherian I
  refine key t (ht ▸ Submodule.subset_span) ?_
  rw [Ideal.span, ht]
  exact h.le_sat hs I

/-! ### Ore equations from the trace -/

/-- If every equation `u r b = w s` with `u ∈ M` has `w ∈ M`, then `u b = w s` for some
`u ≡ 1 mod M`.  For a finite set `F` the trace gives `u ∉ M` with `u F b ⊆ R s`; for `F` large
enough these `u` form a two-sided ideal modulo `M`. -/
theorem Hyp.exists_common_multiple (h : Hyp R) (hs : IsSimpleRing (R ⧸ M)) {b s : R}
    (hreg : ∀ x, s * x = 0 → x = 0) (hK : ∀ r u w, u ∈ M → u * r * b = w * s → w ∈ M) :
    ∃ u w, 1 - u ∈ M ∧ u * b = w * s := by
  classical
  have := h.isSemisimpleRing_quotient hs
  let mk := Ideal.Quotient.mk M
  have hmk : Function.Surjective mk := Ideal.Quotient.mk_surjective
  let L : Finset R → Ideal R := fun F =>
    { carrier := {u | ∀ r ∈ F, ∃ w, u * r * b = w * s}
      zero_mem' := fun r _ => ⟨0, by simp⟩
      add_mem' := fun {u v} hu hv r hr => by
        obtain ⟨w, hw⟩ := hu r hr
        obtain ⟨w', hw'⟩ := hv r hr
        exact ⟨w + w', by rw [add_mul, add_mul, hw, hw', add_mul]⟩
      smul_mem' := fun a u hu r hr => by
        obtain ⟨w, hw⟩ := hu r hr
        exact ⟨a * w, by rw [smul_eq_mul, mul_assoc a, mul_assoc a, hw, mul_assoc]⟩ }
  have hLmono {F F' : Finset R} (hF : F ⊆ F') : L F' ≤ L F := fun u hu r hr => hu r (hF hr)
  have hLM (F : Finset R) : ¬ L F ≤ M := by
    intro hle
    refine ne_top_of_isSimpleRing hs ((Ideal.eq_top_iff_one M).mpr (Ideal.mem_toTwoSided.mp ?_))
    refine CrossedFPFOre.graph_trace h.fpf s b hreg (fun r : F => r.val) M.toTwoSided
      fun u w huw => ?_
    have hu : u ∈ M := hle fun r hr => ⟨w ⟨r, hr⟩, huw ⟨r, hr⟩⟩
    exact ⟨Ideal.mem_toTwoSided.mpr hu, fun r => Ideal.mem_toTwoSided.mpr (hK r u _ hu (huw r))⟩
  obtain ⟨_, ⟨F, rfl⟩, hmin⟩ := (wellFounded_lt (α := Ideal (R ⧸ M))).has_min
    (Set.range fun F => (L F).map mk) (Set.range_nonempty _)
  have heq {F' : Finset R} (hF : F ⊆ F') : (L F').map mk = (L F).map mk :=
    (Ideal.map_mono (hLmono hF)).eq_of_not_lt (hmin _ ⟨F', rfl⟩)
  have h2 : ((L F).map mk).IsTwoSided := ⟨fun {x} y hx => by
    obtain ⟨r, rfl⟩ := hmk y
    rw [← heq (Finset.subset_union_left (s₂ := F.image (r * ·)))] at hx
    obtain ⟨u, hu, rfl⟩ := (Ideal.mem_map_iff_of_surjective mk hmk).mp hx
    rw [← map_mul]
    refine Ideal.mem_map_of_mem mk fun q hq => ?_
    rw [mul_assoc u]
    exact hu _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq))⟩
  have htop : (L F).map mk = ⊤ := by
    refine ((isSimpleRing_iff_isTwoSided_imp.mp hs).2 _ h2).resolve_left fun hbot => hLM F ?_
    rwa [Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker] at hbot
  rw [← heq (Finset.subset_insert 1 F)] at htop
  obtain ⟨u, hu, hu1⟩ := (Ideal.mem_map_iff_of_surjective mk hmk).mp
    (htop ▸ Submodule.mem_top : (1 : R ⧸ M) ∈ _)
  obtain ⟨w, hw⟩ := hu 1 (Finset.mem_insert_self 1 F)
  exact ⟨u, w, Ideal.Quotient.eq.mp (by rw [map_one]; exact hu1.symm), by rwa [mul_one] at hw⟩

/-- The right Ore condition for regular elements. -/
theorem Hyp.exists_right_ore (h : Hyp R) (a : R) {p : R} (hp : p ∈ nonZeroDivisors R) :
    ∃ c ∈ nonZeroDivisors R, ∃ b, a * c = p * b := by
  have hprime : P_9 Rᵐᵒᵖ := P_9.symmetric h.prime
  obtain ⟨hdim, hacc⟩ := (FPFGoldie.P_86_left_and_right_of_fpf
    (Goldie.semiprime_of_prime hprime) h.fpf
    (FPFGoldie.noInfCentralOrth_of_P_38 (T_30 hprime))).1
  obtain ⟨c, b, hcb⟩ := Goldie.exists_ore (Goldie.semiprime_of_prime hprime) hacc hdim (op a)
    ⟨op p, op_mem_nonZeroDivisors hp⟩
  exact ⟨unop (c : Rᵐᵒᵖ), unop_mem_nonZeroDivisors c.property, unop b,
    by simpa using congrArg unop hcb⟩

/-! ### A generator of `M` modulo `M²` -/

/-- If `M ≠ 0`, some `p ∈ M` generates a copy of `R ⧸ M` in the left module `M ⧸ M²`.  In terms of
matrix units `Eᵢⱼ` of `R ⧸ M`, `p = ∑ᵢ Eᵢ₀ w E₀ᵢ` for a suitable `w ∈ M \ M²`. -/
theorem Hyp.exists_mul_mem_sq (h : Hyp R) (hs : IsSimpleRing (R ⧸ M)) (hM0 : M ≠ ⊥) :
    ∃ p ∈ M, ∀ c, c * p ∈ M ^ 2 → c ∈ M := by
  classical
  have := h.isSemisimpleRing_quotient hs
  obtain ⟨n, _, D, _, ⟨e⟩⟩ := IsSimpleRing.exists_ringEquiv_matrix_divisionRing (R ⧸ M)
  -- lifts of matrices
  obtain ⟨l, hl⟩ : ∃ l : Matrix (Fin n) (Fin n) D → R, ∀ X, e (Ideal.Quotient.mk M (l X)) = X := by
    choose l hl using fun X => Ideal.Quotient.mk_surjective (I := M) (e.symm X)
    exact ⟨l, fun X => by rw [hl, e.apply_symm_apply]⟩
  have hsq : M ^ 2 = M * M := by
    rw [← one_add_one_eq_two, Ideal.IsTwoSided.pow_succ, Submodule.pow_one]
  -- multiplication of `M ⧸ M²` by elements of `R` only depends on their classes
  have hL {a b w : R} (hab : e (Ideal.Quotient.mk M a) = e (Ideal.Quotient.mk M b)) (hw : w ∈ M)
      (ha : a * w ∈ M ^ 2) : b * w ∈ M ^ 2 := by
    have := Ideal.mul_mem_mul (Ideal.Quotient.eq.mp (e.injective hab)) hw
    rw [← hsq] at this
    simpa [sub_mul] using sub_mem ha this
  have hR {a b w : R} (hab : e (Ideal.Quotient.mk M a) = e (Ideal.Quotient.mk M b)) (hw : w ∈ M)
      (ha : w * a ∈ M ^ 2) : w * b ∈ M ^ 2 := by
    have := Ideal.mul_mem_mul hw (Ideal.Quotient.eq.mp (e.injective hab))
    rw [← hsq] at this
    simpa [mul_sub] using sub_mem ha this
  let E : Fin n → Fin n → R := fun i j => l (Matrix.single i j 1)
  have hE (i j : Fin n) : e (Ideal.Quotient.mk M (E i j)) = Matrix.single i j 1 := hl _
  have hone : e (Ideal.Quotient.mk M (∑ i, E i 0 * E 0 i)) = e (Ideal.Quotient.mk M 1) := by
    simp only [map_sum, map_mul, hE, map_one, Matrix.single_mul_single_same, mul_one]
    exact Matrix.sum_single_one
  -- an element of `E₀₀ M E₀₀` outside `M²`
  obtain ⟨w, hw, hw2⟩ : ∃ w ∈ M, w ∉ M ^ 2 := by
    by_contra! hcon
    refine hM0 (h.eq_bot_of_le_sat_mul hs M ?_)
    rw [← hsq]
    exact le_trans hcon (h.le_sat hs _)
  obtain ⟨i, hi⟩ : ∃ i, E 0 i * w ∉ M ^ 2 := by
    by_contra! hcon
    refine hw2 (one_mul w ▸ hL hone hw ?_)
    rw [Finset.sum_mul]
    exact sum_mem fun i _ => by rw [mul_assoc]; exact Ideal.mul_mem_left _ _ (hcon i)
  obtain ⟨j, hj⟩ : ∃ j, E 0 i * w * E j 0 ∉ M ^ 2 := by
    by_contra! hcon
    refine hi (mul_one (E 0 i * w) ▸ hR hone (M.mul_mem_left _ hw) ?_)
    rw [Finset.mul_sum]
    exact sum_mem fun j _ => by rw [← mul_assoc]; exact Ideal.mul_mem_right _ _ (hcon j)
  set w' := E 0 i * w * E j 0 with hw'
  have hw'M : w' ∈ M := M.mul_mem_right _ (M.mul_mem_left _ hw)
  refine ⟨∑ k, E k 0 * w' * E 0 k, sum_mem fun k _ => M.mul_mem_right _ (M.mul_mem_left _ hw'M),
    fun c hc => ?_⟩
  -- a nonzero entry of `c` gives `w' ∈ M²`
  by_contra hcM
  have hC : e (Ideal.Quotient.mk M c) ≠ 0 := fun h0 =>
    hcM (Ideal.Quotient.eq_zero_iff_mem.mp (e.map_eq_zero_iff.mp h0))
  obtain ⟨a, b, hab⟩ : ∃ a b, e (Ideal.Quotient.mk M c) a b ≠ 0 := by
    by_contra! h0
    exact hC (Matrix.ext h0)
  set C := e (Ideal.Quotient.mk M c)
  -- `c p E_{b0} ≡ c E_{b0} w'`
  have h1 : c * E b 0 * w' ∈ M ^ 2 := by
    have h2 : (∑ k, c * E k 0 * w' * E 0 k) * E b 0 ∈ M ^ 2 := by
      refine Ideal.mul_mem_right _ _ ?_
      simpa only [Finset.mul_sum, mul_assoc] using hc
    rw [Finset.sum_mul, ← Finset.add_sum_erase _ _ (Finset.mem_univ b)] at h2
    have h3 : ∑ k ∈ Finset.univ.erase b, c * E k 0 * w' * E 0 k * E b 0 ∈ M ^ 2 := by
      refine sum_mem fun k hk => ?_
      rw [mul_assoc _ (E 0 k)]
      refine hR (a := 0) ?_ (M.mul_mem_left _ hw'M) (by simp)
      rw [map_mul, map_mul, hE, hE, Matrix.single_mul_single_of_ne _ _ _ _
        (Finset.ne_of_mem_erase hk), map_zero, map_zero]
    have h4 := (Submodule.add_mem_iff_left _ h3).mp h2
    have h5 : c * E b 0 * (E 0 i * w) * (E j 0 * (E 0 b * E b 0)) ∈ M ^ 2 := by
      simpa only [hw', mul_assoc] using h4
    have h6 := hR (b := E j 0) (by
      simp only [map_mul, hE, Matrix.single_mul_single_same, mul_one])
      (M.mul_mem_left _ (M.mul_mem_left _ hw)) h5
    simpa only [hw', mul_assoc] using h6
  refine hj ?_
  have h2 : l (Matrix.single 0 a (C a b)⁻¹) * c * E b 0 * E 0 i * (w * E j 0) ∈ M ^ 2 := by
    simpa only [hw', mul_assoc] using Ideal.mul_mem_left _ (l (Matrix.single 0 a (C a b)⁻¹)) h1
  have h3 := hL (b := E 0 i) (by
    simp only [map_mul, hE, hl]
    rw [Matrix.single_mul_mul_single, inv_mul_cancel₀ hab, one_mul, Matrix.single_mul_single_same,
      one_mul]) (M.mul_mem_right _ hw) h2
  simpa only [hw', mul_assoc] using h3

/-- **A generator of `M`.**  If `M ≠ 0` there is `p ∈ M` with `M = p R + M²`.  Moreover the
quotient `w` with `a ≡ p w` can be chosen so that `M w` lies in the saturation of `R a`. -/
theorem Hyp.exists_uniformizer (h : Hyp R) (hs : IsSimpleRing (R ⧸ M)) (hM0 : M ≠ ⊥) :
    ∃ p ∈ M, ∀ a ∈ M, ∃ w, a - p * w ∈ M ^ 2 ∧ (∃ v, IsRegMod M v ∧ ∃ p' ∈ M, v * a = p' * w) ∧
      ∀ m ∈ M, m * w ∈ h.sat hs (Ideal.span {a}) := by
  have hM := ne_top_of_isSimpleRing hs
  have hsq : M ^ 2 = M * M := by
    rw [← one_add_one_eq_two, Ideal.IsTwoSided.pow_succ, Submodule.pow_one]
  obtain ⟨p, hp, hpreg⟩ := h.exists_mul_mem_sq hs hM0
  have hpnz : p ∈ nonZeroDivisors R :=
    h.regular_of_leftAnnihilator hM fun x hx => hpreg x (hx ▸ zero_mem _)
  -- `M` lies in the saturation of `R p`
  have hleft : ∀ b ∈ M, ∃ u w, 1 - u ∈ M ∧ u * b = w * p := fun b hb =>
    h.exists_common_multiple hs hpnz.1 fun r u w hu huw => hpreg w (by
      rw [← huw, hsq]
      exact Ideal.mul_mem_mul (M.mul_mem_right r hu) hb)
  refine ⟨p, hp, fun a ha => ?_⟩
  obtain ⟨c, hc, b, hcb⟩ := h.exists_right_ore a hpnz
  -- `p⁻¹ a = b c⁻¹ = u⁻¹ w`
  obtain ⟨u, w, hu, huw⟩ := h.exists_common_multiple hs (b := b) hc.1 fun r u w hu huw => by
    obtain ⟨v, y, hv, hvy⟩ := hleft (u * r) (M.mul_mem_right r hu)
    have hvw : v * w = y * a := sub_eq_zero.mp (hc.2 _ (by
      rw [sub_mul, mul_assoc, ← huw, ← mul_assoc, hvy, mul_assoc, ← hcb, mul_assoc, sub_self]))
    exact (isRegMod_of_one_sub_mem hv).1 w (hvw ▸ M.mul_mem_left y ha)
  obtain ⟨v, hv, p', hp', hvp⟩ := h.exists_ore_mem hs hp (isRegMod_of_one_sub_mem hu)
  have hva : v * a = p' * w := sub_eq_zero.mp (hc.2 _ (by
    rw [sub_mul, mul_assoc, hcb, ← mul_assoc, hvp, mul_assoc, huw, mul_assoc, sub_self]))
  refine ⟨w, h.mem_pow_of_mul_mem hs hv 2 ?_, ⟨v, hv, p', hp', hva⟩, fun m hm => ?_⟩
  · have : v * (a - p * w) = p' * ((1 - u) * w) := by
      rw [mul_sub, hva, ← mul_assoc, hvp]
      noncomm_ring
    rw [this, hsq]
    exact Ideal.mul_mem_mul hp' (M.mul_mem_right w hu)
  · obtain ⟨t, y, ht, hty⟩ := hleft (m * u) (M.mul_mem_right u hm)
    refine ⟨t, isRegMod_of_one_sub_mem ht, Ideal.mem_span_singleton'.mpr ⟨y, ?_⟩⟩
    refine sub_eq_zero.mp (hc.2 _ ?_)
    rw [sub_mul, mul_assoc y, hcb, ← mul_assoc y, ← hty, mul_assoc, mul_assoc m, huw]
    noncomm_ring

/-! ### Consequences for the powers of `M` -/

/-- **Every nonzero two-sided ideal contains a power of `M` up to saturation.** -/
theorem Hyp.exists_pow_le (h : Hyp R) (hs : IsSimpleRing (R ⧸ M)) (hM0 : M ≠ ⊥) (I : Ideal R)
    (hI2 : I.IsTwoSided) (hI : I ≠ ⊥) : ∃ k : ℕ, M ^ k ≤ h.sat hs I := by
  have : IsNoetherianRing R := h.noeth
  have : WellFoundedGT (Ideal R) :=
    Goldie.wellFoundedGT_submodule_of_isNoetherianRing inferInstance
  induction I using WellFoundedGT.induction with
  | _ I ih =>
  by_contra! hcon
  -- `I` is saturated
  have hsat : h.sat hs I = I := by
    refine ((h.le_sat hs I).eq_or_lt.resolve_right fun hlt => ?_).symm
    obtain ⟨k, hk⟩ := ih _ hlt inferInstance (ne_bot_of_le_ne_bot hI hlt.le)
    exact hcon k (h.sat_sat hs I ▸ hk)
  rw [hsat] at hcon
  -- `M w ⊆ I` implies `w ∈ I`
  have hdiv : ∀ w, (∀ m ∈ M, m * w ∈ I) → w ∈ I := by
    intro w hw
    let I' : Ideal R :=
      { carrier := {w | ∀ m ∈ M, m * w ∈ I}
        zero_mem' := fun m _ => by simp
        add_mem' := fun hx hy m hm => by rw [mul_add]; exact I.add_mem (hx m hm) (hy m hm)
        smul_mem' := fun r x hx m hm => by
          rw [smul_eq_mul, ← mul_assoc]; exact hx _ (M.mul_mem_right r hm) }
    have h2 : I'.IsTwoSided := ⟨fun r hx m hm => by
      rw [← mul_assoc]; exact I.mul_mem_right r (hx m hm)⟩
    have hle : I ≤ I' := fun x hx m _ => I.mul_mem_left m hx
    rcases hle.eq_or_lt with heq | hlt
    · exact heq ▸ (show w ∈ I' from hw)
    obtain ⟨k, hk⟩ := ih _ hlt h2 (ne_bot_of_le_ne_bot hI hle)
    refine absurd ?_ (hcon (k + 1))
    rw [Ideal.IsTwoSided.pow_succ]
    refine (Ideal.mul_mono_right hk).trans ((h.mul_sat_le hs I').trans ?_)
    exact (h.sat_mono hs (show M * I' ≤ I from Ideal.mul_le.mpr fun m hm x hx => hx m hm)).trans
      hsat.le
  -- `I ⊆ M`, since otherwise `I` meets `C(M)`
  have hIM : I ≤ M := by
    rcases CrossedFPF.le_or_eq_top_of_isSimpleRing hs (le_sup_left : M ≤ M ⊔ I) with hle | htop
    · exact le_sup_right.trans hle
    obtain ⟨m, hm, x, hx, hmx⟩ := Submodule.mem_sup.mp
      ((Ideal.eq_top_iff_one _).mp htop)
    refine absurd ?_ (hcon 0)
    rw [← hsat]
    have h1 : (1 : R) ∈ h.sat hs I := ?_
    · exact le_top.trans ((Ideal.eq_top_iff_one _).mpr h1).ge
    refine ⟨x, isRegMod_of_one_sub_mem ?_, ?_⟩
    · rwa [← hmx, add_sub_cancel_right]
    · rwa [mul_one]
  obtain ⟨p, -, hp⟩ := h.exists_uniformizer hs hM0
  refine hI (h.eq_bot_of_le_sat_mul hs I fun a ha => ?_)
  obtain ⟨w, -, ⟨v, hv, p', hp', hva⟩, hw⟩ := hp a (hIM ha)
  refine ⟨v, hv, hva ▸ Ideal.mul_mem_mul hp' (hdiv w fun m hm => ?_)⟩
  rw [← hsat]
  exact h.sat_mono hs ((Ideal.span_singleton_le_iff_mem I).mpr ha) (hw m hm)

/-- **The quotient by a power of a maximal two-sided ideal is right Artinian.** -/
theorem Hyp.isArtinian_op_quotient_pow (h : Hyp R) (hs : IsSimpleRing (R ⧸ M)) (hM0 : M ≠ ⊥)
    (k : ℕ) : IsArtinian Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ PIROre.opIdeal (M ^ k)) := by
  obtain ⟨p, hp, hgen⟩ := h.exists_uniformizer hs hM0
  have hppow (k : ℕ) : p ^ k ∈ M ^ k := by
    induction k with
    | zero => simp [Submodule.pow_zero]
    | succ k ih =>
      rw [Ideal.IsTwoSided.pow_succ, pow_succ']
      exact Ideal.mul_mem_mul hp ih
  -- `Mᵏ = pᵏ R + Mᵏ⁺¹`
  have hlayer : ∀ k, ∀ x ∈ M ^ k, ∃ r, x - p ^ k * r ∈ M ^ (k + 1) := by
    intro k
    induction k with
    | zero => exact fun x _ => ⟨x, by simp⟩
    | succ k ih =>
      intro x hx
      rw [Ideal.IsTwoSided.pow_succ] at hx
      induction hx using Submodule.mul_induction_on' with
      | mem_mul_mem m hm x hx =>
        obtain ⟨w, hw, -⟩ := hgen m hm
        obtain ⟨r, hr⟩ := ih (w * x) (Ideal.mul_mem_left _ w hx)
        refine ⟨r, ?_⟩
        have : m * x - p ^ (k + 1) * r = (m - p * w) * x + p * (w * x - p ^ k * r) := by
          rw [pow_succ']
          noncomm_ring
        rw [this]
        refine add_mem ?_ ?_
        · rw [show k + 1 + 1 = 2 + k by omega, Ideal.IsTwoSided.pow_add]
          exact Ideal.mul_mem_mul hw hx
        · rw [Ideal.IsTwoSided.pow_succ]
          exact Ideal.mul_mem_mul hp hr
      | add x _ y _ hx hy =>
        obtain ⟨r, hr⟩ := hx
        obtain ⟨r', hr'⟩ := hy
        refine ⟨r + r', ?_⟩
        rw [show x + y - p ^ (k + 1) * (r + r') =
          (x - p ^ (k + 1) * r) + (y - p ^ (k + 1) * r') by noncomm_ring]
        exact add_mem hr hr'
  have hbase : IsArtinian Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ PIROre.opIdeal M) := by
    have := h.isSemisimpleRing_quotient hs
    let ψ : Rᵐᵒᵖ →+* (R ⧸ M)ᵐᵒᵖ := RingHom.op (Ideal.Quotient.mk M)
    have hψs : Function.Surjective ψ := fun x => by
      obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective x.unop
      exact ⟨op y, unop_injective hy⟩
    have hker : RingHom.ker ψ = PIROre.opIdeal M := Ideal.ext fun x =>
      (MulOpposite.op_eq_zero_iff _).trans Ideal.Quotient.eq_zero_iff_mem
    have : IsSemisimpleRing (Rᵐᵒᵖ ⧸ PIROre.opIdeal M) :=
      ((Ideal.quotEquivOfEq hker.symm).trans
        (RingHom.quotientKerEquivOfSurjective hψs)).symm.isSemisimpleRing
    exact Lenagan.isArtinian_of_annihilated (PIROre.opIdeal M) fun m hm x => by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      exact (Submodule.Quotient.mk_eq_zero _).mpr (Ideal.mul_mem_right x _ hm)
  induction k with
  | zero =>
    have htop : PIROre.opIdeal (M ^ 0 : Ideal R) = ⊤ := Submodule.eq_top_iff'.mpr fun x => by
      simp [PIROre.mem_opIdeal, Submodule.pow_zero]
    rw [htop]
    infer_instance
  | succ k ih =>
    let f : (Rᵐᵒᵖ ⧸ PIROre.opIdeal M) →ₗ[Rᵐᵒᵖ] (Rᵐᵒᵖ ⧸ PIROre.opIdeal (M ^ (k + 1))) :=
      Submodule.mapQ _ _ (LinearMap.toSpanSingleton Rᵐᵒᵖ Rᵐᵒᵖ (op (p ^ k))) fun x hx => by
        change p ^ k * unop x ∈ M ^ (k + 1)
        rw [Ideal.IsTwoSided.pow_add, Submodule.pow_one]
        exact Ideal.mul_mem_mul (hppow k) hx
    let g : (Rᵐᵒᵖ ⧸ PIROre.opIdeal (M ^ (k + 1))) →ₗ[Rᵐᵒᵖ] (Rᵐᵒᵖ ⧸ PIROre.opIdeal (M ^ k)) :=
      Submodule.mapQ _ _ LinearMap.id fun x hx => Ideal.pow_le_pow_right k.le_succ hx
    refine isArtinian_of_range_eq_ker f g (le_antisymm ?_ fun x hx => ?_)
    · rintro _ ⟨x, rfl⟩
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      exact (Submodule.Quotient.mk_eq_zero _).mpr (Ideal.mul_mem_right (unop x) _ (hppow k))
    · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      have hx : unop x ∈ M ^ k := (Submodule.Quotient.mk_eq_zero (PIROre.opIdeal (M ^ k))).mp hx
      obtain ⟨r, hr⟩ := hlayer k _ hx
      refine ⟨Submodule.Quotient.mk (op r), ((Submodule.Quotient.eq _).mpr ?_).symm⟩
      exact hr

end Layers

section Noetherian

/-! ## A prime left Noetherian right FPF ring is right Noetherian

Let `R` be a prime left Noetherian ring that is right FPF.

* `Hyp.isSimpleRing_quotient_of_prime`: nonzero prime ideals are maximal.  A maximal `M ⊇ P` has a
  power in the saturation of `P`, whereas a power of an element of `M` regular modulo `P` is not.
* `Hyp.isArtinian_op_quotient`: `R ⧸ I` is right Artinian for `I ≠ 0`.  It is left Artinian, since
  its prime factors are semisimple, so there is a least ideal `K ⊇ I` with `R ⧸ K` right Artinian.
  It lies in the saturation of `I` at every maximal ideal, and hence in `I`.
* `P_64_right`: an essential right ideal contains `d R` with `d` regular, and `d R` contains a
  nonzero ideal, so essential right ideals are finitely generated.
-/

open MulOpposite NilRank

variable {R : Type u} [Ring R]

/-- **Nonzero prime ideals are maximal.** -/
theorem Hyp.isSimpleRing_quotient_of_prime (h : Hyp R) (P : Ideal R) [P.IsTwoSided]
    (hP : Lenagan.IsPrimeTS P) (hP0 : P ≠ ⊥) (hP1 : P ≠ ⊤) : IsSimpleRing (R ⧸ P) := by
  have : IsNoetherianRing R := h.noeth
  obtain ⟨M, hM2, hPM, hM1, hmax⟩ := Lenagan.exists_max hP1
  obtain ⟨J, rfl⟩ : ∃ J : TwoSidedIdeal R, J.asIdeal = M := ⟨M.toTwoSided, M.asIdeal_toTwoSided⟩
  have hs : IsSimpleRing (R ⧸ J.asIdeal) := by
    refine TwoSidedIdeal.isSimpleRing_quotient_of_isCoatom ⟨fun htop => hM1 ?_, fun J' hJ => ?_⟩
    · rw [htop, TwoSidedIdeal.top_asIdeal]
    · refine (TwoSidedIdeal.one_mem_iff J').mp (TwoSidedIdeal.mem_asIdeal.mp ?_)
      have hlt : J.asIdeal < J'.asIdeal := by
        refine (TwoSidedIdeal.asIdeal.monotone hJ.le).lt_of_ne fun heq => hJ.ne ?_
        exact TwoSidedIdeal.ext fun x => by
          rw [← TwoSidedIdeal.mem_asIdeal, heq, TwoSidedIdeal.mem_asIdeal]
      rw [hmax _ inferInstance hlt]
      exact Submodule.mem_top
  obtain rfl | hlt := hPM.eq_or_lt
  · exact hs
  exfalso
  -- `J` contains an element regular modulo `P`
  obtain ⟨c, hcM, hc⟩ : ∃ c ∈ J.asIdeal, IsRegMod P c := by
    refine (hyp_of_semiprime (N := P) ?_).goldie J.asIdeal hPM fun B _ hMB b hb => ?_
    · exact fun a ha => (hP a a ha).elim id id
    · obtain ⟨m, hm, hmP⟩ := Set.exists_of_ssubset hlt
      exact (hP m b fun r => hMB ⟨Ideal.mul_mem_right _ _ (Ideal.mul_mem_right r _ hm),
        B.mul_mem_left _ hb⟩).resolve_left hmP
  obtain ⟨k, hk⟩ := h.exists_pow_le hs (ne_bot_of_le_ne_bot hP0 hPM) P inferInstance hP0
  have hpow (k : ℕ) : c ^ k ∈ J.asIdeal ^ k ∧ IsRegMod P (c ^ k) := by
    induction k with
    | zero => simpa [Submodule.pow_zero] using isRegMod_one P
    | succ k ih =>
      rw [pow_succ', Ideal.IsTwoSided.pow_succ]
      exact ⟨Ideal.mul_mem_mul hcM ih.1, hc.mul ih.2⟩
  obtain ⟨s, hs', hsc⟩ := hk (hpow k).1
  have hsM : s ∈ J.asIdeal := hPM ((hpow k).2.2 s hsc)
  exact hM1 ((Ideal.eq_top_iff_one _).mpr (hs'.1 1 (by rwa [mul_one])))

/-- **The quotient by a nonzero two-sided ideal is right Artinian.** -/
theorem Hyp.isArtinian_op_quotient (h : Hyp R) (I : Ideal R) [I.IsTwoSided] (hI : I ≠ ⊥) :
    IsArtinian Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ PIROre.opIdeal I) := by
  have : IsNoetherianRing R := h.noeth
  have hart : IsArtinian R (R ⧸ I) :=
    FPFNoetherianPrime.isArtinian_of_semisimple_primeFactors (fun P _ hP hP0 hP1 =>
      h.isSemisimpleRing_quotient (h.isSimpleRing_quotient_of_prime P hP hP0 hP1))
      I inferInstance hI
  -- a least ideal `K ⊇ I` with `R ⧸ K` right Artinian
  obtain ⟨_, ⟨K, hK2, hIK, hK, rfl⟩, hmin⟩ :=
    (wellFounded_lt (α := Submodule R (R ⧸ I))).has_min
      {X | ∃ (K : Ideal R) (_ : K.IsTwoSided), I ≤ K ∧
        IsArtinian Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ PIROre.opIdeal K) ∧ X = Submodule.map I.mkQ K}
      ⟨_, ⊤, inferInstance, le_top, by
        have htop : PIROre.opIdeal (⊤ : Ideal R) = ⊤ := Submodule.eq_top_iff'.mpr fun x => by
          simp [PIROre.mem_opIdeal]
        rw [htop]
        infer_instance, rfl⟩
  have hleast : ∀ J : Ideal R, ∀ [J.IsTwoSided], I ≤ J →
      IsArtinian Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ PIROre.opIdeal J) → K ≤ J := by
    intro J _ hIJ hJ
    have hKJ2 : (K ⊓ J).IsTwoSided :=
      ⟨fun r hx => ⟨K.mul_mem_right r hx.1, J.mul_mem_right r hx.2⟩⟩
    have hKJ : IsArtinian Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ PIROre.opIdeal (K ⊓ J)) := by
      let g : Rᵐᵒᵖ →ₗ[Rᵐᵒᵖ] (Rᵐᵒᵖ ⧸ PIROre.opIdeal K) × (Rᵐᵒᵖ ⧸ PIROre.opIdeal J) :=
        (PIROre.opIdeal K).mkQ.prod (PIROre.opIdeal J).mkQ
      have hker : LinearMap.ker g = PIROre.opIdeal (K ⊓ J) := by
        rw [LinearMap.ker_prod, Submodule.ker_mkQ, Submodule.ker_mkQ]
        rfl
      exact isArtinian_of_injective (Submodule.liftQ _ g hker.ge)
        (LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ g hker.ge hker.le))
    have hle : Submodule.map I.mkQ (K ⊓ J) ≤ Submodule.map I.mkQ K := Submodule.map_mono inf_le_left
    have heq := hle.eq_of_not_lt (hmin _ ⟨_, hKJ2, le_inf hIK hIJ, hKJ, rfl⟩)
    intro x hx
    obtain ⟨y, hy, hxy⟩ : I.mkQ x ∈ Submodule.map I.mkQ (K ⊓ J) := heq ▸ Submodule.mem_map_of_mem hx
    have := J.sub_mem hy.2 (hIJ ((Submodule.Quotient.eq I).mp hxy))
    rwa [sub_sub_cancel] at this
  suffices hKI : K = I by
    subst hKI
    exact hK
  refine le_antisymm (fun x hx => ?_) hIK
  -- otherwise `{r | r x ∈ I}` lies in a maximal left ideal `L`, with core `P`
  by_contra hxI
  obtain ⟨L, hL, hle⟩ := Ideal.exists_le_maximal
    (Submodule.comap (LinearMap.toSpanSingleton R R x) I) fun htop => hxI (by
      simpa using ((Ideal.eq_top_iff_one _).mp htop))
  let P := FPFSocle.core L
  have hP2 : P.IsTwoSided := ⟨fun r hy => FPFSocle.rightClosed_core L _ hy r⟩
  have hPL : P ≤ L := FPFSocle.core_le L
  have hIP : I ≤ P := fun y hy s => hle (I.mul_mem_right x (I.mul_mem_right s hy))
  have hP : Lenagan.IsPrimeTS P := by
    intro a b hab
    refine or_iff_not_imp_right.mpr fun hb t => ?_
    obtain ⟨r, hr⟩ : ∃ r, b * r ∉ L := not_forall.mp hb
    obtain ⟨z, hz⟩ : ∃ z, t - z * (b * r) ∈ L := by
      have htop : L ⊔ Ideal.span {b * r} = ⊤ := hL.out.2 _ (left_lt_sup.mpr fun hle' =>
        hr ((Ideal.span_singleton_le_iff_mem L).mp hle'))
      obtain ⟨l, hl, y, hy, hly⟩ := Submodule.mem_sup.mp (htop ▸ Submodule.mem_top : t ∈ _)
      obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton'.mp hy
      exact ⟨z, by rwa [← hly, add_sub_cancel_right]⟩
    have h1 : a * t = a * (t - z * (b * r)) + a * z * b * r := by noncomm_ring
    rw [h1]
    exact L.add_mem (L.mul_mem_left a hz) (hab z r)
  have hP0 : P ≠ ⊥ := ne_bot_of_le_ne_bot hI hIP
  have hP1 : P ≠ ⊤ := fun htop => hL.ne_top (top_le_iff.mp (htop ▸ hPL))
  have hs := h.isSimpleRing_quotient_of_prime P hP hP0 hP1
  -- `K` lies in the saturation of `I` at `P`
  obtain ⟨k, hk⟩ := h.exists_pow_le hs hP0 I inferInstance hI
  have hart' : IsArtinian Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ PIROre.opIdeal (h.sat hs I)) := by
    have := h.isArtinian_op_quotient_pow hs hP0 k
    have hk' : PIROre.opIdeal (P ^ k) ≤ PIROre.opIdeal (h.sat hs I) := fun y hy => hk hy
    exact isArtinian_of_surjective _ (Submodule.factor hk') (Submodule.factor_surjective hk')
  obtain ⟨s, hs', hsx⟩ := hleast (h.sat hs I) (h.le_sat hs I) hart' hx
  obtain ⟨t, ht⟩ := h.exists_left_inv hs hs'
  refine hL.ne_top ((Ideal.eq_top_iff_one L).mpr ?_)
  have := L.add_mem (hPL ht) (L.mul_mem_left t (hle hsx))
  rwa [sub_add_cancel] at this

/-- **A prime left Noetherian right FPF ring is right Noetherian.** -/
theorem P_64_right (h : Hyp R) : P_64.right R := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · change IsNoetherianRing Rᵐᵒᵖ
    infer_instance
  refine VRingNoetherian.noetherianRing_of_fg_essential fun E hE => ?_
  -- `E ⊇ d R ⊇ I ≠ 0`
  obtain ⟨x, hx0, hx⟩ := h.bounded E hE
  let X : Ideal R :=
    { carrier := {y | ∀ r, op (r * y) ∈ E}
      zero_mem' := fun r => by simp
      add_mem' := fun ha hb r => by rw [mul_add, op_add]; exact E.add_mem (ha r) (hb r)
      smul_mem' := fun a y hy r => by rw [smul_eq_mul, ← mul_assoc]; exact hy _ }
  have hX2 : X.IsTwoSided := ⟨fun s hy r => by
    rw [← mul_assoc, op_mul]; exact E.mul_mem_left _ (hy r)⟩
  obtain ⟨d, hdX, hd⟩ := h.exists_regular X fun hbot =>
    hx0 ((Submodule.eq_bot_iff X).mp hbot x hx)
  have hdE : Ideal.span {op d} ≤ E :=
    (Ideal.span_singleton_le_iff_mem E).mpr (by simpa using hdX 1)
  obtain ⟨I, hI2, hI, hId⟩ := h.exists_ideal_le_mul (M := ⊥) bot_ne_top fun x hx =>
    (Submodule.mem_bot R).mpr (hd.2 x hx)
  have hIle : PIROre.opIdeal I ≤ Ideal.span {op d} := fun y hy => by
    obtain ⟨b, hb⟩ := hId _ hy
    exact Ideal.mem_span_singleton'.mpr ⟨op b, unop_injective (by simpa using hb.symm)⟩
  -- by Hopkins' theorem `R ⧸ I` is right Noetherian
  have hart := h.isArtinian_op_quotient I hI
  have hart' : IsArtinianRing (Rᵐᵒᵖ ⧸ PIROre.opIdeal I) :=
    (Lenagan.quotientSubmoduleOrderIso (PIROre.opIdeal I)).symm.strictMono.wellFoundedLT
  have hnoeth : IsNoetherian Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ PIROre.opIdeal I) :=
    isNoetherian_iff.mpr (Lenagan.quotientSubmoduleOrderIso
      (PIROre.opIdeal I)).strictMono.wellFoundedGT
  have : IsNoetherian Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ Ideal.span {op d}) :=
    isNoetherian_of_surjective (f := Submodule.factor hIle)
      (LinearMap.range_eq_top.mpr (Submodule.factor_surjective hIle))
  refine Submodule.fg_of_fg_map_of_fg_inf_ker (Ideal.span {op d}).mkQ
    (IsNoetherian.noetherian _) ?_
  rw [Submodule.ker_mkQ, inf_eq_right.mpr hdE]
  exact Submodule.fg_span_singleton _

end Noetherian

end DartLean.CrossedPrime
