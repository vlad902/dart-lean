module

public import DartLean.Slop.Duo.YuQuasiDuo
public import DartLean.RingProperties.P_2.Def
public import DartLean.RingProperties.P_32.Def
public import DartLean.Slop.RingProperties.P_34.Def
public import DartLean.Slop.RingProperties.P_45.Def
public import DartLean.Slop.RingProperties.P_46.Def
public import DartLean.Slop.RingProperties.P_74.Def
public import DartLean.Slop.RingProperties.P_81.Def
public import DartLean.Slop.RingTheorems.T_100013
public import DartLean.Slop.RingTheorems.T_100030
public import DartLean.Slop.RingTheorems.T_127
public import DartLean.Slop.RingTheorems.T_170

@[expose] public section

universe u

namespace DartLean

/-! # Quasi-duo calculus (Lam–Dugas §4, Yu §2)

T. Y. Lam and A. S. Dugas, *Quasi-duo rings and stable range descent*, J. Pure Appl. Algebra
**195** (2005), 243–259; H.-P. Yu, *On quasi-duo rings*, Glasgow Math. J. **37** (1995), 21–31.
All lemmas are left-handed (`P_96.left`); right-handed forms go through `Rᵐᵒᵖ`.

* `P_2_of_P_74_left_of_P_96_left` — left primitive + left quasi-duo ⟹ division ring (LD 4.1);
* `exists_mul_mul_self_of_P_96_left` — left quasi-duo: `x = xyx ⟹ x ∈ R x²` (LD 4.9(2) key step);
* `P_45_of_P_96_left_of_P_46` / `P_45_of_P_96_right_of_P_46` — quasi-duo + π-regular ⟹ strongly
  π-regular (LD 4.9(2));
* `P_96_left_of_P_81_left_of_P_32` — left Kasch + semicommutative ⟹ left quasi-duo (LD 4.11);
* `isVonNeumannRegular_of_isReduced_of_P_46` — reduced + π-regular ⟹ von Neumann regular;
* `P_96_left_of_quotient_jacobson` — left quasi-duo lifts from `R ⧸ J(R)`;
* `P_96_left_of_P_34_of_P_46` — 2-primal + π-regular ⟹ left quasi-duo (LD 4.9(3)). -/

namespace LDQD

open MulOpposite YuQD

variable {R : Type u} [Ring R]

/-- **Lam–Dugas Prop. 4.1 (left).** A left primitive left quasi-duo ring is a division ring. -/
theorem P_2_of_P_74_left_of_P_96_left (hp : P_74.left R) (hqd : P_96.left R) : P_2 R := by
  obtain ⟨M, _, _, hs, hf⟩ := hp
  have : Nontrivial M := IsSimpleModule.nontrivial R M
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  have hmax := IsSimpleModule.ker_toSpanSingleton_isMaximal R hm
  have hbot : LinearMap.ker (LinearMap.toSpanSingleton R M m) = ⊥ := by
    rw [eq_bot_iff]
    intro r hr
    have hrm : r • m = 0 := by simpa using hr
    rw [Submodule.mem_bot]
    refine FaithfulSMul.eq_of_smul_eq_smul (α := M) fun q => ?_
    rw [zero_smul]
    exact smul_eq_zero_of_P_96_left hqd hm hrm q
  rw [hbot] at hmax
  have : Nontrivial R := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hmax.ne_top (Subsingleton.elim _ _)
  exact isDivisionRing_of_bot_isMaximal hmax

/-- Left quasi-duo: a von Neumann regular element `x = xyx` satisfies `x ∈ R x²`. -/
theorem exists_mul_mul_self_of_P_96_left (hqd : P_96.left R) {x y : R} (h : x * y * x = x) :
    ∃ r : R, r * (x * x) = x := by
  have htop : Ideal.span {x, x * y - 1} = ⊤ := by
    by_contra hne
    obtain ⟨L, hL, hle⟩ := Ideal.exists_le_maximal _ hne
    have hx : x ∈ L := hle (Ideal.subset_span (by simp))
    have h2 : x * y - 1 ∈ L := hle (Ideal.subset_span (by simp))
    have hxy : x * y ∈ L := hqd L hL x hx y
    have : (1 : R) ∈ L := by simpa using L.sub_mem hxy h2
    exact hL.ne_top ((Ideal.eq_top_iff_one L).mpr this)
  have h1 : (1 : R) ∈ Ideal.span {x, x * y - 1} := htop ▸ Submodule.mem_top
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp h1
  refine ⟨a, ?_⟩
  calc a * (x * x) = (a * x + b * (x * y - 1)) * x - b * (x * y * x - x) := by noncomm_ring
    _ = x := by rw [hab, h, sub_self, mul_zero, sub_zero, one_mul]

/-- Left quasi-duo + π-regular: `aⁿ ∈ R aⁿ⁺¹`. -/
theorem exists_pow_eq_mul_pow_succ (hqd : P_96.left R) (hpi : P_46 R) (a : R) :
    ∃ (n : ℕ) (z : R), 0 < n ∧ a ^ n = z * a ^ (n + 1) := by
  obtain ⟨y, n, hn, h⟩ := hpi a
  obtain ⟨r, hr⟩ := exists_mul_mul_self_of_P_96_left hqd h
  refine ⟨n, r * a ^ (n - 1), hn, ?_⟩
  rw [mul_assoc, ← pow_add, show n - 1 + (n + 1) = n + n by omega, pow_add, hr]

/-- **Lam–Dugas Cor. 4.9(2), as stated (right):** right quasi-duo + π-regular ⟹ strongly
π-regular. -/
theorem P_45_of_P_96_right_of_P_46 (hqd : P_96.right R) (hpi : P_46 R) : P_45 R := by
  intro x
  obtain ⟨n, z, hn, h⟩ :=
    exists_pow_eq_mul_pow_succ (R := Rᵐᵒᵖ) hqd (P_46.symmetric hpi) (op x)
  refine ⟨n, unop z, hn, op_injective ?_⟩
  simpa using h

/-- **Lam–Dugas Cor. 4.9(2), mirror (left).** -/
theorem P_45_of_P_96_left_of_P_46 (hqd : P_96.left R) (hpi : P_46 R) : P_45 R := by
  refine (SymmetricRingProperty.symmetric_iff R P_45).mpr fun x => ?_
  obtain ⟨n, z, hn, h⟩ := exists_pow_eq_mul_pow_succ hqd hpi (unop x)
  refine ⟨n, op z, hn, unop_injective ?_⟩
  simpa using h

/-- **Lam–Dugas Prop. 4.11 (left).** Left Kasch + semicommutative ⟹ left quasi-duo. -/
theorem P_96_left_of_P_81_left_of_P_32 (hk : P_81.left R) (hs : P_32 R) : P_96.left R := by
  intro I hI x hx r
  have : IsSimpleModule R (R ⧸ I) := isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp hI)
  obtain ⟨J, -, ⟨e⟩⟩ := hk (R ⧸ I) this
  set a : R := (e (Submodule.Quotient.mk 1) : R)
  have key : ∀ t : R, t ∈ I ↔ t * a = 0 := by
    intro t
    have : t * a = (e (Submodule.Quotient.mk t) : R) := by
      rw [show (Submodule.Quotient.mk t : R ⧸ I) = t • Submodule.Quotient.mk 1 by
        rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one], map_smul]
      rfl
    rw [this, ← Submodule.Quotient.mk_eq_zero, ZeroMemClass.coe_eq_zero,
      LinearEquiv.map_eq_zero_iff]
  rw [key] at hx ⊢
  exact hs x a hx r

/-- Reduced + π-regular ⟹ von Neumann regular. -/
theorem isVonNeumannRegular_of_isReduced_of_P_46 [IsReduced R] (hpi : P_46 R) :
    IsVonNeumannRegular R := by
  intro a
  obtain ⟨y, n, hn, h⟩ := hpi a
  -- `aⁿ (1 - y aⁿ) = 0`; peel off powers of `a` using reducedness
  have peel : ∀ k : ℕ, ∀ w : R, a ^ (k + 1) * w = 0 → a * w = 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro w hw
      apply ih w
      have h2 : a * (a * (a ^ k * w)) = 0 := by
        rw [← hw, pow_succ', pow_succ']; noncomm_ring
      have := DartLean.DistributiveNoetherianDuo.mul_mul_eq_zero h2 (a ^ k * w)
      have hsq : (a * (a ^ k * w)) ^ 2 = 0 := by
        rw [sq]; simpa [mul_assoc] using this
      rw [pow_succ', mul_assoc]
      exact IsReduced.eq_zero _ ⟨2, hsq⟩
  have hw : a ^ (n - 1 + 1) * (1 - y * a ^ n) = 0 := by
    rw [Nat.sub_add_cancel hn, mul_sub, mul_one, ← mul_assoc, h, sub_self]
  have := peel _ _ hw
  refine ⟨y * a ^ (n - 1), ?_⟩
  rw [mul_sub, mul_one, sub_eq_zero] at this
  calc a = a * (y * a ^ n) := this
    _ = a * (y * a ^ (n - 1)) * a := by
      rw [mul_assoc, mul_assoc, ← pow_succ, Nat.sub_add_cancel hn]

/-- π-regularity passes to surjective images. -/
theorem P_46_of_surjective {S : Type*} [Ring S] (f : R →+* S) (hf : Function.Surjective f)
    (h : P_46 R) : P_46 S := by
  intro b
  obtain ⟨a, rfl⟩ := hf b
  obtain ⟨y, n, hn, hy⟩ := h a
  exact ⟨f y, n, hn, by simpa using congrArg f hy⟩

/-- Left quasi-duo lifts from `R ⧸ J(R)` (every maximal left ideal contains `J(R)`). -/
theorem P_96_left_of_quotient_jacobson (h : P_96.left (R ⧸ Ring.jacobson R)) : P_96.left R := by
  intro M hM x hx r
  have hJ : Ring.jacobson R ≤ M := Ring.jacobson_le_of_isMaximal (m := M)
  let π := Ideal.Quotient.mk (Ring.jacobson R)
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  have hback : ∀ t : R, π t ∈ M.map π → t ∈ M := by
    intro t ht
    obtain ⟨m, hm, hmt⟩ := (Ideal.mem_map_iff_of_surjective π hπ).mp ht
    have : t - m ∈ Ring.jacobson R := by
      rw [← Ideal.Quotient.eq]; exact hmt.symm
    simpa using M.add_mem (hJ this) hm
  rcases Ideal.map_eq_top_or_isMaximal_of_surjective π hπ hM with htop | hmax
  · exact hback _ (htop ▸ Submodule.mem_top)
  · exact hback _ (by simpa using h _ hmax (π x) (Ideal.mem_map_of_mem π hx) (π r))

/-- In a 2-primal ring every nilpotent element lies in `J(R)` (the nilpotents form the prime
radical, a nil ideal). -/
theorem mem_jacobson_of_isNilpotent_of_P_34 (h : P_34 R) {x : R} (hx : IsNilpotent x) :
    x ∈ Ring.jacobson R := by
  have hrad := DartLean.T_100030 h
  have hxP : x ∈ primeRadical R := by
    rw [← SetLike.mem_coe, hrad]; exact hx
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
  intro y
  have : y * x ∈ primeRadical R := (primeRadical R).mul_mem_left y x hxP
  have : IsNilpotent (y * x) := by
    rw [← SetLike.mem_coe, hrad] at this; exact this
  exact this.isUnit_one_add

/-- **Lam–Dugas Cor. 4.9(3) (left half).** A 2-primal π-regular ring is left quasi-duo; `R ⧸ J(R)`
is reduced (J is nil, nilpotents lie in J) and π-regular, hence strongly regular, hence duo. -/
theorem P_96_left_of_P_34_of_P_46 (h2 : P_34 R) (hpi : P_46 R) : P_96.left R := by
  have hnil : ∀ x ∈ Ring.jacobson R, IsNilpotent x := (T_127 hpi).2
  have hred : IsReduced (R ⧸ Ring.jacobson R) := by
    refine ⟨fun z hz => ?_⟩
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨n, hn⟩ := hz
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hn
    obtain ⟨m, hm⟩ := hnil _ hn
    rw [← pow_mul] at hm
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact mem_jacobson_of_isNilpotent_of_P_34 h2 ⟨_, hm⟩
  have hpiQ : P_46 (R ⧸ Ring.jacobson R) :=
    P_46_of_surjective _ Ideal.Quotient.mk_surjective hpi
  have hsr : P_12 (R ⧸ Ring.jacobson R) := ⟨isVonNeumannRegular_of_isReduced_of_P_46 hpiQ, hred⟩
  exact P_96_left_of_quotient_jacobson (P_96_left_of_P_84_left (T_170_duo_left_of_stronglyRegular hsr))

end LDQD

end DartLean
