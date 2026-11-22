module

public import DartLean.Slop.Rings.R_145.HahnMaximalModule
public import DartLean.Slop.Idealization.TrivialExtensionBezout
public import Mathlib.Algebra.TrivSqZeroExt.Ideal

@[expose] public section

universe u

namespace DartLean

/-!
# Trivial extensions `A ⋉ M` over an arbitrary commutative base ring

`DartLean/Slop/Idealization/TrivialExtensionOverInt.lean` and `.../TrivialExtensionBezout.lean` develop the
ideal theory of `T(ℤ, M)` for `M` divisible and uniserial (DART's `RING_000063`).  Shores–Wiegand's
torch ring `RING_000145 = T(R_144, Q/S_ℳ)` needs exactly the same lemmas over a general base, so
they are re-proved here for an arbitrary commutative ring `A`:

* `TorchExt.isBezout_trivSqZeroExt` — `A ⋉ M` is Bézout when `A` is Bézout and `M` is divisible
  and uniserial.  This is the effective content of Shores–Wiegand's appeal to Jensen
  ("since `S` is arithmetical and semilocal, it is Bezout"): no arithmetical/semilocal detour is
  needed, the two-case split along `P = 0 ⋉ M` does it directly.
* `TorchExt.kerIdeal_isPrime`, `kerIdeal_le_of_isPrime`, `kerIdeal_ne_bot`, `quotKerEquiv` —
  `P = 0 ⋉ M` is the unique minimal prime and `A ⋉ M ⧸ P ≅ A`.
* `TorchExt.ideal_le_total_of_le_kerIdeal` — the ideals below `P` are the submodules of `M`.
* `TorchExt.isUniserial` — `A ⋉ M` is uniserial when `A` is.

Reference: T. S. Shores and R. Wiegand, *Rings whose finitely generated modules are direct sums of
cyclics*, J. Algebra **32** (1974), 152–172, (3.13) and Example 4.5.
-/

namespace TorchExt

open TrivSqZeroExt

variable {A : Type u} {M : Type u} [CommRing A] [AddCommGroup M] [Module A M] [Module Aᵐᵒᵖ M]
  [IsCentralScalar A M]

/-- `A ⋉ M ↠ A`. -/
def fstRingHom (A : Type u) (M : Type u) [CommRing A] [AddCommGroup M] [Module A M]
    [Module Aᵐᵒᵖ M] [IsCentralScalar A M] : TrivSqZeroExt A M →+* A :=
  (fstHom A A M).toRingHom

@[simp] theorem fstRingHom_apply (z : TrivSqZeroExt A M) : fstRingHom A M z = z.fst := rfl

theorem fstRingHom_surjective : Function.Surjective (fstRingHom A M) :=
  fun a => ⟨inl a, by simp [fstRingHom]⟩

theorem mem_kerIdeal_iff_fst {x : TrivSqZeroExt A M} : x ∈ kerIdeal A M ↔ x.fst = 0 := by
  simp [kerIdeal, RingHom.mem_ker]

theorem ker_fstRingHom : RingHom.ker (fstRingHom A M) = kerIdeal A M := rfl

omit [IsCentralScalar A M] in
/-- `z · (0, y) = (0, z.fst • y)`. -/
theorem mul_inr (z : TrivSqZeroExt A M) (y : M) : z * inr y = inr (fst z • y) := by
  refine TrivSqZeroExt.ext ?_ ?_
  · rw [fst_mul, fst_inr, mul_zero, fst_inr]
  · rw [snd_mul, snd_inr, fst_inr, MulOpposite.op_zero, zero_smul, add_zero, snd_inr]

/-! ### `P = 0 ⋉ M` -/

theorem kerIdeal_ne_bot [Nontrivial M] : kerIdeal A M ≠ ⊥ := by
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  intro h
  have hmem : (inr m : TrivSqZeroExt A M) ∈ kerIdeal A M := mem_kerIdeal_iff_fst.mpr (by simp)
  rw [h, Ideal.mem_bot] at hmem
  exact hm (by simpa using congrArg TrivSqZeroExt.snd hmem)

theorem kerIdeal_isPrime [IsDomain A] : (kerIdeal A M).IsPrime := by
  constructor
  · intro h
    have h1 : (1 : TrivSqZeroExt A M) ∈ kerIdeal A M := h ▸ Submodule.mem_top
    rw [mem_kerIdeal_iff_fst, fst_one] at h1
    exact one_ne_zero h1
  · intro x y hxy
    rw [mem_kerIdeal_iff_fst, fst_mul] at hxy
    rcases mul_eq_zero.mp hxy with h | h
    · exact Or.inl (mem_kerIdeal_iff_fst.mpr h)
    · exact Or.inr (mem_kerIdeal_iff_fst.mpr h)

theorem kerIdeal_le_of_isPrime (Q : Ideal (TrivSqZeroExt A M)) (hQ : Q.IsPrime) :
    kerIdeal A M ≤ Q := by
  intro x hx
  rw [mem_kerIdeal_iff_fst] at hx
  have hsq : x * x = 0 := by
    refine TrivSqZeroExt.ext ?_ ?_
    · simp [fst_mul, hx]
    · simp [snd_mul, hx]
  rcases hQ.mem_or_mem (show x * x ∈ Q from hsq ▸ Q.zero_mem) with h | h <;> exact h

/-- `A ⋉ M ⧸ P ≅ A`. -/
noncomputable def quotKerEquiv : (TrivSqZeroExt A M ⧸ kerIdeal A M) ≃+* A :=
  (Ideal.quotEquivOfEq ker_fstRingHom.symm).trans
    (RingHom.quotientKerEquivOfSurjective fstRingHom_surjective)

/-! ### Ideals below `P` are submodules of `M` -/

/-- The `A`-submodule of `M` cut out by an ideal of `A ⋉ M`. -/
def idealToSub (I : Ideal (TrivSqZeroExt A M)) : Submodule A M where
  carrier := {m : M | (inr m : TrivSqZeroExt A M) ∈ I}
  add_mem' := fun {p q} hp hq => by
    simp only [Set.mem_ofPred_eq] at *
    rw [inr_add]; exact I.add_mem hp hq
  zero_mem' := by simp only [Set.mem_ofPred_eq, inr_zero]; exact I.zero_mem
  smul_mem' := fun c {p} hp => by
    simp only [Set.mem_ofPred_eq] at *
    rw [← inl_mul_inr]
    exact I.mul_mem_left _ hp

theorem le_of_idealToSub_le {I J : Ideal (TrivSqZeroExt A M)} (hI : I ≤ kerIdeal A M)
    (h : idealToSub I ≤ idealToSub J) : I ≤ J := by
  intro x hx
  have hx0 : x = inr x.snd := (mem_kerIdeal_iff_inr A M x).mp (hI hx)
  have hmem : x.snd ∈ idealToSub I := by
    change (inr x.snd : TrivSqZeroExt A M) ∈ I
    rwa [← hx0]
  have h2 : (inr x.snd : TrivSqZeroExt A M) ∈ J := h hmem
  rwa [← hx0] at h2

/-- **`P = 0 ⋉ M` is uniserial** when `M` is. -/
theorem ideal_le_total_of_le_kerIdeal
    (hcmp : ∀ x y : M, (∃ n : A, n • x = y) ∨ (∃ n : A, n • y = x))
    (I J : Ideal (TrivSqZeroExt A M)) (hI : I ≤ kerIdeal A M) (hJ : J ≤ kerIdeal A M) :
    I ≤ J ∨ J ≤ I := by
  rcases submodule_le_total_of_cyclic_comparable hcmp (idealToSub I) (idealToSub J) with h | h
  · exact Or.inl (le_of_idealToSub_le hI h)
  · exact Or.inr (le_of_idealToSub_le hJ h)

/-! ### Ideals not below `P` -/

/-- If `z ∈ I` has `z.fst ≠ 0` and `M` is divisible, the whole square-zero ideal lies in `(z)`. -/
theorem kerIdeal_le_span_singleton (hdiv : ∀ a : A, a ≠ 0 → ∀ y : M, ∃ w, a • w = y)
    {z : TrivSqZeroExt A M} (hz : fst z ≠ 0) :
    kerIdeal A M ≤ Ideal.span {z} := by
  intro x hx
  obtain ⟨w, hw⟩ := hdiv (fst z) hz (snd x)
  have hxeq : x = z * inr w := by
    refine TrivSqZeroExt.ext ?_ ?_
    · rw [mem_kerIdeal_iff_fst.mp hx, fst_mul, fst_inr, mul_zero]
    · rw [snd_mul, snd_inr, fst_inr, MulOpposite.op_zero, zero_smul, add_zero, hw]
  rw [hxeq]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

theorem kerIdeal_le_of_not_le (hdiv : ∀ a : A, a ≠ 0 → ∀ y : M, ∃ w, a • w = y)
    {I : Ideal (TrivSqZeroExt A M)} (h : ¬ I ≤ kerIdeal A M) : kerIdeal A M ≤ I := by
  obtain ⟨z, hzI, hz⟩ : ∃ z ∈ I, fst z ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h fun x hx => mem_kerIdeal_iff_fst.mpr (hc x hx)
  refine le_trans (kerIdeal_le_span_singleton hdiv hz) ?_
  rw [Ideal.span_le, Set.singleton_subset_iff]
  exact hzI

/-- **A finitely generated ideal not contained in `0 ⋉ M` is principal**, when `A` is Bézout and
`M` is divisible. -/
theorem isPrincipal_of_not_le_kerIdeal [IsBezout A]
    (hdiv : ∀ a : A, a ≠ 0 → ∀ y : M, ∃ w, a • w = y)
    (I : Ideal (TrivSqZeroExt A M)) (hfg : I.FG) (h : ¬ I ≤ kerIdeal A M) :
    Submodule.IsPrincipal I := by
  obtain ⟨z, hzI, hz⟩ : ∃ z ∈ I, fst z ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h fun x hx => mem_kerIdeal_iff_fst.mpr (hc x hx)
  have hfgmap : (Ideal.map (fstRingHom A M) I).FG := by
    classical
    obtain ⟨S, hS⟩ := hfg
    refine ⟨S.image (fstRingHom A M), ?_⟩
    rw [Finset.coe_image, ← Ideal.map_span, hS]
  obtain ⟨a₀, ha₀'⟩ := IsBezout.isPrincipal_of_FG (Ideal.map (fstRingHom A M) I) hfgmap
  have ha₀ : Ideal.map (fstRingHom A M) I = Ideal.span {a₀} := ha₀'
  have hzmem : fst z ∈ Ideal.map (fstRingHom A M) I := Ideal.mem_map_of_mem _ hzI
  have ha₀ne : a₀ ≠ 0 := by
    rintro rfl
    rw [ha₀, Ideal.span_singleton_eq_bot.mpr rfl, Ideal.mem_bot] at hzmem
    exact hz hzmem
  obtain ⟨z₀, hz₀I, hz₀f⟩ :=
    (Ideal.mem_map_iff_of_surjective (fstRingHom A M) fstRingHom_surjective).mp
      (show a₀ ∈ Ideal.map (fstRingHom A M) I from ha₀ ▸ Ideal.mem_span_singleton_self a₀)
  have hz₀ : fst z₀ = a₀ := hz₀f
  refine ⟨z₀, le_antisymm (fun w hw => ?_) ?_⟩
  · have hwf : fst w ∈ Ideal.span {a₀} := ha₀ ▸ Ideal.mem_map_of_mem _ hw
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hwf
    have hker : w - inl c * z₀ ∈ kerIdeal A M := by
      refine mem_kerIdeal_iff_fst.mpr ?_
      rw [TrivSqZeroExt.fst_sub, fst_mul, fst_inl, hz₀, hc]
      ring
    have h1 : w - inl c * z₀ ∈ Ideal.span {z₀} :=
      kerIdeal_le_span_singleton hdiv (z := z₀) (by rw [hz₀]; exact ha₀ne) hker
    have h2 : (inl c : TrivSqZeroExt A M) * z₀ ∈ Ideal.span {z₀} :=
      Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    simpa using Ideal.add_mem _ h1 h2
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact hz₀I

/-- **`A ⋉ M` is Bézout** when `A` is Bézout and `M` is divisible and uniserial. -/
theorem isBezout_trivSqZeroExt [IsBezout A]
    (hdiv : ∀ a : A, a ≠ 0 → ∀ y : M, ∃ w, a • w = y)
    (hcmp : ∀ x y : M, (∃ n : A, n • x = y) ∨ (∃ n : A, n • y = x)) :
    IsBezout (TrivSqZeroExt A M) where
  isPrincipal_of_FG I hI := by
    by_cases h : I ≤ kerIdeal A M
    · exact isPrincipal_of_fg_of_chain_below
        (fun J K hJ hK => ideal_le_total_of_le_kerIdeal hcmp J K hJ hK) I h hI
    · exact isPrincipal_of_not_le_kerIdeal hdiv I hI h

/-- **`A ⋉ M` is uniserial** when `A` is uniserial and `M` is a divisible uniserial module. -/
theorem isUniserial (hdiv : ∀ a : A, a ≠ 0 → ∀ y : M, ∃ w, a • w = y)
    (hcmp : ∀ x y : M, (∃ n : A, n • x = y) ∨ (∃ n : A, n • y = x))
    (hA : Torch.IsUniserial A) : Torch.IsUniserial (TrivSqZeroExt A M) := by
  intro I J
  by_cases hI : I ≤ kerIdeal A M <;> by_cases hJ : J ≤ kerIdeal A M
  · exact ideal_le_total_of_le_kerIdeal hcmp I J hI hJ
  · exact Or.inl (le_trans hI (kerIdeal_le_of_not_le hdiv hJ))
  · exact Or.inr (le_trans hJ (kerIdeal_le_of_not_le hdiv hI))
  · have hkI : kerIdeal A M ≤ I := kerIdeal_le_of_not_le hdiv hI
    have hkJ : kerIdeal A M ≤ J := kerIdeal_le_of_not_le hdiv hJ
    have hIeq : Ideal.comap (fstRingHom A M) (Ideal.map (fstRingHom A M) I) = I := by
      rw [Ideal.comap_map_of_surjective (fstRingHom A M) fstRingHom_surjective]
      exact sup_eq_left.mpr hkI
    have hJeq : Ideal.comap (fstRingHom A M) (Ideal.map (fstRingHom A M) J) = J := by
      rw [Ideal.comap_map_of_surjective (fstRingHom A M) fstRingHom_surjective]
      exact sup_eq_left.mpr hkJ
    rcases hA (Ideal.map (fstRingHom A M) I) (Ideal.map (fstRingHom A M) J) with h | h
    · refine Or.inl fun w hw => ?_
      rw [← hJeq]
      exact h (Ideal.mem_map_of_mem (fstRingHom A M) hw)
    · refine Or.inr fun w hw => ?_
      rw [← hIeq]
      exact h (Ideal.mem_map_of_mem (fstRingHom A M) hw)

omit [Module A M] [Module Aᵐᵒᵖ M] [IsCentralScalar A M] in
@[simp] theorem fst_inl_add_inr (a : A) (m : M) :
    fst (inl a + inr m : TrivSqZeroExt A M) = a := by simp

omit [Module A M] [Module Aᵐᵒᵖ M] [IsCentralScalar A M] in
@[simp] theorem snd_inl_add_inr (a : A) (m : M) :
    snd (inl a + inr m : TrivSqZeroExt A M) = m := by simp

section MapTE

variable {B N : Type u} [CommRing B] [AddCommGroup N] [Module B N] [Module Bᵐᵒᵖ N]
  [IsCentralScalar B N]

/-- Base change of a trivial extension along a ring hom `f : A →+* B` and an `f`-semilinear
map `g : M → N`. -/
def mapTE (f : A →+* B) (g : M → N) (hg0 : g 0 = 0) (hgadd : ∀ m n, g (m + n) = g m + g n)
    (hgsmul : ∀ (a : A) (m : M), g (a • m) = f a • g m) :
    TrivSqZeroExt A M →+* TrivSqZeroExt B N where
  toFun z := inl (f (fst z)) + inr (g (snd z))
  map_one' := by refine TrivSqZeroExt.ext ?_ ?_ <;> simp [hg0]
  map_zero' := by refine TrivSqZeroExt.ext ?_ ?_ <;> simp [hg0]
  map_add' z w := by refine TrivSqZeroExt.ext ?_ ?_ <;> simp [hgadd]
  map_mul' z w := by
    refine TrivSqZeroExt.ext ?_ ?_
    · simp
    · simp only [fst_inl_add_inr, snd_inl_add_inr, snd_mul, op_smul_eq_smul, hgadd, hgsmul,
        fst_mul, map_mul]

@[simp] theorem fst_mapTE (f : A →+* B) (g : M → N) (hg0 hgadd hgsmul) (z : TrivSqZeroExt A M) :
    fst (mapTE f g hg0 hgadd hgsmul z) = f (fst z) := by
  simp [mapTE]

@[simp] theorem snd_mapTE (f : A →+* B) (g : M → N) (hg0 hgadd hgsmul) (z : TrivSqZeroExt A M) :
    snd (mapTE f g hg0 hgadd hgsmul z) = g (snd z) := by
  simp [mapTE]

end MapTE

omit [IsCentralScalar A M] in
/-- `snd (inl a * z) = a • snd z`. -/
theorem snd_inl_mul (a : A) (z : TrivSqZeroExt A M) : snd (inl a * z) = a • snd z := by
  rw [snd_mul, fst_inl, snd_inl, smul_zero, add_zero]

omit [IsCentralScalar A M] in
/-- `fst (inl a * z) = a * fst z`. -/
theorem fst_inl_mul (a : A) (z : TrivSqZeroExt A M) : fst (inl a * z) = a * fst z := by
  rw [fst_mul, fst_inl]

omit [IsCentralScalar A M] in
theorem inl_mul_eq_inl_mul {a : A} {z w : TrivSqZeroExt A M} (hf : fst z = fst w)
    (hs : a • snd z = a • snd w) : inl a * z = inl a * w := by
  refine TrivSqZeroExt.ext ?_ ?_
  · rw [fst_inl_mul, fst_inl_mul, hf]
  · rw [snd_inl_mul, snd_inl_mul, hs]

/-- An element of `A ⋉ M` is a unit as soon as its first coordinate is. -/
theorem isUnit_of_isUnit_fst {z : TrivSqZeroExt A M} (h : IsUnit (fst z)) : IsUnit z := by
  obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp h
  set w : TrivSqZeroExt A M := inl u + inr (-((u * u) • snd z)) with hw
  have hwf : fst w = u := by rw [hw]; simp
  have hws : snd w = -((u * u) • snd z) := by rw [hw]; simp
  refine isUnit_iff_exists_inv.mpr ⟨w, ?_⟩
  refine TrivSqZeroExt.ext ?_ ?_
  · rw [fst_mul, fst_one, hwf]
    exact hu
  · rw [snd_mul, snd_one, op_smul_eq_smul, hwf, hws, smul_neg, smul_smul, ← mul_assoc, hu,
      one_mul, neg_add_cancel]

/-! ### Maximality -/

/-- If `I` and `J` sit inside `P = 0 ⋉ M`, the submodule of `I ⊔ J` is the sum of the
submodules. -/
theorem mem_idealToSub_sup {I J : Ideal (TrivSqZeroExt A M)} (hI : I ≤ kerIdeal A M)
    (hJ : J ≤ kerIdeal A M) {w : M} (hw : (inr w : TrivSqZeroExt A M) ∈ I ⊔ J) :
    w ∈ idealToSub I ⊔ idealToSub J := by
  rw [Submodule.mem_sup] at hw
  obtain ⟨a, ha, b, hb, hab⟩ := hw
  have ha' : a = inr a.snd := (mem_kerIdeal_iff_inr A M a).mp (hI ha)
  have hb' : b = inr b.snd := (mem_kerIdeal_iff_inr A M b).mp (hJ hb)
  have hsum : w = a.snd + b.snd := by
    have := congrArg TrivSqZeroExt.snd hab
    simpa using this.symm
  rw [hsum]
  refine Submodule.add_mem_sup ?_ ?_
  · change (inr a.snd : TrivSqZeroExt A M) ∈ I
    rwa [← ha']
  · change (inr b.snd : TrivSqZeroExt A M) ∈ J
    rwa [← hb']

/-- **Shores–Wiegand (3.13): `A ⋉ M` is a maximal valuation ring**, when `A` is a maximal
valuation ring and `M` is a divisible uniserial `A`-module in which every pairwise soluble system
of congruences is soluble.

The proof is theirs verbatim.  A system `x ≡ rᵢ (mod Jᵢ)`: if every `Jᵢ` contains
`P = 0 ⋉ M` the system descends to `A ⋉ M ⧸ P ≅ A`, and any lift of a solution there works.
Otherwise some `J_{i₀}` is *contained* in `P` (the ideals of `A ⋉ M` form a chain), the
congruences with `Jᵢ ⊇ P` are implied by that one, and the remaining ones are a system of
congruences inside the module `M`. -/
theorem isMaximalCongruence_trivSqZeroExt
    (hdiv : ∀ a : A, a ≠ 0 → ∀ y : M, ∃ w, a • w = y)
    (hcmp : ∀ x y : M, (∃ n : A, n • x = y) ∨ (∃ n : A, n • y = x))
    (hA : Torch.IsMaximalValuationRing A)
    (hM : Torch.IsModuleMaximalCongruence A M) :
    Torch.IsMaximalCongruence (TrivSqZeroExt A M) := by
  classical
  intro ι r J hpair
  by_cases hall : ∀ i, kerIdeal A M ≤ J i
  · -- every modulus contains `P`: descend to `A`
    have hpair' : ∀ i j, fst (r i) - fst (r j) ∈
        Ideal.map (fstRingHom A M) (J i) ⊔ Ideal.map (fstRingHom A M) (J j) := by
      intro i j
      rw [← Ideal.map_sup]
      have hfs : fst (r i) - fst (r j) = fstRingHom A M (r i - r j) := by
        rw [map_sub]; rfl
      rw [hfs]
      exact Ideal.mem_map_of_mem (fstRingHom A M) (hpair i j)
    obtain ⟨z, hz⟩ := hA.2 ι (fun i => fst (r i)) (fun i => Ideal.map (fstRingHom A M) (J i))
      hpair'
    refine ⟨inl z, fun i => ?_⟩
    have hJeq : Ideal.comap (fstRingHom A M) (Ideal.map (fstRingHom A M) (J i)) = J i := by
      rw [Ideal.comap_map_of_surjective (fstRingHom A M) fstRingHom_surjective]
      exact sup_eq_left.mpr (hall i)
    rw [← hJeq, Ideal.mem_comap]
    have hfs : fstRingHom A M ((inl z : TrivSqZeroExt A M) - r i) = z - fst (r i) := by
      rw [map_sub]; rfl
    rw [hfs]
    exact hz i
  · -- some modulus is contained in `P`
    push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    have huni := isUniserial hdiv hcmp hA.1
    have hi₀' : J i₀ ≤ kerIdeal A M := (huni (J i₀) (kerIdeal A M)).resolve_right hi₀
    set S := {i : ι // J i ≤ kerIdeal A M} with hS
    have hpairS : ∀ i j : S, (snd (r i.val) - snd (r i₀)) - (snd (r j.val) - snd (r i₀)) ∈
        idealToSub (J i.val) ⊔ idealToSub (J j.val) := by
      rintro ⟨i, hi⟩ ⟨j, hj⟩
      have hd := hpair i j
      have hker : r i - r j ∈ kerIdeal A M := le_trans (sup_le hi hj) le_rfl hd
      have hinr : (r i - r j : TrivSqZeroExt A M) = inr (snd (r i) - snd (r j)) := by
        have := (mem_kerIdeal_iff_inr A M (r i - r j)).mp hker
        rw [this]
        congr 1
      refine mem_idealToSub_sup hi hj ?_
      have hsub : (snd (r i) - snd (r i₀)) - (snd (r j) - snd (r i₀))
          = snd (r i) - snd (r j) := by abel
      rw [hsub, ← hinr]
      exact hd
    obtain ⟨y, hy⟩ := hM S (fun i => snd (r i.val) - snd (r i₀))
      (fun i => idealToSub (J i.val)) hpairS
    refine ⟨r i₀ + inr y, fun i => ?_⟩
    by_cases hi : J i ≤ kerIdeal A M
    · have hker : r i₀ - r i ∈ kerIdeal A M := le_trans (sup_le hi₀' hi) le_rfl (hpair i₀ i)
      have hinr : (r i₀ - r i : TrivSqZeroExt A M) = inr (snd (r i₀) - snd (r i)) := by
        have := (mem_kerIdeal_iff_inr A M (r i₀ - r i)).mp hker
        rw [this]
        congr 1
      have hxi : (r i₀ + inr y) - r i = inr (y - (snd (r i) - snd (r i₀))) := by
        have h1 : (r i₀ + inr y) - r i = (r i₀ - r i) + inr y := by abel
        rw [h1, hinr, ← inr_add]
        congr 1
        abel
      rw [hxi]
      exact hy ⟨i, hi⟩
    · have hki : kerIdeal A M ≤ J i := kerIdeal_le_of_not_le hdiv hi
      have h1 : (inr y : TrivSqZeroExt A M) ∈ J i :=
        hki (mem_kerIdeal_iff_fst.mpr (by simp))
      have h2 : r i₀ - r i ∈ J i := by
        have := hpair i₀ i
        rwa [sup_eq_right.mpr (le_trans hi₀' hki)] at this
      have hxi : (r i₀ + inr y) - r i = (r i₀ - r i) + inr y := by abel
      rw [hxi]
      exact Ideal.add_mem _ h2 h1

/-- **`A ⋉ M` is a maximal valuation ring.** -/
theorem isMaximalValuationRing_trivSqZeroExt
    (hdiv : ∀ a : A, a ≠ 0 → ∀ y : M, ∃ w, a • w = y)
    (hcmp : ∀ x y : M, (∃ n : A, n • x = y) ∨ (∃ n : A, n • y = x))
    (hA : Torch.IsMaximalValuationRing A)
    (hM : Torch.IsModuleMaximalCongruence A M) :
    Torch.IsMaximalValuationRing (TrivSqZeroExt A M) :=
  ⟨isUniserial hdiv hcmp hA.1, isMaximalCongruence_trivSqZeroExt hdiv hcmp hA hM⟩

end TorchExt

end DartLean
