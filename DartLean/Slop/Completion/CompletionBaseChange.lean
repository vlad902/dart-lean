module

public import DartLean.Slop.Completion.CompletionQuotient
public import Mathlib.RingTheory.AdicCompletion.Completeness

@[expose] public section

universe u

namespace DartLean

open Ideal

/-!
# Comparing two adic completions along a ring map

This module builds the tool behind Stacks' step 2 in the proof of
[07PV](https://stacks.math.columbia.edu/tag/07PV) — the reduction of a local G-ring `A` to its
completion `A^∧`.  It is entirely general:

* `IsQuotientIso f I` says that `f : R →+* S` induces an isomorphism `R ⧸ I ≃ S ⧸ I S`;
* `IsQuotientIso.mono` — the key elementary step: if `f` induces `R ⧸ I ≃ S ⧸ IS` and
  `I ≤ Q`, then it also induces `R ⧸ Q ≃ S ⧸ QS`.  (So a "completion-like" map, which is an
  isomorphism modulo every power of one ideal `I`, is automatically an isomorphism modulo every
  ideal containing a power of `I`.)
* `adicCompletionEquivOfLevelwise` — levelwise bijectivity gives an isomorphism of adic
  completions.
-/

/-- `f : R →+* S` induces an isomorphism `R ⧸ I ≃ S ⧸ I S`. -/
structure IsQuotientIso {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (I : Ideal R) : Prop where
  surjective : Function.Surjective ((Ideal.Quotient.mk (I.map f)).comp f)
  ker_eq : RingHom.ker ((Ideal.Quotient.mk (I.map f)).comp f) = I

namespace IsQuotientIso

variable {R S : Type u} [CommRing R] [CommRing S] {f : R →+* S} {I : Ideal R}

theorem mem_ker_iff (h : IsQuotientIso f I) {x : R} : f x ∈ I.map f ↔ x ∈ I := by
  have := h.ker_eq
  constructor
  · intro hx
    rw [← this]
    exact Ideal.Quotient.eq_zero_iff_mem.2 hx
  · intro hx
    exact Ideal.mem_map_of_mem f hx

/-- **The key elementary step.**  If `f` induces `R ⧸ I ≃ S ⧸ IS` and `I ≤ Q`, then `f` induces
`R ⧸ Q ≃ S ⧸ QS`. -/
theorem mono (h : IsQuotientIso f I) {Q : Ideal R} (hIQ : I ≤ Q) : IsQuotientIso f Q := by
  have hmaple : I.map f ≤ Q.map f := Ideal.map_mono hIQ
  set g : R →+* S ⧸ I.map f := (Ideal.Quotient.mk (I.map f)).comp f with hg
  have hgsurj : Function.Surjective g := h.surjective
  refine ⟨?_, ?_⟩
  · -- surjectivity: factor through `S ⧸ I S`
    intro y
    obtain ⟨y', rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨x, hx⟩ := hgsurj (Ideal.Quotient.mk (I.map f) y')
    refine ⟨x, ?_⟩
    have : f x - y' ∈ I.map f := by
      have := Ideal.Quotient.eq.1 hx
      simpa using this
    exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).2 (hmaple this)
  · ext x
    simp only [RingHom.mem_ker, RingHom.coe_comp, Function.comp_apply,
      Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · intro hx
      have hgx : g x ∈ (Q.map f).map (Ideal.Quotient.mk (I.map f)) := by
        exact Ideal.mem_map_of_mem _ hx
      have hmapg : (Q.map f).map (Ideal.Quotient.mk (I.map f)) = Q.map g := by
        rw [Ideal.map_map]
      rw [hmapg] at hgx
      have : x ∈ (Q.map g).comap g := hgx
      rw [Ideal.comap_map_of_surjective g hgsurj Q] at this
      have hker : Ideal.comap g ⊥ = I := h.ker_eq
      rw [hker, sup_eq_left.2 hIQ] at this
      exact this
    · intro hx
      exact Ideal.mem_map_of_mem f hx

end IsQuotientIso

/-! ## Levelwise bijectivity gives an isomorphism of completions -/

section Levelwise

variable {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) {I : Ideal R} {J : Ideal S}

/-- If a ring map induces a bijection `R ⧸ Iⁿ → S ⧸ Jⁿ` for every `n`, the induced map on adic
completions is bijective. -/
theorem adicCompletionMap_bijective (h : I.map f ≤ J)
    (hlev : ∀ n, Function.Bijective (AdicCompletionMap.level f h n)) :
    Function.Bijective (AdicCompletionMap.ringHom f h) := by
  constructor
  · intro x y hxy
    refine AdicCompletion.ext fun n ↦ (hlev n).1 ?_
    have := congrArg (fun z : AdicCompletion J S ↦ z.val n) hxy
    simpa using this
  · intro y
    choose g hg using fun n ↦ (hlev n).2 (y.val n)
    refine ⟨⟨fun n ↦ g n, ?_⟩, ?_⟩
    · intro m n hmn
      refine (hlev m).1 ?_
      rw [← AdicCompletionMap.transitionMap_level f h hmn, hg n, hg m, y.property hmn]
    · exact AdicCompletion.ext fun n ↦ hg n

/-- The isomorphism of adic completions induced by a levelwise isomorphism. -/
noncomputable def adicCompletionEquivOfLevelwise (h : I.map f ≤ J)
    (hlev : ∀ n, Function.Bijective (AdicCompletionMap.level f h n)) :
    AdicCompletion I R ≃+* AdicCompletion J S :=
  RingEquiv.ofBijective (AdicCompletionMap.ringHom f h) (adicCompletionMap_bijective f h hlev)

@[simp]
theorem adicCompletionEquivOfLevelwise_of (h : I.map f ≤ J)
    (hlev : ∀ n, Function.Bijective (AdicCompletionMap.level f h n)) (a : R) :
    adicCompletionEquivOfLevelwise f h hlev (AdicCompletion.of I R a) =
      AdicCompletion.of J S (f a) :=
  AdicCompletionMap.ringHom_of f h a

end Levelwise

/-! ## Levelwise bijectivity from a subtraction/kernel description -/

section LevelCriterion

variable {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) {I : Ideal R} {J : Ideal S}

theorem bijective_level (h : I.map f ≤ J) (n : ℕ)
    (hsurj : ∀ y : S, ∃ x : R, f x - y ∈ J ^ n)
    (hker : ∀ x : R, f x ∈ J ^ n → x ∈ I ^ n) :
    Function.Bijective (AdicCompletionMap.level f h n) := by
  have hI : (I ^ n • (⊤ : Ideal R)) = I ^ n := pow_smul_top_eq_pow I n
  have hJ : (J ^ n • (⊤ : Ideal S)) = J ^ n := pow_smul_top_eq_pow J n
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [AdicCompletionMap.level_mk, Ideal.Quotient.eq_zero_iff_mem, hJ] at hx
    refine Ideal.Quotient.eq_zero_iff_mem.2 ?_
    change a ∈ I ^ n • (⊤ : Ideal R)
    rw [hI]
    exact hker a hx
  · intro y
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨a, ha⟩ := hsurj b
    exact ⟨Ideal.Quotient.mk _ a, by
      rw [AdicCompletionMap.level_mk, Ideal.Quotient.mk_eq_mk_iff_sub_mem, hJ]
      exact ha⟩

end LevelCriterion

/-! ## Transferring `IsQuotientIso` to localizations -/

section LocalizationTransfer

variable {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) (Q : Ideal R) [Q.IsPrime]
  [(Q.map f).IsPrime]

/-- Given `IsQuotientIso f Q`, elements outside `Q` map outside `Q·S`. -/
theorem primeCompl_le_comap_primeCompl (h : IsQuotientIso f Q) :
    Q.primeCompl ≤ Submonoid.comap f (Q.map f).primeCompl :=
  fun _ hr hc => hr (h.mem_ker_iff.1 hc)

variable (D D' : Type u) [CommRing D] [CommRing D'] [Algebra R D] [Algebra S D']
  [IsLocalization Q.primeCompl D] [IsLocalization (Q.map f).primeCompl D']

/-- The map induced by `f` on the localizations at `Q` and at `Q·S`. -/
noncomputable def locMap (h : IsQuotientIso f Q) : D →+* D' :=
  IsLocalization.map D' f (primeCompl_le_comap_primeCompl f Q h)

variable {f Q D D'}

theorem locMap_mk' (h : IsQuotientIso f Q) (r : R) (u : Q.primeCompl) :
    locMap f Q D D' h (IsLocalization.mk' D r u) =
      IsLocalization.mk' D' (f r)
        (⟨f u, primeCompl_le_comap_primeCompl f Q h u.property⟩ : (Q.map f).primeCompl) :=
  IsLocalization.map_mk' _ _ _

/-- Surjectivity half of the localized `IsQuotientIso`. -/
theorem locMap_surjective_mod (h1 : IsQuotientIso f Q) {n : ℕ} (hn1 : 1 ≤ n)
    (hn : IsQuotientIso f (Q ^ n)) (y : D') :
    ∃ x : D, locMap f Q D D' h1 x - y ∈ ((Q ^ n).map f).map (algebraMap S D') := by
  have hle : (Q ^ n).map f ≤ Q.map f :=
    Ideal.map_mono (by simpa using Ideal.pow_le_self (by omega))
  obtain ⟨⟨s, t⟩, rfl⟩ := IsLocalization.mk'_surjective (S := D') (Q.map f).primeCompl y
  obtain ⟨r, hr⟩ := hn.surjective (Ideal.Quotient.mk ((Q ^ n).map f) s)
  obtain ⟨u, hu⟩ := hn.surjective (Ideal.Quotient.mk ((Q ^ n).map f) t)
  rw [RingHom.coe_comp, Function.comp_apply, Ideal.Quotient.mk_eq_mk_iff_sub_mem] at hr hu
  -- `u ∉ Q`
  have huQ : u ∈ Q.primeCompl := by
    intro hmem
    exact t.property (by
      have h1' : f u ∈ Q.map f := Ideal.mem_map_of_mem f hmem
      have := Ideal.sub_mem (Q.map f) h1' (hle hu)
      simpa using this)
  refine ⟨IsLocalization.mk' D r ⟨u, huQ⟩, ?_⟩
  rw [locMap_mk' h1]
  have hnum : f r * (t : S) - (s : S) * f u ∈ (Q ^ n).map f := by
    have : f r * (t : S) - (s : S) * f u = (f r - s) * t - s * (f u - t) := by ring
    rw [this]
    exact Ideal.sub_mem _ (Ideal.mul_mem_right _ _ hr) (Ideal.mul_mem_left _ _ hu)
  rw [← IsLocalization.mk'_sub]
  rw [IsLocalization.mk'_mem_map_algebraMap_iff]
  exact ⟨1, one_mem _, by simpa using hnum⟩

/-- Kernel half of the localized `IsQuotientIso`. -/
theorem locMap_mem_of_mem (h1 : IsQuotientIso f Q) {n : ℕ} (hn1 : 1 ≤ n)
    (hn : IsQuotientIso f (Q ^ n)) (x : D)
    (hx : locMap f Q D D' h1 x ∈ ((Q ^ n).map f).map (algebraMap S D')) :
    x ∈ (Q ^ n).map (algebraMap R D) := by
  have hle : (Q ^ n).map f ≤ Q.map f :=
    Ideal.map_mono (by simpa using Ideal.pow_le_self (by omega))
  obtain ⟨⟨r, u⟩, rfl⟩ := IsLocalization.mk'_surjective (S := D) Q.primeCompl x
  change IsLocalization.mk' D r u ∈ (Q ^ n).map (algebraMap R D)
  rw [locMap_mk' h1, IsLocalization.mk'_mem_map_algebraMap_iff] at hx
  obtain ⟨t, ht, htr⟩ := hx
  obtain ⟨w, hw⟩ := hn.surjective (Ideal.Quotient.mk ((Q ^ n).map f) t)
  rw [RingHom.coe_comp, Function.comp_apply, Ideal.Quotient.mk_eq_mk_iff_sub_mem] at hw
  have hwQ : w ∈ Q.primeCompl := by
    intro hmem
    exact ht (by
      have h1' : f w ∈ Q.map f := Ideal.mem_map_of_mem f hmem
      have := Ideal.sub_mem (Q.map f) h1' (hle hw)
      simpa using this)
  have hwr : w * r ∈ Q ^ n := by
    refine hn.mem_ker_iff.1 ?_
    have : f (w * r) = (f w - t) * f r + t * f r := by push_cast [map_mul]; ring
    rw [this]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hw) htr
  have : IsLocalization.mk' D r u = IsLocalization.mk' D (r * w) (u * ⟨w, hwQ⟩) :=
    (IsLocalization.mk'_cancel r u ⟨w, hwQ⟩).symm
  rw [this, IsLocalization.mk'_mem_map_algebraMap_iff]
  exact ⟨1, one_mem _, by simpa [mul_comm] using hwr⟩

end LocalizationTransfer

/-! ## The two concrete inputs: adic completion, and polynomial rings -/

section AdicBase

open AdicCompletion

variable {A : Type u} [CommRing A] [IsNoetherianRing A] (I : Ideal A)

/-- **`A → A^∧` is an isomorphism modulo every power of `I`.** -/
theorem isQuotientIso_adicCompletion (n : ℕ) :
    IsQuotientIso (algebraMap A (AdicCompletion I A)) (I ^ n) := by
  have hfg : I.FG := IsNoetherian.noetherian I
  have hker : ∀ x : AdicCompletion I A,
      x ∈ (I ^ n).map (algebraMap A (AdicCompletion I A)) ↔ eval I A n x = 0 := by
    intro x
    rw [← Submodule.restrictScalars_mem A, ← Ideal.smul_top_eq_map,
      AdicCompletion.pow_smul_top_eq_ker_eval hfg]
    rfl
  have hof : ∀ a : A, algebraMap A (AdicCompletion I A) a = AdicCompletion.of I A a := fun a ↦ rfl
  refine ⟨?_, ?_⟩
  · intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (eval I A n x)
    refine ⟨a, ?_⟩
    rw [RingHom.coe_comp, Function.comp_apply, Ideal.Quotient.mk_eq_mk_iff_sub_mem, hker]
    rw [map_sub, hof, AdicCompletion.eval_of, ← ha]
    simp
  · ext a
    rw [RingHom.mem_ker, RingHom.coe_comp, Function.comp_apply,
      Ideal.Quotient.eq_zero_iff_mem, hker, hof, AdicCompletion.eval_of]
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    rw [show (I ^ n • (⊤ : Submodule A A)) = (I ^ n : Ideal A) from pow_smul_top_eq_pow I n]

end AdicBase

section PolynomialLift

open Polynomial

variable {A B : Type u} [CommRing A] [CommRing B] {g : A →+* B} {I : Ideal A}

theorem map_C_map_mapRingHom :
    (I.map (C : A →+* A[X])).map (Polynomial.mapRingHom g) =
      (I.map g).map (C : B →+* B[X]) := by
  rw [Ideal.map_map, Ideal.map_map]
  congr 1
  ext a
  simp

/-- **The polynomial ring inherits `IsQuotientIso`.** -/
theorem IsQuotientIso.polynomial (h : IsQuotientIso g I) :
    IsQuotientIso (Polynomial.mapRingHom g) (I.map (C : A →+* A[X])) := by
  set J : Ideal B := I.map g with hJ
  have hmap := map_C_map_mapRingHom (g := g) (I := I)
  have hcoeff : ∀ q : B[X], q ∈ (I.map (C : A →+* A[X])).map (Polynomial.mapRingHom g) ↔
      ∀ i, q.coeff i ∈ J := by
    intro q; rw [hmap]; exact Ideal.mem_map_C_iff
  refine ⟨?_, ?_⟩
  · intro y
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hsurj : Function.Surjective
        (Polynomial.map ((Ideal.Quotient.mk J).comp g) : A[X] → (B ⧸ J)[X]) :=
      Polynomial.map_surjective _ h.surjective
    obtain ⟨p, hp⟩ := hsurj (q.map (Ideal.Quotient.mk J))
    refine ⟨p, ?_⟩
    rw [RingHom.coe_comp, Function.comp_apply, Ideal.Quotient.mk_eq_mk_iff_sub_mem, hcoeff]
    intro i
    have h1 := congrArg (fun r : (B ⧸ J)[X] ↦ r.coeff i) hp
    simp only [Polynomial.coeff_map, RingHom.coe_comp, Function.comp_apply] at h1
    simp only [Polynomial.coe_mapRingHom, Polynomial.coeff_sub, Polynomial.coeff_map]
    exact Ideal.Quotient.eq.1 h1
  · ext p
    rw [RingHom.mem_ker, RingHom.coe_comp, Function.comp_apply, Ideal.Quotient.eq_zero_iff_mem,
      hcoeff, Ideal.mem_map_C_iff]
    constructor
    · intro hp i
      have := hp i
      simp only [Polynomial.coe_mapRingHom, Polynomial.coeff_map] at this
      exact h.mem_ker_iff.1 this
    · intro hp i
      simp only [Polynomial.coe_mapRingHom, Polynomial.coeff_map]
      exact Ideal.mem_map_of_mem g (hp i)

end PolynomialLift

/-! ## Primality transfers along an `IsQuotientIso` -/

section Prime

variable {R S : Type u} [CommRing R] [CommRing S] {f : R →+* S} {Q : Ideal R}

/-- If `f` induces `R ⧸ Q ≃ S ⧸ QS` and `Q` is prime, so is `Q S`. -/
theorem IsQuotientIso.isPrime_map (h : IsQuotientIso f Q) (hQ : Q.IsPrime) :
    (Q.map f).IsPrime := by
  have hd : IsDomain (R ⧸ Q) := Ideal.Quotient.isDomain_iff_prime Q |>.2 hQ
  have e : (S ⧸ Q.map f) ≃+* (R ⧸ Q) :=
    (RingHom.quotientKerEquivOfSurjective (f := (Ideal.Quotient.mk (Q.map f)).comp f)
      h.surjective).symm.trans (Ideal.quotEquivOfEq h.ker_eq)
  have : IsDomain (S ⧸ Q.map f) := e.toMulEquiv.isDomain (R ⧸ Q)
  exact (Ideal.Quotient.isDomain_iff_prime (Q.map f)).1 this

end Prime

/-! ## The completion comparison, packaged -/

section LocCompletion

variable {R S : Type u} [CommRing R] [CommRing S] {f : R →+* S} {Q : Ideal R} [Q.IsPrime]
  [(Q.map f).IsPrime]
variable {D D' : Type u} [CommRing D] [CommRing D'] [Algebra R D] [Algebra S D']
  [IsLocalization Q.primeCompl D] [IsLocalization (Q.map f).primeCompl D']

theorem map_locMap (h1 : IsQuotientIso f Q) :
    (Q.map (algebraMap R D)).map (locMap f Q D D' h1) = (Q.map f).map (algebraMap S D') := by
  rw [Ideal.map_map, show (locMap f Q D D' h1).comp (algebraMap R D) =
      (algebraMap S D').comp f from IsLocalization.map_comp _, ← Ideal.map_map]

theorem bijective_level_locMap (h1 : IsQuotientIso f Q) (hn : ∀ n, IsQuotientIso f (Q ^ n))
    (n : ℕ) :
    Function.Bijective (AdicCompletionMap.level (locMap f Q D D' h1)
      (le_of_eq (map_locMap (D := D) (D' := D') h1)) n) := by
  set 𝔪 : Ideal D := Q.map (algebraMap R D) with h𝔪
  set 𝔪' : Ideal D' := (Q.map f).map (algebraMap S D') with h𝔪'
  have hpow : 𝔪 ^ n = (Q ^ n).map (algebraMap R D) := by rw [h𝔪, Ideal.map_pow]
  have hpow' : 𝔪' ^ n = ((Q ^ n).map f).map (algebraMap S D') := by
    rw [h𝔪', ← Ideal.map_pow, ← Ideal.map_pow]
  rcases Nat.eq_zero_or_pos n with rfl | hn1
  · refine bijective_level _ _ 0 (fun y ↦ ⟨0, by simp⟩) (fun x _ ↦ by simp)
  refine bijective_level _ _ n (fun y ↦ ?_) (fun x hx ↦ ?_)
  · obtain ⟨x, hx⟩ := locMap_surjective_mod (D := D) (D' := D') h1 hn1 (hn n) y
    exact ⟨x, by rw [hpow']; exact hx⟩
  · rw [hpow'] at hx
    rw [hpow]
    exact locMap_mem_of_mem (D := D) (D' := D') h1 hn1 (hn n) x hx

/-- **The completion comparison.**  If `f : R →+* S` induces an isomorphism modulo every power of
a prime `Q`, then the localizations at `Q` and at `Q S` have isomorphic completions. -/
noncomputable def locCompletionEquiv (h1 : IsQuotientIso f Q) (hn : ∀ n, IsQuotientIso f (Q ^ n)) :
    AdicCompletion (Q.map (algebraMap R D)) D ≃+*
      AdicCompletion ((Q.map f).map (algebraMap S D')) D' :=
  adicCompletionEquivOfLevelwise _ (le_of_eq (map_locMap (D := D) (D' := D') h1))
    (bijective_level_locMap h1 hn)

theorem locCompletionEquiv_of (h1 : IsQuotientIso f Q) (hn : ∀ n, IsQuotientIso f (Q ^ n))
    (a : D) :
    locCompletionEquiv (D := D) (D' := D') h1 hn (AdicCompletion.of _ D a) =
      AdicCompletion.of _ D' (locMap f Q D D' h1 a) :=
  adicCompletionEquivOfLevelwise_of _ _ _ a

end LocCompletion

end DartLean
