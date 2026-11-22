module

public import DartLean.Slop.Valuation.Torch
public import DartLean.Slop.RingProperties.P_167.Def
public import DartLean.Slop.RingProperties.P_157.Def
public import Mathlib.Algebra.Polynomial.Identities
public import Mathlib.RingTheory.Polynomial.ScaleRoots
public import Mathlib.Tactic.ComputeDegree

/-! # A torch ring is a UGP ring

Main result: `Torch.ugp`, for `IsTorch R` (`P_167`, "torch ring") we get `P_157.left R`
(`P_157`, "UGP ring": `Ra = Rb` implies `a = u * b` for a unit `u`).  It rests on
`Torch.exists_isUnit_sub_mul_eq_zero`: if `(r * s - 1) * b = 0` with `b ≠ 0`, there is a unit `u`
with `(u - r) * b = 0`, i.e. units of `R ⧸ ann(b)` lift to units of `R`.

Proof route: for `b ∉ P` (`P` the minimal prime in the torch structure) the claim is immediate
since `ann(b) ⊆ P` is nil.  For `b ∈ P`, localize at a maximal ideal containing `ann(b)` and
pass to `V = R_{M₀} ⧸ P R_{M₀}`, a maximal valuation ring.  A Hensel root of a monic cubic in
`V` is pulled back to the Bézout domain `R ⧸ P` by the rational root theorem.

Supporting results, all in namespace `DartLean.Torch`:
* `isUnit_add_of_mem_maximalIdeal` and `exists_isUnit_eval_sub`: unit/derivative bookkeeping in
  a local ring.
* `exists_root_of_isMaximalCongruence`: Hensel's lemma in a local ring with the
  `IsMaximalCongruence` property (`PROP_000164` without uniseriality).
* `exists_eq_of_monic_root`: a monic root of a "fraction" lies in the image of a Bézout domain `D`,
  as Bézout domains are integrally closed.

Used by `DartLean.Slop.RingTheorems.T_100531` (FGC rings are UGP, via `Torch.ugp`),
`DartLean.Slop.RingTheorems.T_100533.HLocalStableRange` and
`DartLean.Slop.CommutativeAlgebra.TorchRegularPoints`.
-/

@[expose] public section

universe u

namespace DartLean

namespace Torch

open Polynomial IsLocalRing

section Hensel

variable {V : Type u} [CommRing V] [IsLocalRing V]

theorem isUnit_add_of_mem_maximalIdeal {x m : V} (hx : IsUnit x) (hm : m ∈ maximalIdeal V) :
    IsUnit (x + m) := by
  by_contra h
  have h1 : x + m ∈ maximalIdeal V := (mem_maximalIdeal _).2 h
  have : x ∈ maximalIdeal V := by simpa using sub_mem h1 hm
  exact (mem_maximalIdeal _).1 this hx

/-- Near a point with unit derivative, differences of values are unit multiples of differences
of arguments. -/
theorem exists_isUnit_eval_sub (f : V[X]) {x y : V} (hy : IsUnit (f.derivative.eval y))
    (hxy : x - y ∈ maximalIdeal V) :
    ∃ c : V, IsUnit c ∧ f.eval x - f.eval y = (x - y) * c := by
  obtain ⟨k, hk⟩ := f.binomExpansion y (x - y)
  refine ⟨f.derivative.eval y + k * (x - y), isUnit_add_of_mem_maximalIdeal hy
    (Ideal.mul_mem_left _ _ hxy), ?_⟩
  rw [show y + (x - y) = x by ring] at hk
  rw [hk]
  ring

/-- **Hensel's lemma in a local ring with the maximal-congruence property** (a maximal
valuation ring in the sense of `PROP_000164`, without using its uniseriality).  If `f(a₀) ∈ 𝔪`
and `f'(a₀)` is a unit, then `f` has a root `z` with `z - a₀ ∈ f(a₀)V`.

Proof: the congruences `z ≡ x mod f(x)` for `x ≡ a₀ mod 𝔪` are pairwise soluble, since
`x - y` is a unit multiple of `f(x) - f(y)`; a simultaneous solution `z` has `f(z) ∈ f(x)V` for
all such `x`, and one Newton step `x = z - f(z)/f'(z)` has `f(x) ∈ f(z)²V`, forcing `f(z) = 0`. -/
theorem exists_root_of_isMaximalCongruence (hV : IsMaximalCongruence V) (f : V[X]) (a₀ : V)
    (hf : f.eval a₀ ∈ maximalIdeal V) (hf' : IsUnit (f.derivative.eval a₀)) :
    ∃ z : V, f.eval z = 0 ∧ z - a₀ ∈ Ideal.span {f.eval a₀} := by
  have hder : ∀ x, x - a₀ ∈ maximalIdeal V → IsUnit (f.derivative.eval x) := by
    intro x hx
    obtain ⟨d, hd⟩ := sub_dvd_eval_sub x a₀ f.derivative
    have : f.derivative.eval x = f.derivative.eval a₀ + (x - a₀) * d := by
      rw [← hd]; ring
    rw [this]
    exact isUnit_add_of_mem_maximalIdeal hf' (Ideal.mul_mem_right _ _ hx)
  have key : ∀ x y, x - a₀ ∈ maximalIdeal V → y - a₀ ∈ maximalIdeal V →
      ∃ c : V, IsUnit c ∧ f.eval x - f.eval y = (x - y) * c := fun x y hx hy =>
    exists_isUnit_eval_sub f (hder y hy) (by
      rw [show x - y = (x - a₀) - (y - a₀) by ring]; exact sub_mem hx hy)
  let S := {x : V // x - a₀ ∈ maximalIdeal V}
  obtain ⟨z, hz⟩ := hV S (fun i => i.val) (fun i => Ideal.span {f.eval i.val}) (by
    intro i j
    obtain ⟨c, hc, he⟩ := key i.val j.val i.property j.property
    obtain ⟨c', hc'⟩ := hc.exists_left_inv
    have : i.val - j.val = c' * f.eval i.val - c' * f.eval j.val := by
      calc i.val - j.val = c' * ((i.val - j.val) * c) := by linear_combination (i.val - j.val) * hc'.symm
      _ = _ := by rw [← he]; ring
    rw [this]
    exact sub_mem (Ideal.mem_sup_left (Ideal.mem_span_singleton'.2 ⟨c', rfl⟩))
      (Ideal.mem_sup_right (Ideal.mem_span_singleton'.2 ⟨c', rfl⟩)))
  have hspan : Ideal.span {f.eval a₀} ≤ maximalIdeal V :=
    (Ideal.span_singleton_le_iff_mem _).2 hf
  have hz0 : z - a₀ ∈ Ideal.span {f.eval a₀} := hz ⟨a₀, by simp⟩
  have hzS : z - a₀ ∈ maximalIdeal V := hspan hz0
  -- `f z ∈ 𝔪`
  have hfz : f.eval z ∈ maximalIdeal V := by
    obtain ⟨d, hd⟩ := sub_dvd_eval_sub z a₀ f
    rw [show f.eval z = f.eval a₀ + (z - a₀) * d by rw [← hd]; ring]
    exact add_mem hf (Ideal.mul_mem_right _ _ hzS)
  -- `f z ∈ f(x) V` for every `x ∈ S`
  have hdiv : ∀ x : S, f.eval z ∈ Ideal.span {f.eval x.val} := by
    intro x
    obtain ⟨c, _, hc⟩ := key z x.val hzS x.property
    rw [show f.eval z = f.eval x.val + (z - x.val) * c by rw [← hc]; ring]
    exact add_mem (Ideal.mem_span_singleton_self _) (Ideal.mul_mem_right _ _ (hz x))
  -- Newton step
  obtain ⟨w, hw⟩ := (hder z hzS).exists_left_inv
  obtain ⟨k, hk⟩ := f.binomExpansion z (-(f.eval z * w))
  have hx : z + -(f.eval z * w) - a₀ ∈ maximalIdeal V := by
    rw [show z + -(f.eval z * w) - a₀ = (z - a₀) - f.eval z * w by ring]
    exact sub_mem hzS (Ideal.mul_mem_right _ _ hfz)
  have hfx : f.eval (z + -(f.eval z * w)) = k * w ^ 2 * f.eval z ^ 2 := by
    rw [hk]
    linear_combination (-(f.eval z)) * hw
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 (hdiv ⟨_, hx⟩)
  simp only [hfx] at ht
  have hu : IsUnit (1 - t * k * w ^ 2 * f.eval z) := by
    rw [sub_eq_add_neg]
    exact isUnit_add_of_mem_maximalIdeal isUnit_one
      ((Ideal.neg_mem_iff _).2 (Ideal.mul_mem_left _ _ hfz))
  refine ⟨z, ?_, hz0⟩
  have : f.eval z * (1 - t * k * w ^ 2 * f.eval z) = 0 := by
    linear_combination -ht
  exact (hu.mul_left_eq_zero).1 this

end Hensel

section Pullback

variable {D V : Type u} [CommRing D] [IsDomain D] [IsBezout D] [CommRing V]

/-- **Rational root theorem over a Bézout domain.**  Let `φ : D → V` be injective and `z ∈ V` a
"fraction" `y / t` (`φ t` a unit, `φ t · z = φ y`).  If `z` is a root of a monic polynomial over
`D`, then `z` lies in the image of `D` (Bézout domains are integrally closed). -/
theorem exists_eq_of_monic_root (φ : D →+* V) (hφ : Function.Injective φ) {z : V} {y t : D}
    (ht : IsUnit (φ t)) (hz : φ t * z = φ y) {g : D[X]} (hg : g.Monic)
    (hroot : (g.map φ).eval z = 0) : ∃ d : D, φ d = z := by
  classical
  have : Nontrivial V := hφ.nontrivial
  have ht0 : t ≠ 0 := by rintro rfl; simp at ht
  obtain ⟨e, he⟩ := (IsBezout.span_pair_isPrincipal y t).principal
  have hy : y ∈ Ideal.span {e} := by
    change y ∈ Submodule.span D {e}; rw [← he]; exact Ideal.subset_span (by simp)
  have ht' : t ∈ Ideal.span {e} := by
    change t ∈ Submodule.span D {e}; rw [← he]; exact Ideal.subset_span (by simp)
  have heyt : e ∈ Ideal.span {y, t} := he.symm ▸ Ideal.mem_span_singleton_self e
  obtain ⟨y', rfl⟩ := Ideal.mem_span_singleton'.1 hy
  obtain ⟨t', rfl⟩ := Ideal.mem_span_singleton'.1 ht'
  obtain ⟨α, β, hαβ⟩ := Ideal.mem_span_pair.1 heyt
  have he0 : e ≠ 0 := by rintro rfl; simp at ht0
  have hcop : IsCoprime y' t' := by
    refine ⟨α, β, ?_⟩
    have : e * (α * y' + β * t' - 1) = 0 := by linear_combination hαβ
    simpa [he0, sub_eq_zero] using this
  rw [map_mul] at ht hz
  have hte : IsUnit (φ e) := isUnit_of_mul_isUnit_right ht
  have htt : IsUnit (φ t') := isUnit_of_mul_isUnit_left ht
  have hz' : φ t' * z = φ y' := by
    have : φ e * (φ t' * z - φ y') = 0 := by rw [map_mul] at hz; linear_combination hz
    simpa [hte.mul_right_eq_zero, sub_eq_zero] using this
  -- homogenize
  have hq : (g.scaleRoots t').eval y' = 0 := by
    apply hφ
    rw [map_zero, ← Polynomial.eval₂_at_apply, ← hz', Polynomial.scaleRoots_eval₂_mul,
      ← Polynomial.eval_map, hroot, mul_zero]
  have hdvd : t' ∣ (g.scaleRoots t').coeff g.natDegree * y' ^ g.natDegree := by
    refine Polynomial.dvd_term_of_isRoot_of_dvd_terms _ hq fun j hj => ?_
    rw [Polynomial.coeff_scaleRoots]
    rcases lt_or_gt_of_ne hj with hlt | hgt
    · exact Dvd.dvd.mul_right (Dvd.dvd.mul_left
        (dvd_pow_self t' (Nat.sub_ne_zero_of_lt hlt)) _) _
    · simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
  rw [Polynomial.coeff_scaleRoots_natDegree, hg.leadingCoeff, one_mul] at hdvd
  have htu : IsUnit t' := (hcop.pow_left (m := g.natDegree)).isUnit_of_dvd' hdvd dvd_rfl
  refine ⟨y' * ↑htu.unit⁻¹, ?_⟩
  rw [map_mul, ← hz', mul_comm (φ t'), mul_assoc, ← map_mul, IsUnit.mul_val_inv, map_one,
    mul_one]

end Pullback

section UnitLift

variable {R : Type u} [CommRing R]

/-- **Units lift modulo annihilators in a torch ring.**  If `(r s - 1) b = 0` with `b ≠ 0`, there
is a unit `u` with `(u - r) b = 0`, i.e. units of `R ⧸ ann(b)` lift to units of `R`.

For `b ∉ P` this is because `ann(b) ⊆ P` is nil.  For `b ∈ P`, `I = ann(b)` lies in a unique
maximal ideal `M₀` (`R ⧸ I ≅ Rb ⊆ P` is uniserial), `V = R_{M₀} ⧸ P R_{M₀}` is a maximal
valuation ring, and Hensel's lemma (`exists_root_of_isMaximalCongruence`) applied to
`g = X³ + (β - r)X² - (s + rβ)X + 1` at `r` gives a root in `V`, which lies in `R ⧸ P` by the
rational root theorem (`exists_eq_of_monic_root`) and is a unit there since `g(0) = 1`. -/
theorem exists_isUnit_sub_mul_eq_zero (h : IsTorch R) {b r s : R} (hb : b ≠ 0)
    (hrs : (r * s - 1) * b = 0) : ∃ u : R, IsUnit u ∧ (u - r) * b = 0 := by
  classical
  obtain ⟨-, ⟨P, hPp, hPmin, -, hPuni, -⟩, hbez, hloc⟩ := h
  have : Nontrivial R := ⟨⟨b, 0, hb⟩⟩
  by_cases hbP : b ∉ P
  · have h1 : r * s - 1 ∈ P := (hPp.mem_or_mem (hrs ▸ P.zero_mem)).resolve_right hbP
    have h2 : IsUnit (1 - (1 - r * s)) := isUnit_one_sub hPmin (by
      rw [show 1 - r * s = -(r * s - 1) by ring]; exact P.neg_mem h1)
    rw [sub_sub_cancel] at h2
    exact ⟨r, isUnit_of_mul_isUnit_left h2, by simp⟩
  push Not at hbP
  -- `I = ann(b)`
  let I : Ideal R := LinearMap.ker (LinearMap.mulRight R b)
  have hmemI : ∀ x, x ∈ I ↔ x * b = 0 := fun x => by simp [I]
  have hchain : ∀ J₁ J₂ : Ideal R, I ≤ J₁ → I ≤ J₂ → J₁ ≤ J₂ ∨ J₂ ≤ J₁ := by
    have aux : ∀ J₁ J₂ : Ideal R, I ≤ J₂ → J₁ * Ideal.span {b} ≤ J₂ * Ideal.span {b} →
        J₁ ≤ J₂ := by
      intro J₁ J₂ hI hle j hj
      obtain ⟨j', hj', he⟩ := Ideal.mem_mul_span_singleton.1
        (hle (Ideal.mul_mem_mul hj (Ideal.mem_span_singleton_self b)))
      have : j - j' ∈ I := (hmemI _).2 (by rw [sub_mul, he, sub_self])
      simpa using J₂.add_mem (hI this) hj'
    intro J₁ J₂ h₁ h₂
    have hbP' : Ideal.span {b} ≤ P := (Ideal.span_singleton_le_iff_mem _).2 hbP
    rcases hPuni (J₁ * Ideal.span {b}) (J₂ * Ideal.span {b}) (Ideal.mul_le_right.trans hbP')
        (Ideal.mul_le_right.trans hbP') with h | h
    · exact Or.inl (aux _ _ h₂ h)
    · exact Or.inr (aux _ _ h₁ h)
  have hItop : I ≠ ⊤ := fun h => hb (by simpa using (hmemI 1).1 (h ▸ Submodule.mem_top))
  obtain ⟨M₀, hM₀, hIM⟩ := Ideal.exists_le_maximal I hItop
  have hcomax : ∀ t, t ∉ M₀ → ∃ i ∈ I, ∃ k : R, i + k * t = 1 := by
    intro t ht
    have htop : I ⊔ Ideal.span {t} = ⊤ := by
      by_contra hne
      obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
      have htM : t ∈ M := hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self t))
      rcases hchain M M₀ (le_sup_left.trans hle) hIM with h1 | h1
      · exact ht (h1 htM)
      · exact ht ((hM₀.eq_of_le hM.ne_top h1) ▸ htM)
    obtain ⟨i, hi, z, hz, hiz⟩ := Submodule.mem_sup.1 (htop ▸ Submodule.mem_top : (1 : R) ∈ I ⊔ Ideal.span {t})
    obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton'.1 hz
    exact ⟨i, hi, k, hiz⟩
  have : M₀.IsPrime := hM₀.isPrime
  have hPM : P ≤ M₀ := hPmin M₀ hM₀.isPrime
  -- the maximal valuation ring `V = R_{M₀} ⧸ P R_{M₀}`
  let L := Localization.AtPrime M₀
  let J : Ideal L := P.map (algebraMap R L)
  have hbJ : algebraMap R L b ≠ 0 := by
    rw [Ne, IsLocalization.map_eq_zero_iff M₀.primeCompl L]
    rintro ⟨⟨m, hm⟩, hmb⟩
    exact hm (hIM ((hmemI m).2 hmb))
  have hJ0 : J ≠ ⊥ := fun h => hbJ (by
    have := Ideal.mem_map_of_mem (algebraMap R L) hbP
    rw [show P.map (algebraMap R L) = J from rfl, h] at this
    simpa using this)
  have hJle : J ≤ maximalIdeal L := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]; exact Ideal.map_mono hPM
  let V := L ⧸ J
  have : Nontrivial V := Ideal.Quotient.nontrivial_iff.2
    (ne_top_of_le_ne_top (maximalIdeal.isMaximal L).ne_top hJle)
  have : IsLocalRing V := IsLocalRing.of_surjective' (Ideal.Quotient.mk J)
    Ideal.Quotient.mk_surjective
  have hMC : IsMaximalCongruence V := ((hloc M₀ hM₀).2 J hJ0).2
  have : IsLocalHom (Ideal.Quotient.mk J) := isLocalHom_of_le_jacobson (by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal]; exact hJle)
  let ψ : R →+* V := (Ideal.Quotient.mk J).comp (algebraMap R L)
  have hψM : ∀ x ∈ M₀, ψ x ∈ maximalIdeal V := by
    intro x hx
    rw [mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have := (isUnit_map_iff (Ideal.Quotient.mk J) _).1 hu
    exact ((IsLocalization.AtPrime.isUnit_to_map_iff L M₀ x).1 this) hx
  have hψU : ∀ x, x ∉ M₀ → IsUnit (ψ x) := fun x hx =>
    ((IsLocalization.AtPrime.isUnit_to_map_iff L M₀ x).2 hx).map (Ideal.Quotient.mk J)
  have hψker : ∀ x, ψ x = 0 ↔ x ∈ P := by
    intro x
    have hdisj : Disjoint (M₀.primeCompl : Set R) P :=
      Set.disjoint_left.2 fun y hy hyP => hy (hPM hyP)
    have := IsLocalization.under_map_of_isPrime_disjoint M₀.primeCompl L hPp hdisj
    change Ideal.Quotient.mk J (algebraMap R L x) = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem]
    conv_rhs => rw [← this]
    rfl
  have hrep : ∀ v : V, ∃ y t : R, t ∉ M₀ ∧ ψ t * v = ψ y := by
    intro v
    obtain ⟨l, rfl⟩ := Ideal.Quotient.mk_surjective v
    obtain ⟨⟨y, ⟨t, ht⟩⟩, rfl⟩ := IsLocalization.mk'_surjective M₀.primeCompl l
    refine ⟨y, t, ht, ?_⟩
    change Ideal.Quotient.mk J (algebraMap R L t) * _ = Ideal.Quotient.mk J (algebraMap R L y)
    rw [← map_mul, IsLocalization.mk'_spec'_mk]
  -- the polynomial
  have hrsI : r * s - 1 ∈ I := (hmemI _).2 hrs
  have hr : r ∉ M₀ := fun hr => hM₀.ne_top ((Ideal.eq_top_iff_one _).2 (by
    simpa using sub_mem (M₀.mul_mem_right s hr) (hIM hrsI)))
  obtain ⟨β, hβ⟩ : ∃ β : R, r * r + β * r - s ∉ M₀ := by
    by_cases h : r * r - s ∈ M₀
    · refine ⟨1, fun h' => hr ?_⟩
      rw [show r = (r * r + 1 * r - s) - (r * r - s) by ring]
      exact sub_mem h' h
    · exact ⟨0, by simpa using h⟩
  let g : R[X] := X ^ 3 + (C (β - r) * X ^ 2 - C (s + r * β) * X + 1)
  have hgm : g.Monic := by
    exact monic_X_pow_add (by compute_degree!)
  have hg_eval : ∀ x, g.eval x = x ^ 3 + (β - r) * x ^ 2 - (s + r * β) * x + 1 := by
    intro x; simp [g]; ring
  have hg_der : ∀ x, g.derivative.eval x = 3 * x ^ 2 + 2 * (β - r) * x - (s + r * β) := by
    intro x; simp [g]; ring
  have hmapψ : ∀ x, (g.map ψ).eval (ψ x) = ψ (g.eval x) := fun x => by
    rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]
  have hgr : g.eval r ∈ I := by
    rw [hg_eval]
    rw [show r ^ 3 + (β - r) * r ^ 2 - (s + r * β) * r + 1 = -(r * s - 1) by ring]
    exact I.neg_mem hrsI
  obtain ⟨z, hz, hzr⟩ := exists_root_of_isMaximalCongruence hMC (g.map ψ) (ψ r)
    (by rw [hmapψ]; exact hψM _ (hIM hgr))
    (by
      rw [Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval₂_at_apply, hg_der,
        show 3 * r ^ 2 + 2 * (β - r) * r - (s + r * β) = r * r + β * r - s by ring]
      exact hψU _ hβ)
  -- pull the root back to `D = R ⧸ P`
  have : IsBezout R := hbez
  have : IsBezout (R ⧸ P) := isBezout_quotient P
  have : IsDomain (R ⧸ P) := Ideal.Quotient.isDomain P
  let φ : R ⧸ P →+* V := Ideal.Quotient.lift P ψ (fun x hx => (hψker x).2 hx)
  have hφ : ∀ x, φ (Ideal.Quotient.mk P x) = ψ x := fun x => rfl
  have hφinj : Function.Injective φ := by
    refine (injective_iff_map_eq_zero φ).2 fun d hd => ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective d
    exact Ideal.Quotient.eq_zero_iff_mem.2 ((hψker x).1 hd)
  obtain ⟨y, t, ht, hyt⟩ := hrep z
  obtain ⟨d, hd⟩ := exists_eq_of_monic_root φ hφinj (y := Ideal.Quotient.mk P y)
    (t := Ideal.Quotient.mk P t) (by rw [hφ]; exact hψU t ht) (by rw [hφ, hφ]; exact hyt)
    (g := g.map (Ideal.Quotient.mk P)) (hgm.map _) (by
      rw [Polynomial.map_map, Ideal.Quotient.lift_comp_mk]; exact hz)
  obtain ⟨u₀, rfl⟩ := Ideal.Quotient.mk_surjective d
  rw [hφ] at hd
  have hgu : g.eval u₀ ∈ P := (hψker _).1 (by rw [← hmapψ, hd, hz])
  have hu₀ : IsUnit u₀ := by
    have h1 := isUnit_one_sub hPmin hgu
    rw [hg_eval, show 1 - (u₀ ^ 3 + (β - r) * u₀ ^ 2 - (s + r * β) * u₀ + 1) =
      u₀ * (-(u₀ ^ 2 + (β - r) * u₀ - (s + r * β))) by ring] at h1
    exact isUnit_of_mul_isUnit_left h1
  -- `u₀ - r ∈ I ⊔ P`
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton'.1 hzr
  obtain ⟨y₁, t₁, ht₁, hv₁⟩ := hrep v
  have h1 : t₁ * (u₀ - r) - y₁ * g.eval r ∈ P := by
    rw [← hψker, map_sub, map_mul, map_mul, map_sub, hd, ← hmapψ, ← hv₁, ← hv]
    ring
  obtain ⟨i, hi, k, hik⟩ := hcomax t₁ ht₁
  have hmem : u₀ - r ∈ I ⊔ P := by
    rw [show u₀ - r = i * (u₀ - r) + k * (t₁ * (u₀ - r) - y₁ * g.eval r) +
      (k * y₁) * g.eval r by linear_combination (u₀ - r) * hik.symm]
    exact add_mem (add_mem (Ideal.mem_sup_left (I.mul_mem_right _ hi))
      (Ideal.mem_sup_right (P.mul_mem_left _ h1))) (Ideal.mem_sup_left (I.mul_mem_left _ hgr))
  obtain ⟨i', hi', p, hp, hip⟩ := Submodule.mem_sup.1 hmem
  refine ⟨u₀ - p, ?_, ?_⟩
  · obtain ⟨w, hw⟩ := hu₀.exists_left_inv
    have h2 := isUnit_one_sub hPmin (P.mul_mem_left w hp)
    have : u₀ - p = u₀ * (1 - w * p) := by linear_combination p * hw
    rw [this]
    exact hu₀.mul h2
  · rw [show u₀ - p - r = i' by linear_combination hip.symm]
    exact (hmemI i').1 hi'

/-- A torch ring is a UGP ring. -/
theorem ugp (h : IsTorch R) : P_157.left R := by
  intro a b hab
  have ha : a ∈ {x : R | ∃ r : R, x = r * b} := hab ▸ ⟨1, (one_mul a).symm⟩
  have hb : b ∈ {x : R | ∃ r : R, x = r * a} := hab.symm ▸ ⟨1, (one_mul b).symm⟩
  obtain ⟨c, hc⟩ := ha
  obtain ⟨d, hd⟩ := hb
  by_cases hb0 : b = 0
  · exact ⟨1, isUnit_one, by rw [hc, hb0, mul_zero, mul_zero]⟩
  obtain ⟨u, hu, hub⟩ := exists_isUnit_sub_mul_eq_zero h hb0 (r := c) (s := d) (by
    linear_combination (-d) * hc - hd)
  exact ⟨u, hu, by linear_combination hc - hub⟩

end UnitLift

end Torch

end DartLean
