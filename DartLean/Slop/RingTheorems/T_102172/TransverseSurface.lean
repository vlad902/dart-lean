module

public import DartLean.Slop.RingTheorems.T_102172.Certificate
public import DartLean.Slop.Completion.AdicLayers
public import TauCeti.RingTheory.Length
public import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay
public import DartLean.Slop.Excellence.CompleteLocalDomains
public import TauCeti.RingTheory.LocalRing.Module

@[expose] public section

/-! # The complete transverse surface -/

section

/-! ## Complete transverse surfaces

A complete local target of dimension at least two with the prescribed
density and ideal conditions gives a transverse domain by a prime quotient.
-/

namespace DartLean.J2JapaneseSemiNoetherian

open IsLocalRing

/-- A Noetherian ring of dimension at least two has a prime quotient of dimension two. -/
theorem exists_prime_quotient_dim_two (R : Type*) [CommRing R] [FiniteRingKrullDim R]
    (hd : (2 : WithBot ℕ∞) ≤ ringKrullDim R) :
    ∃ p : PrimeSpectrum R, ringKrullDim (R ⧸ p.asIdeal) = 2 := by
  let l := LTSeries.longestOf (PrimeSpectrum R)
  have hl : ringKrullDim R = (l.length : WithBot ℕ∞) :=
    Order.krullDim_eq_length_of_finiteDimensionalOrder
  have hlen : 2 ≤ l.length := by
    rw [hl] at hd
    exact_mod_cast hd
  have hh : (l.length : ℕ∞) = Order.coheight l.head := by
    refine le_antisymm Order.length_le_coheight_head (WithBot.coe_le_coe.mp ?_)
    exact (Order.coheight_le_krullDim l.head).trans_eq hl
  let i : Fin (l.length + 1) := ⟨2, by omega⟩
  refine ⟨l i.rev, ?_⟩
  rw [← PrimeSpectrum.coheight_eq_ringKrullDim_quotient,
    Order.coheight_eq_index_of_length_eq_head_coheight hh, Fin.rev_rev]
  rfl

universe u

variable {A : Type u} [CommRing A]

/-- Passing to a prime quotient of the appropriate dimension preserves the transverse ideal
conditions and adic density. -/
theorem exists_transverseDomain_of_complete_target {q L J : Ideal A} [q.IsPrime]
    (C : Type u) [CommRing C] [IsLocalRing C] [IsNoetherianRing C]
    [IsAdicComplete (maximalIdeal C) C] [Algebra (Localization.AtPrime q) C]
    [IsLocalHom (algebraMap (Localization.AtPrime q) C)]
    (hd : (2 : WithBot ℕ∞) ≤ ringKrullDim C)
    (hcut : L ≤ RingHom.ker ((algebraMap (Localization.AtPrime q) C).comp
      (algebraMap A (Localization.AtPrime q))))
    (hprimary : (J.map ((algebraMap (Localization.AtPrime q) C).comp
      (algebraMap A (Localization.AtPrime q)))).radical = maximalIdeal C)
    (hdense : ∀ a : C, ∀ n : ℕ, ∃ b : Localization.AtPrime q,
      a - algebraMap (Localization.AtPrime q) C b ∈ maximalIdeal C ^ n) :
    Nonempty (TransverseDomain q L J) := by
  let T := Localization.AtPrime q
  let f := (algebraMap T C).comp (algebraMap A T)
  obtain ⟨p, hp⟩ := exists_prime_quotient_dim_two C hd
  let D := C ⧸ p.asIdeal
  let π := Ideal.Quotient.mk p.asIdeal
  let : IsLocalRing D := IsLocalRing.of_surjective' π Ideal.Quotient.mk_surjective
  let : IsAdicComplete (maximalIdeal D) D := IsAdicComplete.of_finite_of_isLocalRing C D
  let : Algebra A D := (π.comp f).toAlgebra
  let : IsScalarTower A T D := IsScalarTower.of_algebraMap_eq' rfl
  let : IsLocalHom π := IsLocalHom.of_surjective π Ideal.Quotient.mk_surjective
  let : IsLocalHom (algebraMap T D) := RingHom.isLocalHom_comp π (algebraMap T C)
  have hm : (maximalIdeal C).map π = maximalIdeal D :=
    IsLocalRing.map_maximalIdeal_of_surjective π Ideal.Quotient.mk_surjective
  refine ⟨{ D := D, dimD := hp, cut_zero := ?_, ideal_primary := ?_, approx := ?_ }⟩
  · intro a ha
    change π (f a) = 0
    rw [show f a = 0 from hcut ha, map_zero]
  · change (J.map (π.comp f)).radical = maximalIdeal D
    rw [← Ideal.map_map]
    apply le_antisymm
    · rw [← (maximalIdeal.isMaximal D).isPrime.radical]
      apply Ideal.radical_mono
      rw [← hm]
      exact Ideal.map_mono ((Ideal.le_radical).trans hprimary.le)
    · rw [← hm, ← hprimary]
      exact Ideal.map_radical_le (f := π) (I := J.map f)
  · intro a n
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, hb⟩ := hdense c n
    refine ⟨b, ?_⟩
    change π c - π (algebraMap T C b) ∈ maximalIdeal D ^ n
    rw [← map_sub, ← hm, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem π hb

/-- The completion of a transverse cut quotient supplies the desired dense complete target
as soon as its dimension bound is known. -/
theorem exists_transverseDomain_of_cut_completion {q L J : Ideal A} [q.IsPrime]
    (W : Ideal (Localization.AtPrime q)) (hW : W ≤ maximalIdeal (Localization.AtPrime q))
    (hfg : (maximalIdeal (Localization.AtPrime q)).FG)
    (hcut : L.map (algebraMap A (Localization.AtPrime q)) ≤ W)
    (hprimary : let T := Localization.AtPrime q
      let S := T ⧸ W
      let : Nontrivial S := Ideal.Quotient.nontrivial_iff.mpr
        (ne_top_of_le_ne_top (maximalIdeal.isMaximal T).ne_top hW)
      let : IsLocalRing S := .of_surjective' (Ideal.Quotient.mk W) Ideal.Quotient.mk_surjective
      (J.map ((Ideal.Quotient.mk W).comp (algebraMap A T))).radical = maximalIdeal S)
    (hd : let T := Localization.AtPrime q
      let S := T ⧸ W
      let : Nontrivial S := Ideal.Quotient.nontrivial_iff.mpr
        (ne_top_of_le_ne_top (maximalIdeal.isMaximal T).ne_top hW)
      let : IsLocalRing S := .of_surjective' (Ideal.Quotient.mk W) Ideal.Quotient.mk_surjective
      (2 : WithBot ℕ∞) ≤ ringKrullDim (AdicCompletion (maximalIdeal S) S)) :
    Nonempty (TransverseDomain q L J) := by
  let T := Localization.AtPrime q
  let S := T ⧸ W
  let π := Ideal.Quotient.mk W
  let : Nontrivial S :=
    Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (maximalIdeal.isMaximal T).ne_top hW)
  let : IsLocalRing S := .of_surjective' π Ideal.Quotient.mk_surjective
  let : IsLocalHom π := .of_surjective π Ideal.Quotient.mk_surjective
  have hmS : (maximalIdeal T).map π = maximalIdeal S :=
    map_maximalIdeal_of_surjective π Ideal.Quotient.mk_surjective
  have hfgS : (maximalIdeal S).FG := hmS ▸ hfg.map π
  let m := maximalIdeal S
  let C := AdicCompletion m S
  let f := algebraMap S C
  let : IsLocalRing C := TauCeti.AdicCompletion.isLocalRing_of_le le_rfl hfgS
  have hmC : m.map f = maximalIdeal C :=
    (TauCeti.AdicCompletion.maximalIdeal_eq_map_of_le le_rfl hfgS).symm
  let : IsAdicComplete (maximalIdeal C) C :=
    hmC ▸ AdicCompletion.isAdicComplete_self m hfgS
  let : IsNoetherianRing C := IsLocalRing.isNoetherianRing_adicCompletion_of_fg hfgS
  let : IsLocalHom f := AdicCompletion.isLocalHom_algebraMap_of_le_jacobson
    (by rw [IsLocalRing.ringJacobson_eq_maximalIdeal])
  let : Algebra T C := (f.comp π).toAlgebra
  let : IsLocalHom (algebraMap T C) := RingHom.isLocalHom_comp f π
  refine exists_transverseDomain_of_complete_target C hd ?_ ?_ ?_
  · intro a ha
    change f (π (algebraMap A T a)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hcut (Ideal.mem_map_of_mem _ ha)), map_zero]
  · change (J.map ((f.comp π).comp (algebraMap A T))).radical = maximalIdeal C
    rw [show (f.comp π).comp (algebraMap A T) = f.comp (π.comp (algebraMap A T)) from rfl,
      ← Ideal.map_map]
    apply le_antisymm
    · rw [← (maximalIdeal.isMaximal C).isPrime.radical, ← hmC]
      exact Ideal.radical_mono (Ideal.map_mono (Ideal.le_radical.trans hprimary.le))
    · calc
        maximalIdeal C = ((J.map (π.comp (algebraMap A T))).radical).map f :=
          hmC.symm.trans (congrArg (Ideal.map f) hprimary.symm)
        _ ≤ _ := Ideal.map_radical_le (f := f) (I := J.map (π.comp (algebraMap A T)))
  · intro a n
    let ψ := AdicCompletion.evalₐ m n
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (ψ a)
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective s
    refine ⟨b, ?_⟩
    change a - f (π b) ∈ maximalIdeal C ^ n
    rw [← hmC, ← Ideal.map_pow, ← AdicCompletion.ker_evalₐ_eq_map_pow hfgS,
      RingHom.mem_ker]
    change ψ (a - f (π b)) = 0
    rw [map_sub, show ψ (f (π b)) = Ideal.Quotient.mk (m ^ n) (π b) from
      AdicCompletion.evalₐ_of m n (π b), hs, sub_self]

open RingTheory.Sequence in
/-- Additional parameters of the regular coefficient ring lift to the ambient local
ring. The extended cut keeps every entry in the maximal ideal and makes the coefficient
ideal primary modulo the cut. -/
theorem exists_transverse_parameter_lifts {T V : Type*} [CommRing T] [CommRing V]
    [IsLocalRing T] [IsLocalRing V] [IsNoetherianRing V]
    (π : T →+* V) (hπ : Function.Surjective π)
    (hcm : Module.IsCohenMacaulay V V) (xs : List T)
    (hxm : ∀ x ∈ xs, x ∈ maximalIdeal T)
    (hxs : IsWeaklyRegular V (xs.map π)) :
    ∃ ys : List T, (∀ x ∈ xs ++ ys, x ∈ maximalIdeal T) ∧
      IsRegular V ((xs ++ ys).map π) ∧
      (RingHom.ker π ⊔ Ideal.ofList (xs ++ ys)).radical = maximalIdeal T := by
  let : IsLocalHom π := .of_surjective π hπ
  have hxV : ∀ x ∈ xs.map π, x ∈ maximalIdeal V := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact (IsLocalRing.map_maximalIdeal_of_surjective π hπ) ▸
      Ideal.mem_map_of_mem π (hxm y hy)
  have hreg := (IsLocalRing.isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal hxV).mpr hxs
  obtain ⟨zs, hz, hzreg⟩ := exists_regular_systemOfParameters_append hcm (xs.map π) hreg hxV
  obtain ⟨ys, hys⟩ := hπ.list_map zs
  have hmap : (xs ++ ys).map π = xs.map π ++ zs := by rw [List.map_append, hys]
  have hmem : ∀ x ∈ xs ++ ys, x ∈ maximalIdeal T := by
    intro x hx
    have hh := hz.mem_maximalIdeal (x := π x) (hmap ▸ List.mem_map_of_mem hx)
    exact (mem_maximalIdeal x).mpr fun hu => (mem_maximalIdeal (π x)).mp hh (hu.map π)
  refine ⟨ys, hmem, hmap ▸ hzreg, ?_⟩
  let W := Ideal.ofList (xs ++ ys)
  have hm := IsLocalRing.map_maximalIdeal_of_surjective π hπ
  have hW : W.map π = Ideal.ofList (xs.map π ++ zs) := by
    rw [Ideal.map_ofList, hmap]
  have hk : RingHom.ker π ≤ maximalIdeal T := by
    intro x hx
    exact (mem_maximalIdeal x).mpr fun hu => by
      have hh := hu.map π
      rw [RingHom.mem_ker.mp hx] at hh
      exact not_isUnit_zero hh
  apply le_antisymm
  · exact (Ideal.radical_mono (sup_le hk (show W ≤ maximalIdeal T from Ideal.span_le.mpr fun _ hx => hmem _ hx))).trans_eq
      (maximalIdeal.isMaximal T).isPrime.radical
  · intro x hx
    have hh : π x ∈ (W.map π).radical := by
      rw [hW, hz.radical_ofList_eq, ← hm]
      exact Ideal.mem_map_of_mem π hx
    obtain ⟨n, hn⟩ := hh
    refine ⟨n, ?_⟩
    rw [← map_pow] at hn
    have hh : x ^ n ∈ (W.map π).comap π := hn
    rwa [Ideal.comap_map_of_surjective' _ hπ, sup_comm] at hh

end DartLean.J2JapaneseSemiNoetherian

end

section

/-! ## Length growth in low dimension

A principal parameter bounds the lengths of powers of an ideal of definition
in dimension at most one.
-/

namespace DartLean.J2JapaneseSemiNoetherian

open IsLocalRing
open scoped Pointwise

private theorem length_span_pow_le {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    Module.length R (R ⧸ Ideal.span {x ^ n}) ≤
      (n : ℕ∞) * Module.length R (R ⧸ Ideal.span {x}) := by
  induction n with
  | zero =>
    have : Subsingleton (R ⧸ Ideal.span {x ^ 0}) := Ideal.Quotient.subsingleton_iff.mpr (by simp)
    simp
  | succ n ih =>
    have h := TauCeti.length_le_add_of_exact
      (Ideal.exact_mulQuot_quotOfMul (a := x) (Ideal.span {x ^ n}))
    have hspan : x • Ideal.span {x ^ n} = Ideal.span ({x ^ (n + 1)} : Set R) := by
      rw [Submodule.smul_span, Set.smul_set_singleton, smul_eq_mul, pow_succ']
    calc
      Module.length R (R ⧸ Ideal.span {x ^ (n + 1)}) =
          Module.length R (R ⧸ x • Ideal.span {x ^ n}) :=
        (Submodule.quotEquivOfEq _ _ hspan.symm).length_eq
      _ ≤ ((n + 1 : ℕ) : ℕ∞) * Module.length R (R ⧸ Ideal.span {x}) := h.trans (by
        rw [Nat.cast_succ, add_mul, one_mul]
        exact add_le_add ih le_rfl)

/-- A Noetherian local ring of dimension at most one has a linear upper bound
on truncation lengths for any ideal whose radical is the maximal ideal. -/
theorem exists_linear_bound_length_pow {R : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (F : Ideal R) (hF : F.radical = maximalIdeal R)
    (hd : ringKrullDim R ≤ 1) :
    ∃ c : ℕ, ∀ n : ℕ, Module.length R (R ⧸ F ^ n) ≤ (c : ℕ∞) * n := by
  obtain ⟨ds, hds⟩ := TauCeti.exists_isSystemOfParameters R
  have hdlen : ds.length ≤ 1 := by rw [← hds.length_eq] at hd; exact_mod_cast hd
  obtain ⟨x, hxm, d, hd⟩ : ∃ x ∈ maximalIdeal R, ∃ d : ℕ,
      maximalIdeal R ^ d ≤ Ideal.span {x} := by
    obtain ⟨d, hd⟩ := hds.exists_pow_le
    cases ds with
    | nil => exact ⟨0, zero_mem _, d, by simpa [Ideal.ofList] using hd⟩
    | cons x xs =>
      have hnil : xs = [] := List.eq_nil_of_length_eq_zero (by simpa using hdlen)
      subst xs
      exact ⟨x, hds.mem_maximalIdeal (by simp), d, by simpa [Ideal.ofList] using hd⟩
  obtain ⟨e, he⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hF.ge
    (IsNoetherian.noetherian (maximalIdeal R))
  have hfinite : Module.length R (R ⧸ Ideal.span {x}) ≠ ⊤ :=
    ne_top_of_le_ne_top (Module.length_ne_top_iff.mpr
      (TauCeti.isFiniteLength_quotient_maximalIdeal_pow d)) (TauCeti.length_quotient_anti hd)
  refine ⟨e * (Module.length R (R ⧸ Ideal.span {x})).toNat, fun n => ?_⟩
  have hle : Ideal.span {x ^ (e * n)} ≤ F ^ n := by
    rw [← Ideal.span_singleton_pow, pow_mul]
    exact Ideal.pow_right_mono ((Ideal.pow_right_mono
      ((Ideal.span_singleton_le_iff_mem _).mpr hxm) e).trans he) n
  calc
    Module.length R (R ⧸ F ^ n) ≤ Module.length R (R ⧸ Ideal.span {x ^ (e * n)}) :=
      TauCeti.length_quotient_anti hle
    _ ≤ _ := (length_span_pow_le x (e * n)).trans (by
      rw [Nat.cast_mul, Nat.cast_mul, ENat.natCast_toNat hfinite, mul_right_comm])

/-- Every graded piece of the maximal-ideal filtration of a Noetherian local
domain with nonzero maximal ideal has positive length. -/
theorem nat_le_length_maximalIdeal_pow {R : Type*} [CommRing R] [IsDomain R]
    [IsLocalRing R] [IsNoetherianRing R] (hm : maximalIdeal R ≠ ⊥) (n : ℕ) :
    (n : ℕ∞) ≤ Module.length R (R ⧸ maximalIdeal R ^ n) := by
  let m := maximalIdeal R
  induction n with
  | zero => simp
  | succ n ih =>
    have hne : ¬ m ^ n ≤ m ^ (n + 1) := by
      intro h
      have hh := Submodule.eq_bot_of_le_smul_of_le_jacobson m (m ^ n)
        (IsNoetherian.noetherian _) (by rwa [Ideal.smul_eq_mul, ← pow_succ'])
        (by rw [IsLocalRing.ringJacobson_eq_maximalIdeal])
      obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm
      exact pow_ne_zero n hx0 ((Ideal.mem_bot.mp) (hh ▸ Ideal.pow_mem_pow hx n))
    have hL : (1 : ℕ∞) ≤ Module.length R (adicLayer m n) := by
      obtain ⟨x, hx, hnx⟩ := Set.not_subset.mp hne
      let z : adicLayer m n := ⟨_, Ideal.mem_map_of_mem _ hx⟩
      have hz : z ≠ 0 := fun h => hnx (Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val h))
      let : Nontrivial (adicLayer m n) := ⟨⟨z, 0, hz⟩⟩
      exact Order.one_le_iff_ne_zero.mpr Module.length_pos.ne'
    have hl := length_cut_adicQuotient_succ m (xs := []) (fun n => RingTheory.Sequence.IsWeaklyRegular.nil R _) n
    have hnil (M : Type _) [AddCommGroup M] [Module R M] :
        Module.length R (M ⧸ (Ideal.ofList ([] : List R) • ⊤ : Submodule R M)) =
          Module.length R M :=
      (Submodule.quotEquivOfEqBot _ (by rw [Ideal.ofList_nil, Submodule.bot_smul])).length_eq
    rw [hnil, hnil, hnil] at hl
    rw [Nat.cast_succ, hl]
    rw [add_comm (n : ℕ∞)]
    exact add_le_add hL ih

/-- Artin–Rees controls the contribution of a principal submodule to the
length of each maximal-adic quotient. -/
theorem exists_length_truncation_step {R : Type*} [CommRing R] [IsDomain R]
    [IsLocalRing R] [IsNoetherianRing R] {x : R} (hx : x ≠ 0) :
    ∃ k : ℕ, ∀ n : ℕ,
      Module.length R (R ⧸ maximalIdeal R ^ n) +
        Module.length R (R ⧸ (maximalIdeal R ^ (n + k) ⊔ Ideal.span {x})) ≤
      Module.length R (R ⧸ maximalIdeal R ^ (n + k)) := by
  let m := maximalIdeal R
  let N := Ideal.span ({x} : Set R)
  let f := LinearMap.mul R R x
  have hN : f.range = N := Ideal.range_mul' x
  let e : R ≃ₗ[R] N :=
    (LinearEquiv.ofInjective f (fun a b hab => mul_left_cancel₀ hx hab)).trans
      (LinearEquiv.ofEq _ _ hN)
  obtain ⟨k, hk⟩ := Ideal.exists_pow_inf_eq_pow_smul (M := R) m N
  refine ⟨k, fun n => ?_⟩
  have hle : (m ^ (n + k) : Ideal R) ⊓ N ≤ m ^ n • N := by
    have hh := hk (n + k) (Nat.le_add_left k n)
    simp only [Ideal.smul_eq_mul, Ideal.mul_top,
      Nat.add_sub_cancel] at hh
    rw [Ideal.smul_eq_mul]
    exact hh.le.trans (Ideal.mul_mono le_rfl inf_le_right)
  have hc : Submodule.comap N.subtype (m ^ (n + k)) ≤ m ^ n • (⊤ : Submodule R N) := by
    rw [← Submodule.comap_subtype_smul]
    exact Submodule.comap_mono (show (m ^ (n + k) : Ideal R) ⊓ N ≤ _ from hle) |>.trans_eq'
      (by rw [Submodule.comap_inf, Submodule.comap_subtype_self, inf_top_eq])
  have he : Module.length R (R ⧸ m ^ n) =
      Module.length R (N ⧸ (m ^ n • (⊤ : Submodule R N))) := by
    have hh := TauCeti.length_quotient_smul_top_congr e (m ^ n)
    rwa [Ideal.smul_eq_mul, Ideal.mul_top] at hh
  rw [TauCeti.length_quotient_eq_length_map_add_length_quotient_sup (N : Submodule R R)
    (m ^ (n + k) : Ideal R), TauCeti.length_map_mkQ, he]
  exact add_le_add (TauCeti.length_quotient_anti hc) le_rfl

/-- Surjective local homomorphisms induce length-nonincreasing maps on the
maximal-adic truncations. -/
theorem length_pow_le_of_surjective_local {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] [Algebra R S]
    (h : Function.Surjective (algebraMap R S)) (n : ℕ) :
    Module.length S (S ⧸ maximalIdeal S ^ n) ≤
      Module.length R (R ⧸ maximalIdeal R ^ n) := by
  have hm := IsLocalRing.map_maximalIdeal_of_surjective (algebraMap R S) h
  have hle : maximalIdeal R ^ n ≤ (maximalIdeal S ^ n).comap (algebraMap R S) := by
    apply Ideal.map_le_iff_le_comap.mp
    rw [Ideal.map_pow, hm]
  let f := Ideal.quotientMapₐ (maximalIdeal S ^ n) (Algebra.ofId R S) hle
  have hf : Function.Surjective f :=
    Ideal.quotientMap_surjective (H := hle) h
  rw [← Module.length_eq_of_surjective (R := S) (M := S ⧸ maximalIdeal S ^ n) h]
  exact Module.length_le_of_surjective f.toLinearMap hf

/-- In a Noetherian local domain with a nonzero nonmaximal prime, the lengths
of maximal-adic quotients cannot satisfy a linear upper bound. -/
theorem no_linear_bound_length_pow_of_prime {R : Type*} [CommRing R] [IsDomain R]
    [IsLocalRing R] [IsNoetherianRing R] {p : Ideal R} [p.IsPrime]
    (hp0 : p ≠ ⊥) (hpm : p < maximalIdeal R)
    (c : ℕ) (hc : ∀ n : ℕ, Module.length R (R ⧸ maximalIdeal R ^ n) ≤ (c : ℕ∞) * n) :
    False := by
  let m := maximalIdeal R
  let S := R ⧸ p
  let π := Ideal.Quotient.mk p
  let : IsLocalRing S := .of_surjective' π Ideal.Quotient.mk_surjective
  let : IsNoetherianRing S := isNoetherianRing_of_surjective R S π Ideal.Quotient.mk_surjective
  have hmS : m.map π = maximalIdeal S :=
    map_maximalIdeal_of_surjective π Ideal.Quotient.mk_surjective
  have hS0 : maximalIdeal S ≠ ⊥ := by
    obtain ⟨z, hzm, hzp⟩ := Set.not_subset.mp hpm.not_ge
    intro hz
    exact hzp (Ideal.Quotient.eq_zero_iff_mem.mp
      (Ideal.mem_bot.mp (hz ▸ hmS ▸ Ideal.mem_map_of_mem π hzm)))
  obtain ⟨x, hxp, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp0
  obtain ⟨k, hk⟩ := exists_length_truncation_step hx0
  have hquot (n : ℕ) : (n : ℕ∞) ≤
      Module.length R (R ⧸ (m ^ n ⊔ Ideal.span {x})) := by
    have hm : m ^ n ⊔ Ideal.span {x} ≤ (maximalIdeal S ^ n).comap π := by
      apply sup_le
      · apply Ideal.map_le_iff_le_comap.mp
        rw [Ideal.map_pow, hmS]
      · rw [Ideal.span_singleton_le_iff_mem]
        change π x ∈ maximalIdeal S ^ n
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hxp]
        exact zero_mem _
    let f := Ideal.quotientMapₐ (maximalIdeal S ^ n) (Ideal.Quotient.mkₐ R p) hm
    have hf : Function.Surjective f :=
      Ideal.quotientMap_surjective (H := hm) Ideal.Quotient.mk_surjective
    have hh := nat_le_length_maximalIdeal_pow hS0 n
    rw [← Module.length_eq_of_surjective (R := S) (M := S ⧸ maximalIdeal S ^ n)
      Ideal.Quotient.mk_surjective] at hh
    exact hh.trans (Module.length_le_of_surjective f.toLinearMap hf)
  let a := c * (k + 1) + 1
  have hgrow (j : ℕ) : (j : ℕ∞) * a ≤ Module.length R (R ⧸ m ^ (a + j * k)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hn : a ≤ a + j * k + k := by omega
      have hh := add_le_add ih ((show (a : ℕ∞) ≤ ((a + j * k + k : ℕ) : ℕ∞) by
        exact_mod_cast hn).trans (hquot (a + j * k + k)))
      rw [Nat.cast_succ, add_mul, one_mul, Nat.succ_mul, ← Nat.add_assoc]
      exact hh.trans (hk (a + j * k))
  have hh := (hgrow a).trans (hc (a + a * k))
  have hn : a * a ≤ c * (a + a * k) := by exact_mod_cast hh
  have ha : a ≠ 0 := by simp [a]
  have hcalc : c * (a + a * k) = c * (k + 1) * a := by ring
  rw [hcalc] at hn
  have hcontra := Nat.le_of_mul_le_mul_right hn (Nat.pos_of_ne_zero ha)
  omega

/-- A linear upper bound on the maximal-adic truncation lengths forces
Krull dimension at most one. -/
theorem ringKrullDim_lt_two_of_linear_bound {R : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (c : ℕ)
    (hc : ∀ n : ℕ, Module.length R (R ⧸ maximalIdeal R ^ n) ≤ (c : ℕ∞) * n) :
    ringKrullDim R < 2 := by
  by_contra! hd
  obtain ⟨p, hp⟩ := exists_prime_quotient_dim_two R hd
  let S := R ⧸ p.asIdeal
  let π := Ideal.Quotient.mk p.asIdeal
  let : IsLocalRing S := .of_surjective' π Ideal.Quotient.mk_surjective
  let : IsNoetherianRing S := isNoetherianRing_of_surjective R S π Ideal.Quotient.mk_surjective
  have hh : ((2 : ℕ) : WithBot ℕ∞) ≤ Order.krullDim (PrimeSpectrum S) := hp.ge
  obtain ⟨l, hl⟩ := Order.le_krullDim_iff.mp hh
  let i : Fin (l.length + 1) := ⟨1, by omega⟩
  let j : Fin (l.length + 1) := ⟨2, by omega⟩
  have hi : l 0 < l i := l.strictMono (show (0 : ℕ) < i from by change (0 : ℕ) < 1; omega)
  have hj : l i < l j := l.strictMono (show (i : ℕ) < j from by change (1 : ℕ) < 2; omega)
  have hlow : (l 0).asIdeal < (l i).asIdeal := hi
  have hhigh : (l i).asIdeal < (l j).asIdeal := hj
  have hp0 : (l i).asIdeal ≠ ⊥ := (bot_le.trans_lt hlow).ne'
  have hpm : (l i).asIdeal < maximalIdeal S :=
    hhigh.trans_le (le_maximalIdeal (l j).isPrime.ne_top)
  exact no_linear_bound_length_pow_of_prime hp0 hpm c fun n =>
    (length_pow_le_of_surjective_local (S := S) Ideal.Quotient.mk_surjective n).trans (hc n)

/-- Truncation by an ideal containing an adic power gives the same length
before and after adic completion, even when the base is non-Noetherian. -/
theorem length_quotient_adic_map {R : Type*} [CommRing R] (I J : Ideal R)
    (hI : I.FG) {n : ℕ} (hn : I ^ n ≤ J) :
    let C := AdicCompletion I R
    Module.length C (C ⧸ J.map (algebraMap R C)) = Module.length R (R ⧸ J) := by
  let C := AdicCompletion I R
  let f := algebraMap R C
  let K := J.map f
  let g := Ideal.quotientMapₐ K (Algebra.ofId R C) Ideal.le_comap_map
  have hcomap : K.comap f ≤ J := by
    exact (Ideal.comap_map_algebraMap_adicCompletion_le (I := I) J).trans
      ((iInf_le _ n).trans_eq (sup_eq_left.mpr hn))
  have hg : Function.Bijective g := by
    refine ⟨Ideal.quotientMap_injective' (H := Ideal.le_comap_map) hcomap, ?_⟩
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, hb⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow hI n a
    refine ⟨Ideal.Quotient.mk J b, ?_⟩
    apply Ideal.Quotient.eq.mpr
    change f b - a ∈ K
    rw [← neg_sub]
    exact K.neg_mem (Ideal.map_mono (f := f) hn hb)
  exact (Module.length_eq_of_surjective (S := C) (R := C ⧸ K) (M := C ⧸ K)
    ((Ideal.Quotient.mk_surjective (I := K)))).trans <|
    (Module.length_eq_of_surjective (S := R) (R := C ⧸ K) (M := C ⧸ K)
      (hg.2.comp (Ideal.Quotient.mk_surjective (I := J)))).symm.trans
      (LinearEquiv.ofBijective g.toLinearMap hg).length_eq.symm

/-- Domination of the original truncation lengths by the cut truncation lengths
preserves the lower dimension bound of two on completion. -/
theorem two_le_dim_cut_completion_of_length {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S]
    (hR : (maximalIdeal R).FG) (hS : (maximalIdeal S).FG)
    (F : Ideal S) (hF : F ≤ maximalIdeal S)
    {e : ℕ} (he : maximalIdeal S ^ e ≤ F)
    (hDim : (2 : WithBot ℕ∞) ≤ ringKrullDim (AdicCompletion (maximalIdeal R) R))
    (hLen : ∀ n : ℕ, Module.length R (R ⧸ maximalIdeal R ^ n) ≤ Module.length S (S ⧸ F ^ n)) :
    (2 : WithBot ℕ∞) ≤ ringKrullDim (AdicCompletion (maximalIdeal S) S) := by
  let m := maximalIdeal S
  let C := AdicCompletion m S
  let f := algebraMap S C
  let : IsLocalRing C := TauCeti.AdicCompletion.isLocalRing_of_le le_rfl hS
  let : IsNoetherianRing C := IsLocalRing.isNoetherianRing_adicCompletion_of_fg hS
  have hmC : m.map f = maximalIdeal C :=
    (TauCeti.AdicCompletion.maximalIdeal_eq_map_of_le le_rfl hS).symm
  have hC : (F.map f).radical = maximalIdeal C := by
    apply le_antisymm
    · exact (Ideal.radical_mono ((Ideal.map_mono hF).trans hmC.le)).trans_eq
        (maximalIdeal.isMaximal C).isPrime.radical
    · intro a ha
      refine ⟨e, ?_⟩
      have hh := Ideal.map_mono (f := f) he
      rw [Ideal.map_pow, hmC] at hh
      exact hh (Ideal.pow_mem_pow ha e)
  by_contra! hsmall
  have hCdim : ringKrullDim C ≤ 1 := by
    change Order.krullDim (PrimeSpectrum C) < ((2 : ℕ) : WithBot ℕ∞) at hsmall
    rw [Order.krullDim_lt_coe_iff] at hsmall
    refine iSup_le fun l => ?_
    have hl : l.length ≤ 1 := by have := hsmall l; omega
    exact_mod_cast hl
  obtain ⟨c, hc⟩ := exists_linear_bound_length_pow (F.map f) hC hCdim
  let mR := maximalIdeal R
  let CR := AdicCompletion mR R
  let : IsLocalRing CR := TauCeti.AdicCompletion.isLocalRing_of_le le_rfl hR
  let : IsNoetherianRing CR := IsLocalRing.isNoetherianRing_adicCompletion_of_fg hR
  have hmR : mR.map (algebraMap R CR) = maximalIdeal CR :=
    (TauCeti.AdicCompletion.maximalIdeal_eq_map_of_le le_rfl hR).symm
  apply (ringKrullDim_lt_two_of_linear_bound (R := CR) c ?_).not_ge hDim
  intro n
  have hlR := length_quotient_adic_map mR (mR ^ n) hR le_rfl
  change Module.length CR (CR ⧸ (mR ^ n).map (algebraMap R CR)) = _ at hlR
  rw [Ideal.map_pow, hmR] at hlR
  have hn : m ^ (e * n) ≤ F ^ n := by
    rw [pow_mul]
    exact Ideal.pow_right_mono he n
  have hlS := length_quotient_adic_map m (F ^ n) hS hn
  change Module.length C (C ⧸ (F ^ n).map f) = _ at hlS
  rw [Ideal.map_pow] at hlS
  rw [hlR]
  exact (hLen n).trans (hlS.symm.le.trans (hc n))

end DartLean.J2JapaneseSemiNoetherian

end

section

/-! ## Dimension after cutting the localized normal cone

Regular parameters in the coefficient ring preserve the ranks of the normal
cone layers. Their length comparison supplies a complete transverse surface.
-/

namespace DartLean.J2JapaneseSemiNoetherian

open IsLocalRing RingTheory.Sequence TauCeti.Excellence
open scoped AdicLayers

noncomputable local instance (priority := high) agCutCoefficientModule {R : Type*} [CommRing R]
    (P : Ideal R) : Module (R ⧸ P) P.AssociatedGraded := Algebra.toModule

/-- Identify the two ways of taking a finite-level quotient after cutting. -/
theorem length_cut_eq_quotient_pow {R : Type*} [CommRing R] (P W : Ideal R) (n : ℕ) :
    let S := R ⧸ W
    let F := P.map (Ideal.Quotient.mk W)
    Module.length R ((R ⧸ P ^ n) ⧸ (W • ⊤ : Submodule R (R ⧸ P ^ n))) =
      Module.length S (S ⧸ F ^ n) := by
  let S := R ⧸ W
  let F := P.map (Ideal.Quotient.mk W)
  let K := W.map (Ideal.Quotient.mk (P ^ n))
  have hK : (W • ⊤ : Submodule R (R ⧸ P ^ n)) = K.restrictScalars R :=
    Ideal.smul_top_eq_map W
  let e1 := Submodule.quotEquivOfEq _ _ hK
  let e2 : ((R ⧸ P ^ n) ⧸ K.restrictScalars R) ≃ₗ[R] ((R ⧸ P ^ n) ⧸ K) :=
    LinearEquiv.refl R _
  let e3 := (DoubleQuot.quotQuotEquivQuotSupₐ R (P ^ n) W).toLinearEquiv
  let e4 := (Ideal.quotientEquivAlgOfEq R (sup_comm (P ^ n) W)).toLinearEquiv
  let e5 := (DoubleQuot.quotQuotEquivQuotSupₐ R W (P ^ n)).symm.toLinearEquiv
  have he : (P ^ n).map (Ideal.Quotient.mkₐ R W) = F ^ n := Ideal.map_pow _ _ _
  let e6 := (Ideal.quotientEquivAlgOfEq R he).toLinearEquiv
  exact ((e1.trans e2).trans (e3.trans (e4.trans (e5.trans e6)))).length_eq.trans
    (Module.length_eq_of_surjective (R := S) (M := S ⧸ F ^ n) Ideal.Quotient.mk_surjective)

/-- With free graded pieces of matching ranks, cutting by regular parameters
preserves the original truncation lengths up to a positive factor. -/
theorem length_pow_le_length_cut_of_free {R S : Type*} [CommRing R] [CommRing S]
    (P : Ideal R) (Q : Ideal S) [Nontrivial (R ⧸ P)] [Q.IsMaximal]
    [∀ n : ℕ, Module.Finite (S ⧸ Q) (Q.GradedPiece n)]
    (ws : List R) (hreg : IsRegular (R ⧸ P) (ws.map (Ideal.Quotient.mk P)))
    [∀ n : ℕ, Module.Free (R ⧸ P) (P.GradedPiece n)]
    [∀ n : ℕ, Module.Finite (R ⧸ P) (P.GradedPiece n)]
    (hrank : ∀ n : ℕ, Module.finrank (R ⧸ P) (P.GradedPiece n) =
      Module.finrank (S ⧸ Q) (Q.GradedPiece n)) (n : ℕ) :
    let B := R ⧸ Ideal.ofList ws
    let F := P.map (Ideal.Quotient.mk (Ideal.ofList ws))
    Module.length S (S ⧸ Q ^ n) ≤ Module.length B (B ⧸ F ^ n) := by
  let : Field (S ⧸ Q) := Ideal.Quotient.field Q
  let V := R ⧸ P
  let W := Ideal.ofList ws
  let c := Module.length R (V ⧸ (W • ⊤ : Submodule R V))
  have hreg' (j : ℕ) : IsWeaklyRegular (adicLayer P j) ws :=
    ((gradedPieceEquivAdicLayer P j).isWeaklyRegular_congr ws).mp
      (isWeaklyRegular_of_free (R := R) (S := V) (M := P.GradedPiece j) hreg.toIsWeaklyRegular)
  have hc : 1 ≤ c := by
    have hh := (isRegular_iff V (ws.map (Ideal.Quotient.mk P))).mp hreg |>.2
    have he : (Ideal.ofList (ws.map (Ideal.Quotient.mk P)) • ⊤ : Submodule V V).restrictScalars R =
        (W • ⊤ : Submodule R V) := by
      rw [Ideal.smul_eq_mul, Ideal.mul_top, ← Ideal.map_ofList]
      exact (Ideal.smul_top_eq_map W).symm
    have hn : Nontrivial (V ⧸ (W • ⊤ : Submodule R V)) :=
      (Submodule.Quotient.nontrivial_iff.mpr (by
        rw [← he]
        exact fun h => hh (Submodule.restrictScalars_injective R V V h.symm)))
    exact Order.one_le_iff_ne_zero.mpr Module.length_pos.ne'
  have hl (j : ℕ) :
      Module.length R (↥(adicLayer P j) ⧸ (W • ⊤ : Submodule R (adicLayer P j))) =
        c * Module.length S (adicLayer Q j) := by
    rw [← TauCeti.length_quotient_smul_top_congr (gradedPieceEquivAdicLayer P j),
      length_cut_of_free (R := R) (S := V) (M := P.GradedPiece j) ws, hrank j, mul_comm c]
    rw [← (gradedPieceEquivAdicLayer Q j).length_eq,
      Module.length_eq_of_surjective (R := S ⧸ Q) (M := Q.GradedPiece j)
        Ideal.Quotient.mk_surjective, Module.length_eq_finrank (S ⧸ Q) (Q.GradedPiece j)]
  dsimp only
  rw [← length_cut_eq_quotient_pow P W n, length_cut_adicQuotient_eq_mul P Q hreg' c hl]
  calc
    _ = 1 * Module.length S (S ⧸ Q ^ n) := (one_mul _).symm
    _ ≤ _ := by gcongr

/-- If the intermediate prime contracts to the prime defining a localization,
then the latter is also the localization at the intermediate prime. -/
theorem isLocalization_atPrime_of_intermediate {A B T : Type*}
    [CommRing A] [CommRing B] [CommRing T] [Algebra A B] [Algebra A T]
    [Algebra B T] [IsScalarTower A B T] (M : Submonoid A) [IsLocalization M B]
    (q : Ideal A) [q.IsPrime] [IsLocalization.AtPrime T q]
    (r : Ideal B) [r.IsPrime] (hr : r.comap (algebraMap A B) = q) :
    IsLocalization.AtPrime T r := by
  have hM : M ≤ q.primeCompl := by
    intro x hx hq
    have hh : x ∈ r.comap (algebraMap A B) := hr.symm ▸ hq
    exact (inferInstance : r.IsPrime).ne_top (r.eq_top_of_isUnit_mem hh (IsLocalization.map_units B ⟨x, hx⟩))
  let N := q.primeCompl.map (algebraMap A B)
  have hN : N ≤ r.primeCompl := by
    rintro y ⟨x, hx, rfl⟩
    exact fun hy => hx (hr ▸ (show x ∈ r.comap (algebraMap A B) from hy))
  have hdvd : ∀ y ∈ r.primeCompl, ∃ z ∈ N, y ∣ z := by
    intro y hy
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj M y
    have ha : a ∈ q.primeCompl := by
      intro ha
      have hh : a ∈ r.comap (algebraMap A B) := hr.symm ▸ ha
      change algebraMap A B a ∈ r at hh
      rw [← hs] at hh
      exact hy ((Ideal.IsPrime.mem_or_mem inferInstance hh).resolve_right
        (fun h => (inferInstance : r.IsPrime).ne_top
          (r.eq_top_of_isUnit_mem h (IsLocalization.map_units B s))))
    exact ⟨algebraMap A B a, ⟨a, ha, rfl⟩, algebraMap A B s, hs.symm⟩
  let : IsLocalization N T := IsLocalization.isLocalization_of_submonoid_le B T M q.primeCompl hM
  exact (IsLocalization.iff_of_le_of_exists_dvd (S := T) N r.primeCompl hN hdvd).mp inferInstance

universe u

variable {A : Type u} [CommRing A]

/-- Cutting the localized free normal cone gives a two-dimensional complete
domain whose image of the prescribed original ideal has maximal radical. -/
theorem exists_transverseDomain [IsLocalRing A] (hJ : IsJ2 A)
    (P q : Ideal A) [P.IsPrime] [q.IsPrime] (hPq : P ≤ q)
    (xs : List A) (hLq : Ideal.ofList xs ≤ q) {k : A} (hkq : k ∉ q)
    (hDim : let Ap := Localization.AtPrime P
      1 < ringKrullDim (AdicCompletion (maximalIdeal Ap) Ap))
    (hRegular : (⟨q.map (Ideal.Quotient.mk P),
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
        (by rwa [Ideal.mk_ker])⟩ : PrimeSpectrum (A ⧸ P)) ∈ regularLocus (A ⧸ P))
    (r : let B := Localization.Away k
       PrimeSpectrum (B ⧸ P.map (algebraMap A B)))
    (hr : let B := Localization.Away k
      let g := (Ideal.Quotient.mk (P.map (algebraMap A B))).comp (algebraMap A B)
      r.asIdeal.comap g = q)
    (hNoeth : let B := Localization.Away k
      IsNoetherianRing (B ⧸ P.map (algebraMap A B)))
    (hFT : let B := Localization.Away k
      let Q := P.map (algebraMap A B)
      Algebra.FiniteType (B ⧸ Q) Q.AssociatedGraded)
    (hCone : let B := Localization.Away k
      let Q := P.map (algebraMap A B)
      r ∈ Module.freeLocus (B ⧸ Q) Q.AssociatedGraded)
    (hreg : let B := Localization.Away k
      let U := B ⧸ P.map (algebraMap A B)
      let g := (Ideal.Quotient.mk (P.map (algebraMap A B))).comp (algebraMap A B)
      IsWeaklyRegular U (xs.map g)) :
    Nonempty (TransverseDomain q (Ideal.ofList xs) P) := by
  let B := Localization.Away k
  let T := Localization.AtPrime q
  let Ap := Localization.AtPrime P
  let Q := P.map (algebraMap A B)
  let H := P.map (algebraMap A T)
  let U := B ⧸ Q
  let V := T ⧸ H
  let : IsNoetherianRing U := hNoeth
  let pB := r.asIdeal.comap (Ideal.Quotient.mk Q)
  let : pB.IsPrime := r.isPrime.comap _
  have hpB : pB.comap (algebraMap A B) = q := hr
  have hMq : Submonoid.powers k ≤ q.primeCompl := by
    rintro a ⟨i, rfl⟩
    exact fun hi => hkq (Ideal.IsPrime.mem_of_pow_mem inferInstance i hi)
  let : Algebra B T := IsLocalization.localizationAlgebraOfSubmonoidLe B T _ _ hMq
  let : IsScalarTower A B T := IsLocalization.localization_isScalarTower_of_submonoid_le B T _ _ hMq
  let : IsLocalization.AtPrime T pB :=
    isLocalization_atPrime_of_intermediate (.powers k) q pB hpB
  have hH : Q.map (algebraMap B T) = H := by
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  let p : PrimeSpectrum (A ⧸ P) :=
    ⟨q.map (Ideal.Quotient.mk P), Ideal.map_isPrime_of_surjective
      Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])⟩
  let : p.asIdeal.IsPrime := p.isPrime
  let : Algebra (A ⧸ P) V := localizedQuotientAlgebra (S := T) P
  have hp : p.asIdeal.comap (Ideal.Quotient.mk P) = q := by
    change (q.map (Ideal.Quotient.mk P)).comap (Ideal.Quotient.mk P) = q
    rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker, sup_eq_left.mpr hPq]
  let : IsLocalization.AtPrime V p.asIdeal := by
    have hh := isLocalization_localizedQuotient (S := T) q.primeCompl P
    have hs := Ideal.map_primeCompl_comap_of_surjective (Ideal.Quotient.mk P)
      Ideal.Quotient.mk_surjective p.asIdeal
    have hpc : (p.asIdeal.comap (Ideal.Quotient.mk P)).primeCompl = q.primeCompl := by
      ext x
      change (x ∉ p.asIdeal.comap (Ideal.Quotient.mk P)) ↔ x ∉ q
      rw [hp]
    rw [hpc] at hs
    rwa [hs] at hh
  let : IsRegularLocalRing V := (mem_regularLocus_iff_of_isLocalization (p := p) V).mp (by
    rw [← regularLocus_eq_tauCeti]
    exact hRegular)
  have hHV : H ≤ maximalIdeal T :=
    (Ideal.map_mono (f := algebraMap A T) hPq).trans_eq
      (IsLocalization.AtPrime.map_eq_maximalIdeal q T)
  have hfgT : (maximalIdeal T).FG :=
    NotJ2.fg_maximalIdeal_of_isJ2 (hJ.of_isLocalization q.primeCompl T)
  have hfgAp : (maximalIdeal Ap).FG :=
    NotJ2.fg_maximalIdeal_of_isJ2 (hJ.of_isLocalization P.primeCompl Ap)
  have hqp : q.primeCompl ≤ P.primeCompl := fun x hx hp => hx (hPq hp)
  let : Algebra T Ap :=
    IsLocalization.localizationAlgebraOfSubmonoidLe T Ap _ _ hqp
  let : IsScalarTower A T Ap :=
    IsLocalization.localization_isScalarTower_of_submonoid_le T Ap _ _ hqp
  let M := P.primeCompl.map (algebraMap A T)
  let : IsLocalization M Ap :=
    IsLocalization.isLocalization_of_submonoid_le T Ap q.primeCompl P.primeCompl hqp
  have hAp : H.map (algebraMap T Ap) = maximalIdeal Ap := by
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq, IsLocalization.AtPrime.map_eq_maximalIdeal]
  have hmapPrime : pB.primeCompl.map (Ideal.Quotient.mk Q) = r.asIdeal.primeCompl :=
    Ideal.map_primeCompl_comap_of_surjective _ Ideal.Quotient.mk_surjective _
  let : Algebra.FiniteType U Q.AssociatedGraded := hFT
  let : Algebra.FiniteType V H.AssociatedGraded := by
    have hh := finiteType_localizedAssociatedGraded (S := T) pB.primeCompl Q
    rwa [hH] at hh
  let : Algebra.FiniteType (Ap ⧸ maximalIdeal Ap) (maximalIdeal Ap).AssociatedGraded := by
    have hh := finiteType_localizedAssociatedGraded (S := Ap) M H
    rwa [hAp] at hh
  let (n : ℕ) : Module.Finite (Ap ⧸ maximalIdeal Ap) ((maximalIdeal Ap).GradedPiece n) :=
    finite_gradedPiece (maximalIdeal Ap) n
  let : Field (Ap ⧸ maximalIdeal Ap) := Ideal.Quotient.field _
  have hOpen : ∀ n : ℕ, Module.Free V (H.GradedPiece n) ∧ Module.Finite V (H.GradedPiece n) := by
    let : Module.Free V H.AssociatedGraded := by
      have hh := free_localizedAssociatedGraded (S := T) pB.primeCompl Q r hmapPrime hCone
      rwa [hH] at hh
    intro n
    let : Module.Finite V (H.GradedPiece n) := finite_gradedPiece H n
    let : Module.Projective V (H.GradedPiece n) := projective_gradedPiece H n
    exact ⟨Module.free_of_projective_of_isLocalRing, inferInstance⟩
  let (n : ℕ) : Module.Free V (H.GradedPiece n) := (hOpen n).1
  let (n : ℕ) : Module.Finite V (H.GradedPiece n) := (hOpen n).2
  have hRank (n : ℕ) : Module.finrank V (H.GradedPiece n) =
      Module.finrank (Ap ⧸ maximalIdeal Ap) ((maximalIdeal Ap).GradedPiece n) := by
    let : Nontrivial (Ap ⧸ H.map (algebraMap T Ap)) :=
      Ideal.Quotient.nontrivial_iff.mpr (hAp.symm ▸ (maximalIdeal.isMaximal Ap).ne_top)
    have hh := finrank_localizedGradedPiece (S := Ap) M H n
    rw [hAp] at hh
    exact hh.symm
  have hregV : IsWeaklyRegular V ((xs.map (algebraMap A T)).map (Ideal.Quotient.mk H)) := by
    have hh : let D := Q.map (algebraMap B T)
        let : Algebra U (T ⧸ D) := localizedQuotientAlgebra (S := T) Q
        IsWeaklyRegular (T ⧸ D)
          (((xs.map (algebraMap A B)).map (Ideal.Quotient.mk Q)).map (algebraMap U (T ⧸ D))) := by
      let D := Q.map (algebraMap B T)
      let : Algebra U (T ⧸ D) := localizedQuotientAlgebra (S := T) Q
      have hloc := isLocalization_localizedQuotient (S := T) pB.primeCompl Q
      rw [hmapPrime] at hloc
      have hreg' : IsWeaklyRegular U ((xs.map (algebraMap A B)).map (Ideal.Quotient.mk Q)) := by
        simpa [List.map_map, Function.comp_def] using hreg
      exact hreg'.of_isLocalization (S := T ⧸ D) (T := r.asIdeal.primeCompl)
    have hh' : IsWeaklyRegular (T ⧸ Q.map (algebraMap B T))
        ((xs.map (algebraMap A T)).map (Ideal.Quotient.mk (Q.map (algebraMap B T)))) := by
      let D := Q.map (algebraMap B T)
      let : Algebra U (T ⧸ D) := localizedQuotientAlgebra (S := T) Q
      have hmaps : ((xs.map (algebraMap A B)).map (Ideal.Quotient.mk Q)).map
          (algebraMap U (T ⧸ D)) =
          (xs.map (algebraMap A T)).map (Ideal.Quotient.mk D) := by
        simp only [List.map_map]
        congr 1
        funext a
        change Ideal.Quotient.mk D (algebraMap B T (algebraMap A B a)) =
          Ideal.Quotient.mk D (algebraMap A T a)
        rw [IsScalarTower.algebraMap_apply A B T]
      exact hmaps ▸ hh
    let e : (T ⧸ Q.map (algebraMap B T)) ≃+* (T ⧸ H) :=
      (Ideal.quotientEquivAlgOfEq T hH).toRingEquiv
    have he : ∀ a : T, e (Ideal.Quotient.mk (Q.map (algebraMap B T)) a) =
        Ideal.Quotient.mk H a := fun a => by
      change Ideal.quotientEquivAlgOfEq T hH
        (Ideal.Quotient.mk (Q.map (algebraMap B T)) a) = _
      simp
    have hrel : List.Forall₂
        (fun (r : T ⧸ Q.map (algebraMap B T)) (s : T ⧸ H) =>
          ∀ x : T ⧸ Q.map (algebraMap B T), e (r • x) = s • e x)
        ((xs.map (algebraMap A T)).map (Ideal.Quotient.mk (Q.map (algebraMap B T))))
        ((xs.map (algebraMap A T)).map (Ideal.Quotient.mk H)) := by
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
      intro a _ x
      rw [smul_eq_mul, smul_eq_mul, map_mul, he a]
    exact (e.toAddEquiv.isWeaklyRegular_congr hrel).mp hh'
  let zs := xs.map (algebraMap A T)
  have hzsm : ∀ z ∈ zs, z ∈ maximalIdeal T := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff T q x).mpr
      (hLq (Ideal.subset_span hx))
  obtain ⟨ys, hys, hyreg, hyprim⟩ := exists_transverse_parameter_lifts (Ideal.Quotient.mk H)
    Ideal.Quotient.mk_surjective TauCeti.IsRegularLocalRing.isCohenMacaulay zs hzsm hregV
  let ws := zs ++ ys
  let W := Ideal.ofList ws
  have hW : W ≤ maximalIdeal T := Ideal.span_le.mpr hys
  let C := T ⧸ W
  let π := Ideal.Quotient.mk W
  let : Nontrivial C :=
    Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (maximalIdeal.isMaximal T).ne_top hW)
  let : IsLocalRing C := .of_surjective' π Ideal.Quotient.mk_surjective
  let F := H.map π
  have hmC : (maximalIdeal T).map π = maximalIdeal C :=
    map_maximalIdeal_of_surjective π Ideal.Quotient.mk_surjective
  have hFg : F ≤ maximalIdeal C := (Ideal.map_mono hHV).trans_eq hmC
  have hrad : (H ⊔ W).radical = maximalIdeal T := by
    simpa only [Ideal.mk_ker] using hyprim
  obtain ⟨e, he⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad.ge hfgT
  have hpower : maximalIdeal C ^ e ≤ F := by
    have hh := Ideal.map_mono (f := π) he
    rwa [Ideal.map_pow, hmC, Ideal.map_sup, Ideal.map_quotient_self, sup_bot_eq] at hh
  have hfgC : (maximalIdeal C).FG := hmC ▸ hfgT.map π
  have hd : (2 : WithBot ℕ∞) ≤ ringKrullDim (AdicCompletion (maximalIdeal Ap) Ap) := by
    let E := AdicCompletion (maximalIdeal Ap) Ap
    let : IsLocalRing E := TauCeti.AdicCompletion.isLocalRing_of_le le_rfl hfgAp
    let : IsNoetherianRing E := IsLocalRing.isNoetherianRing_adicCompletion_of_fg hfgAp
    let l := LTSeries.longestOf (PrimeSpectrum E)
    have hl : ringKrullDim E = (l.length : WithBot ℕ∞) :=
      Order.krullDim_eq_length_of_finiteDimensionalOrder
    change 1 < ringKrullDim E at hDim
    rw [hl] at hDim ⊢
    have hh : 1 < l.length := by exact_mod_cast hDim
    exact_mod_cast (show 2 ≤ l.length by omega)
  have hlength (n : ℕ) :
      Module.length Ap (Ap ⧸ maximalIdeal Ap ^ n) ≤ Module.length C (C ⧸ F ^ n) :=
    length_pow_le_length_cut_of_free H (maximalIdeal Ap) ws hyreg hRank n
  refine exists_transverseDomain_of_cut_completion W hW hfgT ?_ ?_ ?_
  · rw [Ideal.map_ofList]
    exact Ideal.span_mono fun x hx => List.mem_append_left _ hx
  · change (P.map (π.comp (algebraMap A T))).radical = maximalIdeal C
    rw [← Ideal.map_map]
    change F.radical = maximalIdeal C
    exact le_antisymm ((Ideal.radical_mono hFg).trans_eq (maximalIdeal.isMaximal C).isPrime.radical)
      (fun x hx => ⟨e, hpower (Ideal.pow_mem_pow hx e)⟩)
  · exact two_le_dim_cut_completion_of_length hfgAp hfgC F hFg hpower hd hlength

end DartLean.J2JapaneseSemiNoetherian

end

section

/-! ## The normalized surface and a derivation on the original image

A nonzero bounded derivation detects an element on the dense localization.
The fraction formula for localization then gives an element of the original
ring detected by the restricted derivation on the normalization.
-/

namespace DartLean.J2JapaneseSemiNoetherian

open IsLocalRing
open scoped nonZeroDivisors

universe u

variable {A : Type u} [CommRing A]

/-- Input to the pencil construction on the complete normalized surface. -/
structure SurfacePencilInput {q L J : Ideal A} [q.IsPrime] (S : TransverseDomain q L J) where
  T : Type u
  [commT : CommRing T]
  [domT : IsDomain T]
  [normalT : IsIntegrallyClosed T]
  [localT : IsLocalRing T]
  [noethT : IsNoetherianRing T]
  [completeT : IsAdicComplete (maximalIdeal T) T]
  [algT : let := S.commD; Algebra S.D T]
  [finiteT : let := S.commD; let := algT; Module.Finite S.D T]
  krull : IsKrullDomainPred T
  dimT : ringKrullDim T = 2
  f : A →+* T
  f_eq : let := S.commD; let := S.algD; let := algT
    f = (algebraMap S.D T).comp (algebraMap A S.D)
  cut_zero : L ≤ RingHom.ker f
  ideal_primary : (J.map f).radical = maximalIdeal T
  center : (maximalIdeal T).comap f = q
  derivation : Derivation ℤ T T
  exists_nonzero : ∃ z : A, derivation (f z) ≠ 0

/-- A bounded derivation detecting a dense localization also detects the
original ring, since every denominator maps to a unit. -/
theorem exists_nonzero_derivation_apply_of_localization {q : Ideal A} [q.IsPrime]
    {T : Type*} [CommRing T] (f : Localization.AtPrime q →+* T)
    (δ : Derivation ℤ T T)
    (h : ∃ b : Localization.AtPrime q, δ (f b) ≠ 0) :
    ∃ a : A, δ (f (algebraMap A (Localization.AtPrime q) a)) ≠ 0 := by
  by_contra! hz
  obtain ⟨b, hb⟩ := h
  let R := Localization.AtPrime q
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj q.primeCompl b
  have hh := congrArg (fun t => δ (f t)) hs
  change δ (f (b * algebraMap A R s)) = δ (f (algebraMap A R a)) at hh
  rw [map_mul, δ.leibniz, hz, hz, smul_zero, zero_add, smul_eq_mul] at hh
  have hu : IsUnit (f (algebraMap A R s)) := (IsLocalization.map_units R s).map f
  exact hb ((IsUnit.mul_right_eq_zero hu).mp hh)

/-- Normalize the transverse domain and restrict a bounded nonzero derivation
that detects an element of the original ring. -/
theorem exists_surfacePencilInput {q L J : Ideal A} [q.IsPrime] (S : TransverseDomain q L J) :
    Nonempty (SurfacePencilInput S) := by
  let D := S.D
  let R := Localization.AtPrime q
  let := S.commD
  let := S.domD
  let := S.localD
  let := S.noethD
  let := S.completeD
  let := S.algD
  let := S.algLocal
  let := S.towerD
  let := S.localMap
  obtain ⟨N⟩ := completeNormalization D
  let T := integralClosure D (FractionRing D)
  let := N.finite
  let := N.isLocal
  let := N.noetherian
  let := N.complete
  let : IsIntegrallyClosed T :=
    integralClosure.isIntegrallyClosedOfFiniteExtension (FractionRing D)
  let g := algebraMap D T
  let f := g.comp (algebraMap A D)
  let φ := g.comp (algebraMap R D)
  have he : f = φ.comp (algebraMap A R) := by
    change g.comp (algebraMap A D) = (g.comp (algebraMap R D)).comp (algebraMap A R)
    rw [IsScalarTower.algebraMap_eq A R D]
    rfl
  have hd : ringKrullDim T = 2 := N.dim_eq.trans S.dimD
  have hd' : 1 < ringKrullDim T := by rw [hd]; norm_num
  let F := FractionRing T
  let : CommRing F := OreLocalization.instCommRing
  let : Algebra ℤ F := Ring.toIntAlgebra F
  let : IsFractionRing T (FractionRing D) :=
    integralClosure.isFractionRing_of_finite_extension (FractionRing D) (FractionRing D)
  let e := IsLocalization.algEquiv T⁰ (FractionRing D) F
  let eD : FractionRing D ≃ₐ[D] F :=
    AlgEquiv.ofCommutes e.toRingEquiv (fun a => by
        change e (algebraMap D (FractionRing D) a) = algebraMap T F (g a)
        rw [IsScalarTower.algebraMap_apply D T (FractionRing D)]
        exact e.commutes (g a))
  let : IsFractionRing D F := IsLocalization.isLocalization_of_algEquiv D⁰ eD
  let prop (alg : Algebra ℤ F) : Prop :=
    ∃ d : @Derivation ℤ F F Int.instCommSemiring OreLocalization.instCommSemiring
        OreLocalization.instAddCommMonoidOreLocalization alg Semiring.toModule
        (AddCommGroup.toIntModule F),
      d ≠ 0 ∧ ∀ t : T, IsLocalization.IsInteger T (d.toLinearMap (algebraMap T F t))
  let alg₀ : Algebra ℤ F := @OreLocalization.instAlgebra T _ T⁰ _ ℤ _ (Ring.toIntAlgebra T)
  have hi : prop alg₀ := by
    obtain ⟨d, hn, hb⟩ := exists_complete_bounded_derivation T hd'
    exact ⟨d, hn, hb⟩
  have heq : alg₀ = Ring.toIntAlgebra F :=
    Subsingleton.elim _ _
  have hh : prop (Ring.toIntAlgebra F) := congrArg prop heq ▸ hi
  obtain ⟨d, hdn, hdb⟩ := hh
  obtain ⟨b, hb⟩ := exists_nonzero_derivation_apply_of_approx
    (A := R) (D := D) (T := T) (F := F) S.approx d hdn hdb
  obtain ⟨δ, hδ⟩ := exists_restrict_bounded_derivation d hdb
  have hb' : δ (φ b) ≠ 0 := by
    intro hz
    apply hb
    change d (algebraMap T F (φ b)) = 0
    rw [← hδ, hz, map_zero]
  obtain ⟨z, hz⟩ := exists_nonzero_derivation_apply_of_localization φ δ ⟨b, hb'⟩
  have hcut : L ≤ RingHom.ker f := by
    intro a ha
    change g (algebraMap A D a) = 0
    rw [show algebraMap A D a = 0 from S.cut_zero ha, map_zero]
  have hprim : (J.map f).radical = maximalIdeal T := by
    rw [← Ideal.map_map]
    exact radical_map_eq_maximalIdeal (J.map (algebraMap A D)) S.ideal_primary
  let : IsLocalHom φ := RingHom.isLocalHom_comp g (algebraMap R D)
  have hc : (maximalIdeal T).comap f = q := by
    rw [he, ← Ideal.comap_comap, IsLocalRing.maximalIdeal_comap φ]
    exact IsLocalization.AtPrime.under_maximalIdeal R q
  exact ⟨{
    T := T
    krull := N.krull
    dimT := hd
    f := f
    f_eq := rfl
    cut_zero := hcut
    ideal_primary := hprim
    center := hc
    derivation := δ
    exists_nonzero := ⟨z, he.symm ▸ hz⟩ }⟩

end DartLean.J2JapaneseSemiNoetherian

end
