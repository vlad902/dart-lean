module

public import DartLean.Slop.Injectivity.FIInjectiveACCP
public import DartLean.Slop.Localization.OreGrowth
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Basic

@[expose] public section

namespace DartLean.FIPolynomialIdentity

/-! # Word independence in a failed FI-injective complement

An injective operator and a second operator whose image crosses the first operator's range
give an explicit family of independent words. This works at a single vector outside
the fixed space, and in each degree independently.
-/

open OreGrowth

variable {k W : Type*} [Field k] [AddCommGroup W] [Module k W]

/-- Act on a vector by right-ordered words in two operators. -/
def wordApply (U V : Module.End k W) : (n : ℕ) → (Fin n → Bool) → W → W
  | 0, _, w => w
  | n + 1, l, w =>
      (if l (Fin.last n) then V else U) (wordApply U V n (Fin.init l) w)

/-- At any point outside the fixed subspace, all words of a given length are independent,
even modulo the fixed subspace. -/
theorem linearIndependent_wordApply (U V : Module.End k W) (hU : Function.Injective U)
    (hV : ∀ w, V w ∈ LinearMap.range U ↔ U w = w)
    {w : W} (hw : U w ≠ w) (n : ℕ) :
    LinearIndependent k (fun l : (Fin n → Bool) =>
      (LinearMap.ker (1 - U)).mkQ (wordApply U V n l w)) := by
  classical
  let F : Submodule k W := LinearMap.ker (1 - U)
  have hF (z : W) : z ∈ F ↔ U z = z := by
    change z - U z = 0 ↔ U z = z
    rw [sub_eq_zero, eq_comm]
  have hFR : F ≤ LinearMap.range U := fun z hz => ⟨z, (hF z).mp hz⟩
  have hind (n : ℕ) (c : (Fin n → Bool) → k)
      (hc : (∑ l, c l • wordApply U V n l w) ∈ F) : ∀ l, c l = 0 := by
    induction n with
    | zero =>
        change (∑ l : Fin 0 → Bool, c l • w) ∈ F at hc
        intro l
        rw [Finset.univ_unique, Finset.sum_singleton] at hc
        have hc' : c l • w ∈ F := by
          convert hc using 2
          congr 1
          exact Subsingleton.elim _ _
        by_contra h
        apply hw
        apply (hF w).mp
        have := F.smul_mem ((c l)⁻¹) hc'
        rwa [smul_smul, inv_mul_cancel₀ h, one_smul] at this
    | succ n ih =>
        let p := ∑ l : Fin n → Bool, c (Fin.snoc l false) • wordApply U V n l w
        let q := ∑ l : Fin n → Bool, c (Fin.snoc l true) • wordApply U V n l w
        have hpq : U p + V q ∈ F := by
          rw [← Equiv.sum_comp (snocEquiv n) (fun l => c l • wordApply U V (n + 1) l w),
            Fintype.sum_prod_type] at hc
          simp only [snocEquiv_apply, Fintype.sum_bool, wordApply, Fin.snoc_last, Fin.init_snoc,
            ↓reduceIte, Bool.false_eq_true] at hc
          simpa only [p, q, map_sum, map_smul, ← Finset.sum_add_distrib, add_comm] using hc
        have hq : q ∈ F := by
          apply (hF q).mpr
          apply (hV q).mp
          have h := (LinearMap.range U).sub_mem (hFR hpq) ⟨p, rfl⟩
          simpa using h
        have hz := ih (fun l => c (Fin.snoc l true)) hq
        have hq0 : q = 0 := by simp [q, hz]
        have hp : p ∈ F := by
          apply (hF p).mpr
          apply hU
          apply (hF (U p)).mp
          simpa [hq0] using hpq
        have hz' := ih (fun l => c (Fin.snoc l false)) hp
        intro l
        cases hb : l (Fin.last n) with
        | false => simpa only [← hb, Fin.snoc_init_self] using hz' (Fin.init l)
        | true => simpa only [← hb, Fin.snoc_init_self] using hz (Fin.init l)
  rw [Fintype.linearIndependent_iff]
  intro c hc
  apply hind n c
  change (∑ l, c l • F.mkQ (wordApply U V n l w)) = 0 at hc
  simp_rw [← LinearMap.map_smul, ← map_sum] at hc
  exact (Submodule.Quotient.mk_eq_zero _).mp hc

section FI

variable {R : Type*} [Ring R] [Algebra k R]

private theorem cancel_mod_maximal_disjoint {b d : R} {K : Ideal R}
    (hmax : Maximal (fun J : Ideal R => Disjoint (Ideal.span {b}) J) K)
    (hd : ∀ r ∈ K, r * d ∈ K) (hbd : b * d = b) {r : R} (hr : r * d ∈ K) : r ∈ K := by
  let J : Ideal R := Submodule.comap (LinearMap.mulRight R d) K
  have hdisj : Disjoint (Ideal.span {b}) J := by
    rw [Submodule.disjoint_def]
    intro s hs hsd
    obtain ⟨v, rfl⟩ := Ideal.mem_span_singleton'.mp hs
    change v * b * d ∈ K at hsd
    rw [mul_assoc, hbd] at hsd
    exact Submodule.disjoint_def.mp hmax.1 _
      (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self b)) hsd
  exact hmax.2 hdisj hd hr

/-- Failure of semipotence in a left FI-injective algebra over a field forces
exponentially many independent words in a fixed pair of elements. -/
theorem exists_independent_words_of_not_p48 (hFI : P_108.left R) (hbad : ¬ P_48 R) :
    ∃ y g : R, ∀ n, LinearIndependent k (fun l : Fin n → Bool => wordProd y g l) := by
  classical
  have hpi := T_160 hFI
  have hbad' : ∃ a : R, a ∉ Ring.jacobson R ∧
      ¬ ∃ f : R, IsIdempotentElem f ∧ (∃ t, f = a * t) ∧ f ≠ 0 := by
    by_contra! h
    exact hbad (FIIZero.p48_of_forall h)
  obtain ⟨a, ha, hnid⟩ := hbad'
  obtain ⟨b, hb, hdisj⟩ := FIACCP.exists_disjoint_of_not_mem hpi ha
  obtain ⟨K, hla, hmax⟩ := exists_maximal_disjoint_of_le hdisj
  obtain ⟨x, hxK, hxb⟩ :=
    FIInjective.exists_mul_of_disjoint hFI hmax.1.symm (Submodule.fg_span_singleton b)
  have hbx := hxb b (Ideal.mem_span_singleton_self b)
  obtain ⟨t₀, ht₀⟩ := FIACCP.exists_mul_sq_eq hpi hmax hxK hxb
  let L : Ideal R := Ideal.span {x}
  have hKL : Disjoint K L := by
    rw [Submodule.disjoint_def]
    intro r hrK hrL
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hrL
    calc s * x = s * (x * x * t₀) := by rw [ht₀]
      _ = (s * x * x) * t₀ := by simp only [mul_assoc]
      _ = 0 := by rw [hxK _ hrK, zero_mul]
  obtain ⟨d, hdK, hdL⟩ :=
    FIInjective.exists_mul_of_disjoint hFI hKL (Submodule.fg_span_singleton x)
  let t := d * t₀
  have htK (r : R) (hr : r ∈ K) : r * t = 0 := by simp [t, ← mul_assoc, hdK r hr]
  have hxt : x * x * t = x := by
    rw [show x * x * t = (x * x * d) * t₀ by simp only [t, mul_assoc]]
    rw [hdL _ (Ideal.mul_mem_left L x (Ideal.mem_span_singleton_self x)), ht₀]
  have hbt : b * t = b := by
    calc b * t = b * (x * x * t) := by simp only [← mul_assoc, hbx]
      _ = b := by rw [hxt, hbx]
  let y := x * t
  have hyL (r : R) (hr : r ∈ L) : r * y = r := by
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hr
    calc s * x * y = s * (x * x * t) := by simp only [y, mul_assoc]
      _ = s * x := by rw [hxt]
  have hby : b * y = b := by simp only [y, ← mul_assoc, hbx, hbt]
  have hyK (r : R) (hr : r ∈ K) : r * y = 0 := by simp [y, ← mul_assoc, hxK r hr]
  let g := (1 - y) * t
  let J : Ideal R := K ⊔ L
  have hyJ (r : R) (hr : r ∈ J) : r * y ∈ J := by
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hr
    rw [add_mul, hyK u hu, hyL v hv, zero_add]
    exact Submodule.mem_sup_right hv
  have hgJ (r : R) (hr : r ∈ J) : r * g = 0 := by
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hr
    rw [show (u + v) * g = ((u + v) - (u + v) * y) * t by simp only [g, ← mul_assoc, mul_sub, mul_one],
      add_mul, hyK u hu, hyL v hv, zero_add, add_sub_cancel_right, htK u hu]
  let W := R ⧸ J
  let q := J.mkQ
  let U₀ : Module.End R W := J.liftQ (q.comp (LinearMap.mulRight R y)) (by
    intro r hr
    exact (Submodule.Quotient.mk_eq_zero _).mpr (hyJ r hr))
  let V₀ : Module.End R W := J.liftQ (q.comp (LinearMap.mulRight R g)) (by
    intro r hr
    exact (Submodule.Quotient.mk_eq_zero _).mpr (show r * g ∈ J from by
      rw [hgJ r hr]; exact J.zero_mem))
  let U : Module.End k W := U₀.restrictScalars k
  let V : Module.End k W := V₀.restrictScalars k
  have hU (r : R) : U (q r) = q (r * y) := rfl
  have hV (r : R) : V (q r) = q (r * g) := rfl
  have cut (r : R) : q r = 0 ↔ r ∈ J := Submodule.Quotient.mk_eq_zero _
  have eqv (r s : R) : q r = q s ↔ r - s ∈ J := by rw [← cut, map_sub, sub_eq_zero]
  have hyinj : Function.Injective U := by
    apply (LinearMap.ker_eq_bot (f := U)).mp
    rw [Submodule.eq_bot_iff]
    intro z hz
    obtain ⟨r, rfl⟩ := J.mkQ_surjective z
    change U (q r) = 0 at hz
    rw [hU, cut] at hz
    obtain ⟨u, hu, v, hv, hh⟩ := Submodule.mem_sup.mp hz
    have hk : (r - v) * y ∈ K := by
      rwa [sub_mul, hyL _ hv, ← hh, add_sub_cancel_right]
    have hrK := cancel_mod_maximal_disjoint hmax (fun s hs => by rw [hyK s hs]; exact K.zero_mem)
      hby hk
    exact (cut r).mpr (Submodule.mem_sup.mpr ⟨r-v, hrK, v, hv, by abel⟩)
  have hcross (z : W) : V z ∈ LinearMap.range U ↔ U z = z := by
    obtain ⟨r, rfl⟩ := J.mkQ_surjective z
    change (∃ z, U z = V (q r)) ↔ _
    rw [hU, hV, eqv]
    constructor
    · rintro ⟨z, hz⟩
      obtain ⟨s, rfl⟩ := J.mkQ_surjective z
      rw [hU, eqv] at hz
      obtain ⟨u, hu, v, hv, hh⟩ := Submodule.mem_sup.mp hz
      have hk : (s * x - (r - r * y) - v * x) * t ∈ K := by
        rw [sub_mul, sub_mul, mul_assoc v x t, hyL v hv, mul_assoc s x t, show (r - r * y) * t = r * g by simp only [g, ← mul_assoc, mul_sub, mul_one]]
        change s * y - r * g - v ∈ K
        rwa [← hh, add_sub_cancel_right]
      have hm := cancel_mod_maximal_disjoint hmax
        (fun s hs => by rw [htK s hs]; exact K.zero_mem) hbt hk
      have hmem : s * x - v * x ∈ L := by
        exact L.sub_mem (Ideal.mul_mem_left L _ (Ideal.mem_span_singleton_self x))
          (Ideal.mul_mem_left L _ (Ideal.mem_span_singleton_self x))
      exact Submodule.mem_sup.mpr ⟨_, hm, _, L.neg_mem hmem, by abel⟩
    · intro hr
      obtain ⟨u, hu, v, hv, hh⟩ := Submodule.mem_sup.mp hr
      obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hv
      refine ⟨q (-s), ?_⟩
      rw [hU, eqv]
      have hrg : r * g = - (s * y) := by
        calc r * g = (r - r * y) * t := by simp only [g, ← mul_assoc, mul_sub, mul_one]
          _ = -(u + v) * t := by rw [hh]; congr 1; abel
          _ = -(s * y) := by
            rw [neg_mul, add_mul, htK u hu, zero_add, ← hs, mul_assoc]
      rw [neg_mul, hrg, sub_self]
      exact J.zero_mem
  have hproper : U (q 1) ≠ q 1 := by
    intro he
    rw [hU, one_mul, eqv] at he
    have hm : 1 - y ∈ J := by
      convert J.neg_mem he using 1
      abel
    let e := 1 - (1 - y) ^ 2
    have hA : (1 - y) ^ 2 ∈ K := by
      obtain ⟨u, hu, v, hv, hh⟩ := Submodule.mem_sup.mp hm
      rw [pow_two]
      nth_rw 1 [← hh]
      rw [mul_sub, mul_one, add_mul, hyK u hu, hyL v hv, zero_add,
        add_sub_cancel_right]
      exact hu
    have heK (r : R) (hr : r ∈ K) : r * e = 0 := by
      rw [show r * e = r - r * (1 - y) ^ 2 by simp [e, mul_sub], pow_two,
        ← mul_assoc, mul_sub r, mul_one, hyK r hr, sub_zero, mul_sub, mul_one, hyK r hr,
        sub_zero, sub_self]
    have hee : IsIdempotentElem e := by
      change e * e = e
      rw [show e * e = e - (1 - y) ^ 2 * e by simp [e, sub_mul], heK _ hA, sub_zero]
    have hbe : b * e = b := by
      simp [e, mul_sub, pow_two, ← mul_assoc, hby]
    obtain ⟨r, hr⟩ := (P_95_iff R).mp hpi a e fun s hs =>
      heK s (hla (mem_leftAnnihilator_singleton.mpr hs))
    exact hnid ⟨e, hee, ⟨r, hr⟩, fun he0 => hb (by simpa [he0] using hbe.symm)⟩
  refine ⟨y, g, fun n => ?_⟩
  let F : Submodule k W := LinearMap.ker (1 - U)
  let f : R →ₗ[k] (W ⧸ F) := F.mkQ.comp (q.restrictScalars k)
  have hword (n : ℕ) (l : (Fin n → Bool)) :
      q (wordProd y g l) = wordApply U V n l (q 1) := by
    induction n with
    | zero => rfl
    | succ n ih =>
        cases hb : l (Fin.last n) with
        | false => simp only [wordProd_succ, wordApply, hb, Bool.false_eq_true, ↓reduceIte,
            ← ih (Fin.init l), hU]
        | true => simp only [wordProd_succ, wordApply, hb, ↓reduceIte, ← ih (Fin.init l), hV]
  have hi := linearIndependent_wordApply U V hyinj hcross hproper n
  apply LinearIndependent.of_comp f
  have heq : f ∘ (fun l : Fin n → Bool => wordProd y g l) = fun l =>
      F.mkQ (wordApply U V n l (q 1)) := by
    funext l
    exact congrArg F.mkQ (hword n l)
  rw [heq]
  exact hi

private theorem wordProd_map {S : Type*} [Ring S] [Algebra k S] (f : S →ₐ[k] R)
    (a b : S) (n : ℕ) (l : Fin n → Bool) :
    f (wordProd a b l) = wordProd (f a) (f b) l := by
  induction n with
  | zero => simp
  | succ n ih =>
      cases hb : l (Fin.last n) <;> simp [wordProd_succ, hb, ih]

private theorem not_independent_words_of_polyGrowth (G : PolyGrowth k R) (a b : R) :
    ¬ ∀ n, LinearIndependent k (fun l : Fin n → Bool => wordProd a b l) := by
  intro h
  obtain ⟨ma, hma⟩ := G.exists_mem a
  obtain ⟨mb, hmb⟩ := G.exists_mem b
  let m := max ma mb
  have ham : a ∈ G.V m := G.monotone (le_max_left ma mb) hma
  have hbm : b ∈ G.V m := G.monotone (le_max_right ma mb) hmb
  obtain ⟨n, hn⟩ := exists_poly_lt_two_pow G.bound G.deg m
  let _ := G.finite (m * n)
  have hli : LinearIndependent k (fun l : Fin n → Bool =>
      (⟨wordProd a b l, G.wordProd_mem ham hbm n l⟩ : G.V (m * n))) :=
    LinearIndependent.of_comp (G.V (m * n)).subtype (h n)
  have hdim : 2 ^ n ≤ Module.finrank k (G.V (m * n)) := by
    simpa using hli.fintype_card_le_finrank
  exact (not_le.mpr hn) (hdim.trans (G.finrank_le _))

private theorem not_independent_words_of_polyGrowth_map {S : Type*} [Ring S] [Algebra k S]
    (G : PolyGrowth k S) (f : S →ₐ[k] R) (a b : S) :
    ¬ ∀ n, LinearIndependent k (fun l : Fin n → Bool => wordProd (f a) (f b) l) := by
  intro h
  apply not_independent_words_of_polyGrowth G a b
  intro n
  apply LinearIndependent.of_comp f.toLinearMap
  simpa [Function.comp_def, wordProd_map] using h n

/-- FI-injective algebras with a polynomially bounded exhaustive filtration are semipotent. -/
theorem p48_of_polyGrowth_left (hFI : P_108.left R) (G : PolyGrowth k R) : P_48 R := by
  by_contra hbad
  obtain ⟨a, b, h⟩ := exists_independent_words_of_not_p48 (k := k) hFI hbad
  exact not_independent_words_of_polyGrowth G a b h

/-- The right-handed polynomial growth criterion. -/
theorem p48_of_polyGrowth_right (hFI : P_108.right R) (G : PolyGrowth k R) : P_48 R :=
  (P_48.symmetric_iff R).mpr (p48_of_polyGrowth_left hFI G.op)

/-- It suffices that each pair belongs to a subalgebra of polynomial growth. -/
theorem p48_of_pairwise_polyGrowth_left (hFI : P_108.left R)
    (hG : ∀ a b : R, ∃ S : Subalgebra k R, a ∈ S ∧ b ∈ S ∧ Nonempty (PolyGrowth k S)) :
    P_48 R := by
  by_contra hbad
  obtain ⟨a, b, h⟩ := exists_independent_words_of_not_p48 (k := k) hFI hbad
  obtain ⟨S, ha, hb, ⟨G⟩⟩ := hG a b
  exact not_independent_words_of_polyGrowth_map G S.val ⟨a, ha⟩ ⟨b, hb⟩ h

/-- The right-handed local polynomial growth criterion. -/
theorem p48_of_pairwise_polyGrowth_right (hFI : P_108.right R)
    (hG : ∀ a b : R, ∃ S : Subalgebra k R, a ∈ S ∧ b ∈ S ∧ Nonempty (PolyGrowth k S)) :
    P_48 R := by
  by_contra hbad
  have hbad' : ¬ P_48 Rᵐᵒᵖ := fun h => hbad ((P_48.symmetric_iff R).mpr h)
  obtain ⟨a, b, h⟩ := exists_independent_words_of_not_p48 (k := k) hFI hbad'
  obtain ⟨S, ha, hb, ⟨G⟩⟩ := hG a.unop b.unop
  exact not_independent_words_of_polyGrowth_map G.op (AlgHom.op S.val)
    (MulOpposite.op ⟨a.unop, ha⟩) (MulOpposite.op ⟨b.unop, hb⟩) h

end FI

end DartLean.FIPolynomialIdentity
