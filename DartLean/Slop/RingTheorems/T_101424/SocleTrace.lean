module

public import DartLean.Slop.RingProperties.P_79.Def
public import DartLean.Slop.Injectivity.Essential
public import Mathlib.RingTheory.SimpleModule.Isotypic
public import Mathlib.RingTheory.Noetherian.Basic

@[expose] public section

namespace DartLean.ZornFPFSimpleInjective

/-! # Socle traces in a left FPF ring

For a two-sided semisimple ideal and any simple quotient of that ideal, the core of
the kernel in the ring has finite-codimension intersection with the given ideal.
-/

universe u

variable {R : Type u} [Ring R]

theorem exists_finite_trace (h : P_79.left R)
    (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M] [FaithfulSMul R M] :
    ∃ (n : ℕ) (f : Fin n → M →ₗ[R] R) (x : Fin n → M), ∑ i, f i (x i) = 1 := by
  classical
  obtain ⟨n, f, hf⟩ := h M inferInstance inferInstance
  obtain ⟨x, hx⟩ := hf 1
  refine ⟨n, fun i => f.comp (LinearMap.single R (fun _ : Fin n => M) i), x, ?_⟩
  have he := congrArg f (Finset.univ_sum_single x)
  simpa only [map_sum, LinearMap.comp_apply, LinearMap.single_apply, hx] using he

theorem exists_finite_trace_prod (h : P_79.left R)
    (M N : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N] [FaithfulSMul R (M × N)] :
    ∃ (n : ℕ) (f : Fin n → M →ₗ[R] R) (g : Fin n → N →ₗ[R] R)
      (x : Fin n → M) (y : Fin n → N), ∑ i, (f i (x i) + g i (y i)) = 1 := by
  obtain ⟨n, k, z, hk⟩ := exists_finite_trace h (M × N)
  refine ⟨n, fun i => (k i).comp (LinearMap.inl R M N),
    fun i => (k i).comp (LinearMap.inr R M N), fun i => (z i).1, fun i => (z i).2, ?_⟩
  rw [← hk]
  exact Finset.sum_congr rfl fun i _ => by
    change k i ((z i).1, 0) + k i (0, (z i).2) = k i (z i)
    rw [← map_add]
    congr 1
    simp

theorem faithful_of_kills_zero (M : Type u) [AddCommGroup M] [Module R M]
    (h : ∀ a : R, (∀ x : M, a • x = 0) → a = 0) : FaithfulSMul R M := by
  refine ⟨fun {a b} he => sub_eq_zero.mp (h (a - b) fun x => ?_)⟩
  rw [sub_smul, he x, sub_self]

theorem quotient_map_apply (I : Ideal R) (f : (R ⧸ I) →ₗ[R] R) (r : R) :
    f (I.mkQ r) = r * f (I.mkQ 1) := by
  rw [← smul_eq_mul r (f (I.mkQ 1)), ← map_smul, ← map_smul, smul_eq_mul, mul_one]

theorem quotient_map_kills (I : Ideal R) (f : (R ⧸ I) →ₗ[R] R) {r : R} (hr : r ∈ I) :
    r * f (I.mkQ 1) = 0 := by
  rw [← quotient_map_apply]
  change f (Submodule.Quotient.mk r) = 0
  rw [(Submodule.Quotient.mk_eq_zero I).mpr hr, map_zero]

theorem annihilator_quotient_le (I : Ideal R) : Module.annihilator R (R ⧸ I) ≤ I := by
  intro x hx
  have h := Module.mem_annihilator.mp hx (I.mkQ 1)
  rw [← map_smul, smul_eq_mul, mul_one] at h
  exact (Submodule.Quotient.mk_eq_zero I).mp h

private theorem two_quotient_faithful (H U : Ideal R)
    (hdisj : Disjoint (Module.annihilator R (R ⧸ H)) U) :
    FaithfulSMul R ((R ⧸ H) × (R ⧸ U)) := by
  apply faithful_of_kills_zero
  intro a ha
  have haH : a ∈ Module.annihilator R (R ⧸ H) :=
    Module.mem_annihilator.mpr fun x => congrArg Prod.fst (ha (x, 0))
  have haU : a ∈ Module.annihilator R (R ⧸ U) :=
    Module.mem_annihilator.mpr fun x => congrArg Prod.snd (ha (0, x))
  exact Submodule.disjoint_def.mp hdisj a haH (annihilator_quotient_le U haU)

/-- A kernel with simple quotient in a two-sided semisimple ideal has a core with Noetherian
quotient in that ideal. -/
theorem isNoetherian_quotient_core (hFPF : P_79.left R) (W H : Ideal R)
    [W.IsTwoSided] [IsSemisimpleModule R W] (hHW : H ≤ W)
    [IsSimpleModule R (W ⧸ Submodule.comap W.subtype H)] :
    IsNoetherian R (W ⧸ Submodule.comap W.subtype (Module.annihilator R (R ⧸ H))) := by
  classical
  let C := Module.annihilator R (R ⧸ H)
  let C' := Submodule.comap W.subtype C
  let H' := Submodule.comap W.subtype H
  have hCW := (annihilator_quotient_le H).trans hHW
  obtain ⟨U', hU'⟩ := exists_isCompl C'
  let U : Ideal R := U'.map W.subtype
  have hCU : Disjoint C U := by
    refine Submodule.disjoint_def.mpr fun x hxC ⟨y, hy, hyx⟩ => ?_
    have hyC : y ∈ C' := by
      change (y : R) ∈ C
      rwa [show (y : R) = x from hyx]
    have hz := Submodule.disjoint_def.mp hU'.disjoint y hyC hy
    exact hyx ▸ congrArg Subtype.val hz
  have : FaithfulSMul R ((R ⧸ H) × (R ⧸ U)) := two_quotient_faithful H U hCU
  obtain ⟨n, f, g, xs, ys, hsum⟩ := exists_finite_trace_prod hFPF (R ⧸ H) (R ⧸ U)
  choose r hr using fun i => H.mkQ_surjective (xs i)
  choose s hs using fun i => U.mkQ_surjective (ys i)
  let c : Fin n → R := fun i => f i (H.mkQ 1)
  let d : Fin n → R := fun i => g i (U.mkQ 1)
  have hsum' : ∑ i, (r i * c i + s i * d i) = 1 := by
    rw [← hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hr i, ← hs i, quotient_map_apply H (f i) (r i), quotient_map_apply U (g i) (s i)]
  let q := C'.mkQ
  have hright (b : R) : ∀ w : W, (w : R) * b ∈ W :=
    fun w => Ideal.mul_mem_right b W w.property
  let mul (b : R) : W →ₗ[R] W :=
    LinearMap.codRestrict W ((LinearMap.mulRight R b).comp W.subtype) (hright b)
  let F (i : Fin n) : (W ⧸ H') →ₗ[R] (W ⧸ C') :=
    H'.liftQ (q.comp (mul (c i))) fun w hw => by
      have hz : (w : R) * c i = 0 := quotient_map_kills H (f i) hw
      change q (mul (c i) w) = 0
      rw [show mul (c i) w = 0 from Subtype.ext hz, map_zero]
  have hd_mem (i : Fin n) (w : W) : mul (d i) w ∈ C' := by
    have hw : w ∈ C' ⊔ U' := by rw [hU'.sup_eq_top]; trivial
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hw
    rw [map_add]
    refine C'.add_mem (Ideal.mul_mem_right _ C ha) ?_
    have hu : (b : R) ∈ U := ⟨b, hb, rfl⟩
    have hz : (b : R) * d i = 0 := quotient_map_kills U (g i) hu
    rw [show mul (d i) b = 0 from Subtype.ext hz]
    exact C'.zero_mem
  let G : (Fin n → W ⧸ H') →ₗ[R] (W ⧸ C') :=
    ∑ i, (F i).comp (LinearMap.proj i)
  have hG : Function.Surjective G := by
    intro y
    obtain ⟨w, rfl⟩ := C'.mkQ_surjective y
    refine ⟨fun i => H'.mkQ (mul (r i) w), ?_⟩
    have hw : ∑ i, (mul (c i) (mul (r i) w) + mul (d i) (mul (s i) w)) = w := by
      apply Subtype.ext
      simp only [AddSubmonoidClass.coe_finsetSum, Submodule.coe_add]
      change ∑ i, (((w : R) * r i) * c i + ((w : R) * s i) * d i) = (w : R)
      simpa only [Finset.mul_sum, mul_add, ← mul_assoc, mul_one] using
        congrArg (fun a => (w : R) * a) hsum'
    have heq := congrArg q hw
    simp only [map_sum, map_add] at heq
    have hzero (i : Fin n) : q (mul (d i) (mul (s i) w)) = 0 :=
      (Submodule.Quotient.mk_eq_zero C').mpr (hd_mem i _)
    simp only [hzero, add_zero] at heq
    have hF (i : Fin n) (z : W) : F i (H'.mkQ z) = q (mul (c i) z) := rfl
    simpa only [G, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      hF] using heq
  exact isNoetherian_of_surjective G (LinearMap.range_eq_top.mpr hG)

end DartLean.ZornFPFSimpleInjective
