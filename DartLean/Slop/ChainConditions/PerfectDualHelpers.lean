module

public import DartLean.Slop.ChainConditions.Semiperfect
public import DartLean.Slop.TauCetiBridge.Semiperfect
public import DartLean.Slop.Radicals.TNilpotent
public import DartLean.Slop.Radicals.JacobsonIdempotent
public import DartLean.Slop.QuasiFrobenius.SemiprimaryINDualHelpers
public import DartLean.Slop.QuasiFrobenius.DualHeartHelpers
public import DartLean.Slop.Injectivity.Essential
public import Mathlib.RingTheory.SimpleModule.Basic
public import TauCeti.RingTheory.Idempotents.Semiperfect

@[expose] public section

universe u

namespace DartLean

namespace PerfectDual

variable {R : Type u} [Ring R]

/-! # The radical of a left perfect, left dual ring

The proof takes a left ideal on which the radical powers act nontrivially at every depth.
After taking right translates, every element of the radical kills a sufficiently deep layer.
Left duality then contradicts the existence of a common nonzero image of all layers in the
semisimple quotient of the ring.
-/

private abbrev rightMul (A : Ideal R) (a : R) : Ideal R :=
  Submodule.map (LinearMap.mulRight R a) A

private theorem rightMul_rightMul (A : Ideal R) (a b : R) :
    rightMul (rightMul A a) b = rightMul A (a * b) := by
  unfold rightMul
  rw [← Submodule.map_comp]
  congr 1
  ext
  simp

private theorem mul_rightMul (I A : Ideal R) (a : R) :
    I * rightMul A a = rightMul (I * A) a :=
  (Submodule.map_smul'' I A _).symm

/-- `W = ⋃_{k ≥ 1} r(J^k)`: the elements killed on the left by a finite power of `J`. -/
private def finiteAnnIdeal (J : Ideal R) [J.IsTwoSided] : Ideal R where
  carrier := {w | ∃ k : ℕ, ∀ b ∈ J ^ (k + 1), b * w = 0}
  zero_mem' := ⟨0, fun b _ => mul_zero b⟩
  add_mem' := by
    rintro x y ⟨kx, hx⟩ ⟨ky, hy⟩
    refine ⟨max kx ky, fun b hb => ?_⟩
    have hbx : b ∈ J ^ (kx + 1) :=
      Ideal.pow_le_pow_right (show kx + 1 ≤ max kx ky + 1 by omega) hb
    have hby : b ∈ J ^ (ky + 1) :=
      Ideal.pow_le_pow_right (show ky + 1 ≤ max kx ky + 1 by omega) hb
    rw [mul_add, hx b hbx, hy b hby, add_zero]
  smul_mem' := by
    intro r x ⟨k, hx⟩
    refine ⟨k, fun b hb => ?_⟩
    rw [smul_eq_mul, ← mul_assoc]
    exact hx (b * r) (Ideal.mul_mem_right r (J ^ (k + 1)) hb)

private theorem finiteAnnIdeal_rightClosed {J : Ideal R} [J.IsTwoSided] {w : R}
    (hw : w ∈ finiteAnnIdeal J) (a : R) :
    w * a ∈ finiteAnnIdeal J := by
  obtain ⟨k, hk⟩ := hw
  refine ⟨k, fun b hb => ?_⟩
  rw [← mul_assoc, hk b hb, zero_mul]

private theorem eq_bot_of_mul_eq_self {J N : Ideal R}
    (hT : IsLeftTNilpotent J) (hN : J * N = N) : N = ⊥ := by
  by_contra hN0
  let : Nontrivial N := Submodule.nontrivial_iff_ne_bot.mpr hN0
  apply smul_top_ne_top_of_isLeftTNilpotent hT (M := N)
  refine eq_top_iff.mpr fun x _ => (Submodule.mem_smul_top_iff J N x).mpr ?_
  change (x : R) ∈ J * N
  rw [hN]
  exact x.property

private abbrev Unbounded (J A : Ideal R) := ∀ n : ℕ, J ^ n * A ≠ ⊥

private theorem finiteAnn_unbounded {J : Ideal R} [J.IsTwoSided]
    (hT : IsLeftTNilpotent J) (hD : P_91.left R) (hnil : ¬ IsNilpotent J) :
    Unbounded J (finiteAnnIdeal J) := by
  intro n hz
  have hle : J ^ n ≤ J ^ (n + 1) := by
    intro x hx
    by_contra hx'
    obtain ⟨y, hy, hxy⟩ := DualHeart.exists_mul_ne_zero hD hx'
    exact hxy (show x * y ∈ (⊥ : Ideal R) from hz ▸ Ideal.mul_mem_mul hx
      (show y ∈ finiteAnnIdeal J from ⟨n, hy⟩))
  have heq := le_antisymm hle (Ideal.pow_le_pow_right (I := J) (Nat.le_succ n))
  exact hnil ⟨n, eq_bot_of_mul_eq_self hT (by rw [← Ideal.IsTwoSided.pow_succ, ← heq])⟩

private theorem exists_terminal {J : Ideal R} [J.IsTwoSided]
    (hT : IsLeftTNilpotent J) (hW : Unbounded J (finiteAnnIdeal J)) :
    ∃ B : Ideal R, B ≤ finiteAnnIdeal J ∧ Unbounded J B ∧
      ∀ a ∈ J, ∃ n : ℕ, rightMul (J ^ n * B) a = ⊥ := by
  classical
  by_contra! h
  let W := finiteAnnIdeal J
  let P := {p : R // Unbounded J (rightMul W p)}
  have next (p : P) : ∃ a : J, Unbounded J (rightMul W (p.val * a.val)) := by
    have hle : rightMul W p.val ≤ W := by
      rintro _ ⟨x, hx, rfl⟩
      exact finiteAnnIdeal_rightClosed hx p.val
    obtain ⟨a, ha, hn⟩ := h _ hle p.property
    refine ⟨⟨a, ha⟩, fun n => ?_⟩
    rw [← rightMul_rightMul, mul_rightMul]
    exact hn n
  -- A sequence of extending multipliers would give nonzero products of arbitrary length.
  let p : ℕ → P := Nat.rec
    ⟨1, by simpa [rightMul, show LinearMap.mulRight R (1 : R) = LinearMap.id by ext; simp]
      using hW⟩
    (fun _ x => ⟨x.val * (next x).choose.val, (next x).choose_spec⟩)
  let a (n : ℕ) : R := (next (p n)).choose
  have hp (n : ℕ) : (p n).val = (List.ofFn fun i : Fin n => a i).prod := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change (p n).val * a n = _
      rw [ih, List.ofFn_succ_last, List.prod_append, List.prod_singleton]
  obtain ⟨n, hn⟩ := (isLeftTNilpotent_iff_old.mp hT) a fun i => (next (p i)).choose.property
  have hz : (p (n + 1)).val = 0 := (hp _).trans hn
  have hne := (p (n + 1)).property 0
  apply hne
  simp [hz, rightMul, show LinearMap.mulRight R (0 : R) = 0 by ext; simp,
    Submodule.pow_zero, Ideal.one_eq_top]

private theorem exists_unbounded_local_idempotent_rightMul {J W A : Ideal R} [J.IsTwoSided]
    (hLP : IsLeftPerfectRing R)
    (hWright : ∀ x ∈ W, ∀ a : R, x * a ∈ W)
    (hAW : A ≤ W) (hA : Unbounded J A)
    (hAT : ∀ a ∈ J, ∃ n : ℕ, rightMul (J ^ n * A) a = ⊥) :
    ∃ (f : R), IsLocalIdempotent f ∧
      rightMul A f ≤ W ∧ Unbounded J (rightMul A f) ∧
      (∀ a ∈ J, ∃ n : ℕ,
        rightMul (J ^ n * rightMul A f) a = ⊥) ∧
      (∀ x ∈ rightMul A f, x * f = x) := by
  classical
  have : TauCeti.IsSemiperfectRing R := isSemiperfectRing_iff_tc.mp hLP.isSemiperfectRing
  obtain ⟨n, ε, hcomp, hlocRing⟩ :=
    TauCeti.IsSemiperfectRing.exists_completeOrthogonalIdempotents_isLocalRing_corner (A := R)
  have hsome : ∃ i, Unbounded J (rightMul A (ε i)) := by
    by_contra hno
    have hm (i : Fin n) : ∃ m : ℕ, J ^ m * rightMul A (ε i) = ⊥ := by
      obtain ⟨m, hm⟩ := not_forall.mp (not_exists.mp hno i)
      exact ⟨m, not_not.mp hm⟩
    choose m hm using hm
    let N := Finset.univ.sup m
    apply hA N
    refine le_bot_iff.mp fun x hx => ?_
    have hzero (i : Fin n) : x * ε i = 0 := by
      have hNx : J ^ N * A ≤ J ^ m i * A :=
        Ideal.mul_mono_left (Ideal.pow_le_pow_right (Finset.le_sup (Finset.mem_univ i)))
      have hx' : x * ε i ∈ rightMul (J ^ m i * A) (ε i) := ⟨x, hNx hx, rfl⟩
      rwa [← mul_rightMul, hm i, Submodule.mem_bot] at hx'
    rw [Submodule.mem_bot, ← mul_one x, ← hcomp.complete, Finset.mul_sum]
    simp only [hzero, Finset.sum_const_zero]
  obtain ⟨i, hi⟩ := hsome
  let f := ε i
  have hf : IsLocalIdempotent f := isLocalIdempotent_iff.mpr ⟨hcomp.idem i, hlocRing i⟩
  have hfidem : f * f = f := hf.isIdempotentElem.eq
  refine ⟨f, hf, ?_, hi, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hWright x (hAW hx) f
  · intro a ha
    have hfa : f * a ∈ J := Ideal.mul_mem_left J f ha
    obtain ⟨m, hm⟩ := hAT (f * a) hfa
    refine ⟨m, ?_⟩
    rw [mul_rightMul, rightMul_rightMul, hm]
  · rintro _ ⟨y, _, rfl⟩
    change (y * f) * f = y * f
    rw [mul_assoc, hfidem]

/-- A separated descending chain of nonzero submodules over a semisimple ring admits
a linear map to the ring whose image on every member contains a fixed nonzero element. -/
private theorem exists_common_image {S M : Type u} [Ring S] [IsSemisimpleRing S]
    [AddCommGroup M] [Module S M] (G : ℕ → Submodule S M)
    (hanti : Antitone G) (hinf : (⨅ n, G n) = ⊥) (hne : ∀ n, G n ≠ ⊥) :
    ∃ (φ : M →ₗ[S] S) (z : S), z ≠ 0 ∧ ∀ n, z ∈ (G n).map φ := by
  classical
  -- Split each successive inclusion to obtain independent summands at cofinal depths.
  choose D hD using fun n => exists_isCompl (G (n + 1))
  let C (n : ℕ) := G n ⊓ D n
  have hC (n : ℕ) : C n ⊔ G (n + 1) = G n := by
    dsimp [C]
    rw [sup_comm, inf_comm (G n), ← sup_inf_assoc_of_le _ (hanti (Nat.le_succ n)),
      (hD n).sup_eq_top, top_inf_eq]
  have hdisj (n : ℕ) : Disjoint (C n) (G (n + 1)) :=
    (hD n).disjoint.symm.mono_left inf_le_right
  have hprefix (n : ℕ) : Disjoint ((Finset.range n).sup C) (G n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.range_add_one, Finset.sup_insert, sup_comm]
      exact (hdisj n).disjoint_sup_left_of_disjoint_sup_right (by rwa [hC])
  have hind : iSupIndep C :=
    iSupIndep_nat_of_disjoint_sup_range C fun n => (hprefix n).symm.mono_left inf_le_left
  have hcofinal (n : ℕ) : ∃ m ≥ n, C m ≠ ⊥ := by
    by_contra! h
    have heq (k : ℕ) : G (n + k) = G n := by
      induction k with
      | zero => rfl
      | succ k ih => simpa [Nat.add_assoc, h (n + k) (Nat.le_add_right n k), ih] using hC (n + k)
    apply hne n
    apply le_bot_iff.mp
    rw [← hinf]
    exact le_iInf fun m => (heq m) ▸ hanti (Nat.le_add_left m n)
  have hmaps (n : ℕ) : ∃ f : C n →ₗ[S] S, C n ≠ ⊥ → ∃ x, f x ≠ 0 := by
    by_cases hc : C n = ⊥
    · exact ⟨0, fun h => (h hc).elim⟩
    let : Nontrivial (C n) := Submodule.nontrivial_iff_ne_bot.mpr hc
    obtain ⟨L, hL⟩ := IsSemisimpleModule.exists_simple_submodule S (C n)
    obtain ⟨I, ⟨e⟩⟩ := IsSemisimpleRing.exists_linearEquiv_ideal_of_isSimpleModule S L
    obtain ⟨f, hf⟩ := IsSemisimpleModule.extension_property L.subtype L.injective_subtype
      (I.subtype.comp e.toLinearMap)
    let : Nontrivial L := IsSimpleModule.nontrivial S L
    obtain ⟨x, hx⟩ := exists_ne (0 : L)
    refine ⟨f, fun _ => ⟨x, ?_⟩⟩
    rw [show f x = (e x : S) from LinearMap.congr_fun hf x]
    exact fun h => hx (e.injective (by rw [map_zero]; exact I.injective_subtype h))
  choose f hf using hmaps
  let sum := DirectSum.coeLinearMap C
  let fold := DirectSum.toModule S ℕ S f
  obtain ⟨φ, hφ⟩ := IsSemisimpleModule.extension_property sum
    (show Function.Injective sum from hind.dfinsupp_lsum_injective) fold
  have himg (n : ℕ) : (G n).map φ ≠ ⊥ := by
    obtain ⟨m, hm, hc⟩ := hcofinal n
    obtain ⟨x, hx⟩ := hf m hc
    intro hz
    have hmem : φ (x : M) ∈ (G n).map φ := ⟨x, hanti hm x.property.1, rfl⟩
    have he := LinearMap.congr_fun hφ (DirectSum.lof S ℕ (fun i => C i) m x)
    rw [hz, Submodule.mem_bot] at hmem
    exact hx ((by simpa [sum, fold] using he.symm : f m x = φ (x : M)).trans hmem)
  obtain ⟨n, hn⟩ := IsArtinian.monotone_stabilizes
    (M := S) ⟨fun n => OrderDual.toDual ((G n).map φ), fun _ _ h => Submodule.map_mono (hanti h)⟩
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (himg n)
  refine ⟨φ, z, hz0, fun m => ?_⟩
  have hmax : (G n).map φ = (G (max n m)).map φ := hn _ (le_max_left _ _)
  exact Submodule.map_mono (hanti (le_max_right n m)) (hmax ▸ hz)

private theorem exists_nonzero_torsion {J : Ideal R} [J.IsTwoSided]
    {M : Type u} [AddCommGroup M] [Module R M] {F : Submodule R M} {x : M}
    (hx : x ∈ F) (hx0 : x ≠ 0) (hkill : ∃ k : ℕ, ∀ b ∈ J ^ k, b • x = 0) :
    ∃ y ∈ F, y ≠ 0 ∧ ∀ b ∈ J, b • y = 0 := by
  classical
  have hk : Nat.find hkill ≠ 0 := by
    intro h
    have h1 := Nat.find_spec hkill
    rw [h, Submodule.pow_zero, Ideal.one_eq_top] at h1
    exact hx0 (by simpa using h1 1 Submodule.mem_top)
  obtain ⟨k, hk'⟩ := Nat.exists_eq_succ_of_ne_zero hk
  have hprev : ¬ ∀ b ∈ J ^ k, b • x = 0 :=
    Nat.find_min hkill (by omega)
  push Not at hprev
  obtain ⟨b, hb, hb0⟩ := hprev
  refine ⟨b • x, F.smul_mem b hx, hb0, fun c hc => ?_⟩
  rw [← mul_smul]
  apply Nat.find_spec hkill
  rw [hk', Ideal.IsTwoSided.pow_succ]
  exact Ideal.mul_mem_mul hc hb

private theorem eq_zero_of_local {f b x : R} (hf : IsLocalIdempotent f)
    (hfb : f * b ∉ Ring.jacobson R) (hxf : x * f = x) (hxb : x * b = 0) : x = 0 := by
  obtain ⟨t, ht⟩ := SemiprimaryINDual.exists_mul_eq_right hf hfb
  rw [← hxf, ← ht, ← mul_assoc, ← mul_assoc, hxf, hxb, zero_mul]

theorem isNilpotent_jacobson_of_leftPerfect_of_leftDual
    (hLP : IsLeftPerfectRing R) (hD : P_91.left R) :
    IsNilpotent (Ring.jacobson R) := by
  classical
  let J := Ring.jacobson R
  let : IsSemisimpleRing (R ⧸ J) := hLP.isSemisimpleRing
  change IsNilpotent J
  by_contra hnil
  obtain ⟨B, hBW, hB, hterm⟩ := exists_terminal hLP.isLeftTNilpotent
    (finiteAnn_unbounded hLP.isLeftTNilpotent hD hnil)
  obtain ⟨f, hf, hAW, hA, hstop, hfix⟩ := exists_unbounded_local_idempotent_rightMul
    hLP (fun _ hx => finiteAnnIdeal_rightClosed hx) hBW hB hterm
  let A := rightMul B f
  let U (n : ℕ) : Submodule R A := Submodule.comap A.subtype (J ^ n * A : Ideal R)
  have hU : Antitone U := fun _ _ h =>
    Submodule.comap_mono (Ideal.mul_mono_left (Ideal.pow_le_pow_right h))
  let H := ⨅ n, U n
  let F (n : ℕ) : Submodule R (A ⧸ H) := (U n).map H.mkQ
  have hF : Antitone F := fun _ _ h => Submodule.map_mono (hU h)
  have hFi : (⨅ n, F n) = ⊥ := by
    dsimp [F]
    rw [← Submodule.map_iInf_of_ker_le H.mkQ_surjective (by simp [H]),
      Submodule.mkQ_map_self]
  have hFn (n : ℕ) : F n ≠ ⊥ := by
    intro hz
    have hle : U n ≤ U (n + 1) := by
      have hh : U n ≤ H := by
        simpa only [Submodule.comap_bot, Submodule.ker_mkQ] using
          (Submodule.map_le_iff_le_comap.mp (le_of_eq hz : F n ≤ ⊥))
      exact hh.trans (iInf_le U _)
    have hpow : J ^ n * A ≤ J ^ (n + 1) * A := fun x hx =>
      hle (show (⟨x, Ideal.mul_le_right hx⟩ : A) ∈ U n from hx)
    apply hA n
    apply eq_bot_of_mul_eq_self hLP.isLeftTNilpotent
    rw [← Ideal.mul_assoc, ← Ideal.IsTwoSided.pow_succ]
    exact le_antisymm (Ideal.mul_mono_left (Ideal.pow_le_pow_right (Nat.le_succ n))) hpow
  -- Work over the semisimple quotient on the part of each layer killed by J.
  let K : Submodule R (A ⧸ H) :=
    { carrier := {x | ∀ b ∈ J, b • x = 0}
      zero_mem' := fun b _ => smul_zero b
      add_mem' := fun hx hy b hb => by rw [smul_add, hx b hb, hy b hb, add_zero]
      smul_mem' := fun r {_} hx b hb => by rw [← mul_smul, hx _ (Ideal.mul_mem_right r J hb)] }
  let ht : Module.IsTorsionBySet R K (J : Set R) :=
    fun x b => Subtype.ext (x.property b b.property)
  let := ht.module
  let G₀ (n : ℕ) := (F n).comap K.subtype
  let e := Submodule.orderIsoMapComapOfBijective ht.semilinearMap Function.bijective_id
  let G (n : ℕ) := e (G₀ n)
  have hGmem (n : ℕ) (x : K) : x ∈ G n ↔ (x : A ⧸ H) ∈ F n := by
    change (∃ y : K, (y : A ⧸ H) ∈ F n ∧ y = x) ↔ _
    simp
  have hGne (n : ℕ) : G n ≠ ⊥ := by
    obtain ⟨_, ⟨a, ha, rfl⟩, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hFn n)
    obtain ⟨k, hk⟩ := hAW a.property
    obtain ⟨y, hy, hy0, hkill⟩ := exists_nonzero_torsion
      (show H.mkQ a ∈ F n from ⟨a, ha, rfl⟩) ha0
      ⟨k + 1, fun b hb => by rw [← map_smul, show b • a = 0 from Subtype.ext (hk b hb), map_zero]⟩
    let yK : K := ⟨y, hkill⟩
    exact fun he => hy0 (congrArg Subtype.val (show yK ∈ (⊥ : Submodule (R ⧸ J) K) from
      he ▸ (hGmem n yK).mpr hy))
  have hGi : (⨅ n, G n) = ⊥ := by
    apply le_bot_iff.mp
    intro x hx
    have hxF := (Submodule.mem_iInf _).mpr fun n => (hGmem n x).mp (iInf_le G n hx)
    rw [hFi, Submodule.mem_bot] at hxF
    exact Subtype.ext hxF
  obtain ⟨φ, z, hz, hφ⟩ := exists_common_image G
    (fun _ _ h => e.monotone (Submodule.comap_mono (hF h))) hGi hGne
  -- Pull the kernel back to a left ideal so that left duality can separate it from a lift of z.
  let L : Submodule R A := K.comap H.mkQ
  let ψ : L →ₗ[R] R ⧸ J :=
    (φ.restrictScalars R).comp ((H.mkQ.comp L.subtype).codRestrict K fun x => x.property)
  let incl : L →ₗ[R] R := A.subtype.comp L.subtype
  have incl_fixed (v : L) : incl v * f = incl v := hfix _ v.val.property
  let I : Ideal R := (LinearMap.ker ψ).map incl
  have hlift (n : ℕ) : ∃ v : L, (incl v) ∈ J ^ n * A ∧ ψ v = z := by
    obtain ⟨y, hy, hyz⟩ := hφ n
    obtain ⟨a, ha, haq⟩ := (hGmem n y).mp hy
    refine ⟨⟨a, show H.mkQ a ∈ K from haq ▸ y.property⟩, ha, ?_⟩
    exact (congrArg φ (Subtype.ext haq)).trans hyz
  obtain ⟨v, _, hv⟩ := hlift 0
  have hinj : Function.Injective incl := A.injective_subtype.comp L.injective_subtype
  have hvI : incl v ∉ I := by
    rintro ⟨u, hu, huv⟩
    exact hz (hv.symm.trans ((hinj huv) ▸ hu))
  obtain ⟨b, hb, hvb⟩ := DualHeart.exists_mul_ne_zero hD hvI
  have hsame (w : L) (hw : ψ w = z) : incl w * b = incl v * b := by
    have hker : w - v ∈ LinearMap.ker ψ := by simp [hw, hv]
    have hkill := hb _ (show incl (w - v) ∈ I from ⟨_, hker, rfl⟩)
    rw [map_sub, sub_mul, sub_eq_zero] at hkill
    exact hkill
  have hfb : f * b ∈ J := by
    by_contra hfb
    have hvdeep (n : ℕ) : (v : A) ∈ U n := by
      obtain ⟨w, hw, hwz⟩ := hlift n
      have heq : incl w = incl v := by
        apply sub_eq_zero.mp
        apply eq_zero_of_local hf hfb
        · rw [sub_mul, incl_fixed, incl_fixed]
        · rw [sub_mul, hsame w hwz, sub_self]
      exact hinj heq ▸ hw
    have hvH : (v : A) ∈ H := (Submodule.mem_iInf _).mpr hvdeep
    have hv0 : H.mkQ (v : A) = 0 := (Submodule.Quotient.mk_eq_zero H).mpr hvH
    exact hz (hv.symm.trans (show φ (⟨H.mkQ (v : A), v.property⟩ : K) = 0 from
      by rw [show (⟨H.mkQ (v : A), v.property⟩ : K) = 0 from Subtype.ext hv0, map_zero]))
  obtain ⟨n, hn⟩ := hstop (f * b) hfb
  obtain ⟨w, hw, hwz⟩ := hlift n
  have hw0 : incl w * (f * b) = 0 :=
    show incl w * (f * b) ∈ (⊥ : Ideal R) from hn ▸ ⟨_, hw, rfl⟩
  rw [← mul_assoc, incl_fixed, hsame w hwz] at hw0
  exact hvb hw0

end PerfectDual

end DartLean
