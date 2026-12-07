module

public import DartLean.Slop.RingTheorems.T_101639
public import DartLean.Slop.Radicals.JacobsonIdempotent
public import DartLean.Slop.QuasiFrobenius.BezoutCogeneratorSplitPairs
public import DartLean.Slop.QuasiFrobenius.MininjectiveKasch
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.RingTheory.SimpleRing.Matrix
public import DartLean.Slop.RingTheorems.T_100929
public import TauCeti.RingTheory.Idempotents.Projective
public import DartLean.Slop.Injectivity.AbelianCSMinimalFactor
public import DartLean.Slop.Injectivity.SPRRegularSelfInjective
public import DartLean.Slop.NewMetaProperties.MP_100001
public import DartLean.Slop.RingTheorems.T_100808
public import DartLean.Slop.RingTheorems.T_100836
public import DartLean.Slop.RingTheorems.T_100871
public import DartLean.Slop.RingTheorems.T_100568
public import DartLean.Slop.RingTheorems.T_593
public import DartLean.Slop.RingTheorems.T_85
public import DartLean.Slop.RingTheorems.T_88
public import DartLean.Slop.RingTheorems.T_90
public import DartLean.Slop.Modules.ProjectiveCover
public import DartLean.Slop.ChainConditions.BezoutNilSupports

@[expose] public section

/-! # Bézout symmetry in one-sided cogenerator rings

The idempotents of injective hulls of simple modules vanish in the quotient by
the semiprimitive socle. The Bézout property gives enough split defects in
that quotient to build two orthogonal copies of its regular module. The finite
semisimple errors are repaired after removing finite isotypic blocks.
The semisimple factor lifts centrally using the essential simple parts of its
projective covers. Each resulting factor is Bézout on the opposite side.
No published source is known for this implication.
-/

section

/-! ## Lifting and splitting finite blocks of Bézout cogenerators -/

namespace DartLean.BezoutCogenerator

universe u

variable {R : Type u} [Ring R]

/-- The left Bézout condition kills the cross corner from a lift of a directly finite block
to the complementary idempotent. -/
theorem eq_zero_of_block_mul_of_mul_compl [IsBezout R] {B C : Type u} [Ring B] [Ring C]
    [IsDedekindFiniteMonoid B] (φ : R ⧸ Ring.jacobson R ≃+* B × C)
    {e : R} (he : IsIdempotentElem e)
    (hφ : φ (Ideal.Quotient.mk (Ring.jacobson R) e) = (1, 0))
    {x : R} (hex : e * x = x) (hxe : x * e = 0) : x = 0 := by
  let ψ := φ.toRingHom.comp (Ideal.Quotient.mk (Ring.jacobson R))
  let p := (RingHom.fst B C).comp ψ
  have hp : p e = 1 := congrArg Prod.fst hφ
  obtain ⟨z, a, b, u, v, ha, hb, hz⟩ := DartLean.BezoutNilSupports.exists_left_gcd (inferInstance) e x
  have hze : z * e = u * e := by
    rw [hz, add_mul, mul_assoc u, mul_assoc v, he.eq, hxe, mul_zero, add_zero]
  have hau : a * (u * e) = e := by rw [← hze, ← mul_assoc, ← ha, he.eq]
  have hbu : b * (u * e) = 0 := by rw [← hze, ← mul_assoc, ← hb, hxe]
  have hpa : p a * p u = 1 := by
    simpa only [map_mul, hp, mul_one] using congrArg p hau
  have hpb : p b * p u = 0 := by
    simpa only [map_mul, hp, mul_one, map_zero] using congrArg p hbu
  have hb0 : p b = 0 := by
    rw [← mul_one (p b), ← IsDedekindFiniteMonoid.mul_eq_one_symm hpa,
      ← mul_assoc, hpb, zero_mul]
  have hbx : b * (v * x) = x := by
    have hh := congrArg (b * ·) hz
    rw [mul_add, hbu, zero_add, ← hb] at hh
    exact hh.symm
  let r := e * b * v * e
  have hrJ : r ∈ Ring.jacobson R := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply φ.injective
    change ψ (e * b * v * e) = φ 0
    rw [map_mul, map_mul, map_mul, map_zero]
    apply Prod.ext
    · change p e * p b * p v * p e = 0
      rw [hb0, mul_zero, zero_mul, zero_mul]
    · have hq : (ψ e).2 = 0 := congrArg Prod.snd hφ
      simp only [Prod.snd_mul, Prod.snd_zero, hq, zero_mul]
  have hfix : r * x = x := by
    calc r * x = e * (b * (v * (e * x))) := by dsimp [r]; noncomm_ring
      _ = x := by rw [hex, hbx, hex]
  have hz0 : (1 - r) * x = 0 := by rw [sub_mul, one_mul, hfix, sub_self]
  have hu : IsUnit (1 - r) := by
    have h := (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hrJ) (-1)
    simpa [sub_eq_add_neg] using h
  exact hu.mul_right_eq_zero.mp hz0

/-- The complementary cross corner vanishes if each component of the lifted row has
an essential submodule fixed by the block identity. -/
theorem commute_of_eq_zero_cross_of_essential_components {ι : Type*}
    {M : ι → Type u} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    {e : R} (he : IsIdempotentElem e)
    (hcross : ∀ x : R, e * x = x → x * e = 0 → x = 0)
    (j : (∀ i, M i) →ₗ[R] R) (k : R →ₗ[R] (∀ i, M i))
    (hjk : ∀ x : R, j (k x) = x * e)
    (E : ∀ i, Submodule R (M i))
    (hE : ∀ i (x : M i), x ≠ 0 → ∃ r : R, r • x ≠ 0 ∧ r • x ∈ E i)
    (hfix : ∀ i (x : M i), x ∈ E i → e • x = x) (r : R) : Commute e r := by
  have hleft (a : R) : e * a * (1 - e) = 0 := by
    apply hcross
    · calc e * (e * a * (1 - e)) = (e * e) * a * (1 - e) := by noncomm_ring
        _ = _ := by rw [he.eq]
    · have h : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he.eq, sub_self]
      rw [mul_assoc, h, mul_zero]
  let x := (1 - e) * r * e
  have hxe : x * e = x := by rw [mul_assoc, he.eq]
  have hkill (a : R) : e * (a * x) = 0 := by
    calc e * (a * x) = (e * a * (1 - e)) * r * e := by dsimp [x]; noncomm_ring
      _ = 0 := by rw [hleft, zero_mul, zero_mul]
  have hkx : k x = 0 := by
    funext i
    by_contra hn
    obtain ⟨a, ha, haE⟩ := hE i (k x i) hn
    have hh := congrArg (fun z : R => k z i) (hkill a)
    change k (e * (a * x)) i = k 0 i at hh
    change k (e • (a • x)) i = k 0 i at hh
    rw [map_smul, map_smul, map_zero] at hh
    change e • (a • k x i) = 0 at hh
    exact ha ((hfix i _ haE).symm.trans hh)
  have hx : x = 0 := by rw [← hxe, ← hjk, hkx, map_zero]
  change e * r = r * e
  calc e * r = e * r * e + e * r * (1 - e) := by noncomm_ring
    _ = e * r * e := by rw [hleft, add_zero]
    _ = e * r * e + x := by rw [hx, add_zero]
    _ = r * e := by dsimp [x]; noncomm_ring

end DartLean.BezoutCogenerator

end

section

/-! ## A hosting row over a simple Artinian block

The defect calculation excludes a hosting idempotent whose image in the relevant block is
zero. Its radical-quotient row is minimal, so the projection onto that block identifies it
with a minimal left ideal of the block. The entire hosting row thus covers the selected
simple module with kernel its radical multiple.
-/

namespace DartLean.BezoutCogenerator

open CogenSemilocal

universe u

variable {R D V : Type u} [Ring R] [Ring D] [AddCommGroup V]

private theorem isAtom_image_span_of_surjective {A D : Type u} [Ring A] [Ring D]
    (ρ : A →+* D) (hρ : Function.Surjective ρ) {z : A}
    (hz : IsAtom (Ideal.span {z} : Ideal A)) (hρz : ρ z ≠ 0) :
    IsAtom (Ideal.span {ρ z} : Ideal D) := by
  refine MinInjKasch.isAtom_span_of_forall hρz fun a ha => ?_
  obtain ⟨a, rfl⟩ := hρ a
  have haz : a * z ≠ 0 := fun h => ha (by rw [← map_mul, h, map_zero])
  have hmem : a * z ∈ Ideal.span {z} := Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (MinInjKasch.mem_span_of_isAtom hz hmem haz)
  exact ⟨ρ c, by simpa only [map_mul] using congrArg ρ hc⟩

theorem exists_host_cover [IsBezout R] [IsSimpleRing D] [IsSemisimpleRing D]
    [Module D V] [IsSimpleModule D V] (hcog : P_102.{u}.left R)
    (ρ : (R ⧸ Ring.jacobson R) →+* D) (hρ : Function.Surjective ρ) :
    let π := ρ.comp (Ideal.Quotient.mk (Ring.jacobson R))
    let : Module R V := Module.compHom V π
    ∃ (M : Ideal D) (I : Ideal R) (f w : R) (p : I →ₗ[R] V),
      HullData (M.comap π) I f w ∧ M.IsMaximal ∧ Function.Surjective p ∧
        p.ker = Ring.jacobson R • ⊤ := by
  classical
  intro π
  let : Module R V := Module.compHom V π
  have hπ : Function.Surjective π := hρ.comp Ideal.Quotient.mk_surjective
  let κ := Ideal.Quotient.mk (Ring.jacobson R)
  have := IsSimpleModule.nontrivial D V
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let M : Ideal D := (LinearMap.toSpanSingleton D V v).ker
  have : M.IsMaximal := IsSimpleModule.ker_toSpanSingleton_isMaximal D hv
  have hm : (M.comap π).IsMaximal := Ideal.comap_isMaximal_of_surjective _ hπ
  obtain ⟨I, f, w, hD⟩ := exists_hullData hcog hm
  have hloc := localIdempotent_of_hull hD hm
  have hf : π f ≠ 0 := by
    intro hz
    obtain ⟨a, b, c, hab, hd⟩ := defect_of_hull π hm hD hz
    have : IsNoetherianRing D := inferInstance
    exact hd (by rw [mul_eq_one_comm.mp hab, sub_self, zero_mul]; exact M.zero_mem)
  have hfAtom : IsAtom (Ideal.span {π f} : Ideal D) :=
    isAtom_image_span_of_surjective ρ hρ hloc.isAtom_span_quotient hf
  let L : Ideal D := Ideal.span {π f}
  have : IsSimpleModule D L := isSimpleModule_iff_isAtom.mpr hfAtom
  obtain ⟨e⟩ := IsSimpleRing.nonempty_linearEquiv_of_isSimpleModule D L V
  let p : I →ₗ[R] V :=
    { toFun := fun x => e ⟨π x.val, by
        have hx : x.val ∈ Ideal.span {f} := Ideal.mem_span_singleton'.mpr ⟨x.val, hD.mul_f x.val x.property⟩
        obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hx
        rw [← hc, map_mul]
        exact L.mul_mem_left _ (Ideal.mem_span_singleton_self _)⟩
      map_add' := fun x y => by
        rw [← map_add]
        congr 1
        exact Subtype.ext (map_add π _ _)
      map_smul' := fun r x => by
        change e _ = π r • e _
        rw [← map_smul]
        congr 1
        exact Subtype.ext (map_mul π _ _) }
  have hsurj : Function.Surjective p := by
    intro y
    obtain ⟨z, rfl⟩ := e.surjective y
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp z.property
    obtain ⟨r, rfl⟩ := hπ d
    refine ⟨⟨r * f, I.smul_mem r hD.f_mem⟩, ?_⟩
    change e _ = e z
    congr 1
    exact Subtype.ext ((map_mul π _ _).trans hd)
  have hker : p.ker = Ring.jacobson R • ⊤ := by
    apply le_antisymm
    · intro x hx
      have hxπ : π x.val = 0 := by
        change e _ = 0 at hx
        exact congrArg Subtype.val (e.injective (hx.trans (map_zero e).symm))
      have hxJ : x.val ∈ Ring.jacobson R := by
        by_contra hxJ
        have hxκ : κ x.val ≠ 0 := fun h => hxJ (Ideal.Quotient.eq_zero_iff_mem.mp h)
        have hmem : κ x.val ∈ Ideal.span {κ f} := by
          rw [← hD.mul_f x.val x.property, map_mul]
          exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
        obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp
          (MinInjKasch.mem_span_of_isAtom hloc.isAtom_span_quotient hmem hxκ)
        apply hf
        change ρ (κ f) = 0
        rw [← hc, map_mul, show ρ (κ x.val) = 0 from hxπ, mul_zero]
      have h := Submodule.smul_mem_smul hxJ (Submodule.mem_top (x := (⟨f, hD.f_mem⟩ : I)))
      exact (show x.val • (⟨f, hD.f_mem⟩ : I) = x from Subtype.ext (hD.mul_f _ x.property)) ▸ h
    · refine Submodule.smul_le.mpr fun r hr x _ => ?_
      change p (r • x) = 0
      rw [map_smul]
      change π r • p x = 0
      have hz : π r = 0 := by
        change ρ (κ r) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr, map_zero]
      rw [hz, zero_smul]
  exact ⟨M, I, f, w, p, hD, inferInstance, hsurj, hker⟩

end DartLean.BezoutCogenerator

end

section

namespace DartLean.BezoutCogenerator

universe u

variable {R : Type u} [Ring R]

private theorem ker_pi_cover {ι : Type*} [Finite ι]
    {M V : ι → Type u} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)] (p : ∀ i, M i →ₗ[R] V i)
    (hp : ∀ i, (p i).ker = Ring.jacobson R • ⊤) :
    (LinearMap.pi fun i => (p i).comp (LinearMap.proj i)).ker = Ring.jacobson R • ⊤ := by
  classical
  let := Fintype.ofFinite ι
  apply le_antisymm
  · intro x hx
    have hxi (i : ι) : x i ∈ Ring.jacobson R • (⊤ : Submodule R (M i)) := by
      rw [← hp]
      exact congrFun (LinearMap.mem_ker.mp hx) i
    rw [← Finset.univ_sum_single x]
    refine Submodule.sum_mem _ fun i _ => ?_
    have h := Submodule.mem_map_of_mem (f := LinearMap.single R M i) (hxi i)
    rw [Submodule.map_smul''] at h
    have hle : Ring.jacobson R • (⊤ : Submodule R (M i)).map (LinearMap.single R M i)
        ≤ Ring.jacobson R • (⊤ : Submodule R (∀ i, M i)) :=
      Submodule.smul_le.mpr fun r hr y _ =>
        Submodule.smul_mem_smul hr (Submodule.mem_top (x := y))
    exact hle h
  · refine Submodule.smul_le.mpr fun r hr x _ => ?_
    apply LinearMap.mem_ker.mpr
    funext i
    change p i (r • x i) = 0
    exact LinearMap.mem_ker.mp ((hp i).symm ▸
      Submodule.smul_mem_smul hr (Submodule.mem_top (x := x i)))

theorem exists_central_lift_of_cover [IsBezout R] {B C : Type u} [Ring B] [Ring C]
    [IsDedekindFiniteMonoid B] (φ : R ⧸ Ring.jacobson R ≃+* B × C)
    {ι : Type*} [Finite ι] {M : ι → Type u} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    [∀ i, Module.Projective R (M i)] [∀ i, Module.Finite R (M i)]
    (E : ∀ i, Submodule R (M i))
    (hE : ∀ i (x : M i), x ≠ 0 → ∃ r : R, r • x ≠ 0 ∧ r • x ∈ E i)
    (hfix : ∀ r : R, (φ (Ideal.Quotient.mk (Ring.jacobson R) r)).1 = 1 →
      ∀ i (x : M i), x ∈ E i → r • x = x) :
    let ψ := φ.toRingHom.comp (Ideal.Quotient.mk (Ring.jacobson R))
    let : Module R B := Module.compHom B ((RingHom.fst B C).comp ψ)
    ∀ (p : (∀ i, M i) →ₗ[R] B), Function.Surjective p →
      p.ker = Ring.jacobson R • ⊤ →
      ∃ e : R, IsIdempotentElem e ∧ (∀ r : R, Commute e r) ∧ ψ e = (1, 0) := by
  intro ψ instB
  let : Module R B := Module.compHom B ((RingHom.fst B C).comp ψ)
  let : Module R (B × C) := Module.compHom (B × C) ψ
  intro p hp hker
  let π := Module.compHom.toLinearMap ψ
  let i : B →ₗ[R] B × C :=
    { toFun := fun x => (x, 0)
      map_add' := fun x y => Prod.ext rfl (zero_add _).symm
      map_smul' := fun r x => Prod.ext rfl (mul_zero _).symm }
  let q : B × C →ₗ[R] B :=
    { toFun := Prod.fst
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨j, k, hkj, hj, hk⟩ := exists_split_lift_of_projective π
    (φ.surjective.comp Ideal.Quotient.mk_surjective) p hp hker i q (by ext; rfl)
  let e := j (k 1)
  have heq (r : R) : j (k r) = r * e := by
    simpa [e, smul_eq_mul] using (j.comp k).map_smul r (1 : R)
  have he : IsIdempotentElem e := by
    calc e * e = j (k e) := (heq e).symm
      _ = e := congrArg j (DFunLike.congr_fun hkj (k 1))
  have hψ : ψ e = (1, 0) := by
    change π (j (k 1)) = (1, 0)
    rw [show π (j (k 1)) = i (p (k 1)) from DFunLike.congr_fun hj _,
      show p (k 1) = q (π 1) from DFunLike.congr_fun hk _]
    change ((ψ 1).1, 0) = (1, 0)
    rw [map_one]
    rfl
  exact ⟨e, he, commute_of_eq_zero_cross_of_essential_components he
    (fun x => eq_zero_of_block_mul_of_mul_compl φ he hψ) j k heq E hE
      (hfix e (congrArg Prod.fst hψ)), hψ⟩

private theorem isSimpleModule_matrix_column {K : Type u} [DivisionRing K] {n : ℕ}
    (j : Fin n) : IsSimpleModule (Matrix (Fin n) (Fin n) K)
      (Ideal.span {Matrix.single j j (1 : K)} : Ideal (Matrix (Fin n) (Fin n) K)) := by
  let : Nonempty (Fin n) := ⟨j⟩
  let T := Matrix (Fin n) (Fin n) K
  let e : T := Matrix.single j j 1
  apply isSimpleModule_iff_isAtom.mpr
  refine SemiprimeSimpleSocle.isAtom_span_singleton_of_corner' (fun x =>
    eq_zero_of_forall_mul_mul_eq_zero (IsSemisimpleRing.jacobson_eq_bot T) (x := x)) ?_ ?_ ?_
  · change e * e = e
    exact (Matrix.single_mul_single_same _ j j j (1 : K)).trans (by rw [one_mul])
  · intro h
    have hh := congrFun (congrFun h j) j
    exact one_ne_zero (show (1 : K) = 0 from (Matrix.single_apply_same _ _ _).symm.trans hh)
  · intro a ha
    have key (b : T) : e * b * e = Matrix.single j j (b j j) := by
      exact (Matrix.single_mul_mul_single j j j j (1 : K) b 1).trans
        (by rw [one_mul, mul_one])
    have hn : a j j ≠ 0 := by
      intro h
      exact ha (by rw [key, h, Matrix.single_zero])
    refine ⟨Matrix.single j j (a j j)⁻¹, ?_⟩
    rw [key, key, Matrix.single_apply_same, Matrix.single_mul_single_same, inv_mul_cancel₀ hn]

/-- A semisimple direct factor of the radical quotient lifts to a central idempotent. -/
theorem exists_central_block [IsBezout R] {B C : Type u} [Ring B] [Ring C]
    [IsSemisimpleRing B] (hcog : P_102.{u}.left R)
    (φ : R ⧸ Ring.jacobson R ≃+* B × C) :
    ∃ e : R, IsIdempotentElem e ∧ (∀ r : R, Commute e r) ∧
      φ (Ideal.Quotient.mk (Ring.jacobson R) e) = (1, 0) := by
  classical
  obtain ⟨n, D, d, _, _, ⟨δ⟩⟩ := IsSemisimpleRing.exists_ringEquiv_pi_matrix_divisionRing B
  let T (i : Fin n) := Matrix (Fin (d i)) (Fin (d i)) (D i)
  let A := ∀ i, T i
  let ψ : R ⧸ Ring.jacobson R ≃+* A × C := φ.trans (δ.prodCongr (RingEquiv.refl C))
  let κ := Ideal.Quotient.mk (Ring.jacobson R)
  let π := (RingHom.fst A C).comp (ψ.toRingHom.comp κ)
  let : Module R A := Module.compHom A π
  let ρ (i : Fin n) : (R ⧸ Ring.jacobson R) →+* T i :=
    (Pi.evalRingHom T i).comp ((RingHom.fst A C).comp ψ.toRingHom)
  have hρ (i : Fin n) : Function.Surjective (ρ i) :=
    (Function.surjective_eval i).comp (Prod.fst_surjective.comp ψ.surjective)
  let ι := Σ i : Fin n, Fin (d i)
  let f (k : ι) : T k.1 := Matrix.single k.2 k.2 1
  let V (k : ι) : Ideal (T k.1) := Ideal.span {f k}
  let : ∀ k : ι, Module R (V k) := fun k => Module.compHom _ ((ρ k.1).comp κ)
  have hosts (k : ι) := by
    let : Nonempty (Fin (d k.1)) := ⟨k.2⟩
    let : IsSimpleModule (T k.1) (V k) := isSimpleModule_matrix_column k.2
    exact exists_host_cover (D := T k.1) (V := V k) hcog (ρ k.1) (hρ k.1)
  choose N I a w p hD _ hp hk using hosts
  have ha (k : ι) : IsIdempotentElem (a k) := (hD k).mul_f _ (hD k).f_mem
  have hI (k : ι) : I k = Ideal.span {a k} := by
    exact le_antisymm (fun x hx => Ideal.mem_span_singleton'.mpr ⟨x, (hD k).mul_f x hx⟩)
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (hD k).f_mem))
  let : ∀ k : ι, Module.Projective R (I k) := fun k => (hI k).symm ▸ (ha k).projective_span_singleton
  let : ∀ k : ι, Module.Finite R (I k) := fun k => (hI k).symm ▸
    Module.Finite.span_of_finite R (Set.finite_singleton (a k))
  let q : (∀ k : ι, I k) →ₗ[R] (∀ k : ι, V k) :=
    LinearMap.pi fun k => (p k).comp (LinearMap.proj k)
  have hq : Function.Surjective q := by
    intro x
    choose y hy using fun k => hp k (x k)
    exact ⟨y, funext hy⟩
  let col : A →ₗ[R] (∀ k : ι, V k) :=
    { toFun := fun x k => ⟨x k.1 * f k, Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)⟩
      map_add' := fun x y => funext fun k => Subtype.ext (add_mul (x k.1) (y k.1) (f k))
      map_smul' := fun r x => funext fun k => Subtype.ext (mul_assoc ((π r) k.1) _ _) }
  have col_spec (x : ∀ k : ι, V k) (k : ι) : (x k).val * f k = (x k).val := by
    obtain ⟨m, hm⟩ := Ideal.mem_span_singleton'.mp (x k).property
    rw [← hm, mul_assoc]
    congr 1
    exact (Matrix.single_mul_single_same _ k.2 k.2 k.2 (1 : D k.1)).trans
      (by rw [one_mul])
  have hcol : Function.Bijective col := by
    constructor
    · intro x y h
      funext i l j
      have hh := congrArg (fun z : ∀ k : ι, V k => (z ⟨i, j⟩).val l j) h
      change (x i * Matrix.single j j 1 : T i) l j = (y i * Matrix.single j j 1 : T i) l j at hh
      have hxy (z : T i) : (z * Matrix.single j j 1 : T i) l j = z l j := by
        exact (Matrix.mul_single_apply_same (1 : D i) j j l z).trans (mul_one _)
      exact (hxy (x i)).symm.trans (hh.trans (hxy (y i)))
    · intro x
      refine ⟨fun i l j => (x ⟨i, j⟩).val l j, ?_⟩
      funext k
      obtain ⟨i, j⟩ := k
      apply Subtype.ext
      ext l m
      let z : T i := fun l m => (x ⟨i, m⟩).val l m
      change (z * Matrix.single j j 1 : T i) l m = (x ⟨i, j⟩).val l m
      by_cases hj : m = j
      · subst m
        exact (Matrix.mul_single_apply_same (1 : D i) j j l z).trans (mul_one _)
      · have hz (y : T i) : (y * Matrix.single j j 1 : T i) l m = 0 :=
          Matrix.mul_single_apply_of_ne (1 : D i) j j l m hj y
        have hh := congrArg (fun mtx : T i => mtx l m) (col_spec x ⟨i, j⟩)
        exact (hz z).trans ((hz (x ⟨i, j⟩).val).symm.trans hh)
  let eqv := LinearEquiv.ofBijective col hcol
  let P := eqv.symm.toLinearMap.comp q
  have hP : P.ker = Ring.jacobson R • ⊤ := by
    rw [← ker_pi_cover p hk]
    ext x
    change eqv.symm (q x) = 0 ↔ q x = 0
    rw [← map_zero eqv.symm, eqv.symm.injective.eq_iff]
  let E (k : ι) : Submodule R (I k) := R ∙ (⟨w k, (hD k).u_mem⟩ : I k)
  have hE (k : ι) (x : I k) (hx : x ≠ 0) :
      ∃ r : R, r • x ≠ 0 ∧ r • x ∈ E k := by
    obtain ⟨r, s, hr, hrs⟩ := (hD k).ess x.val x.property
      (fun h => hx (Subtype.ext h))
    exact ⟨r, fun h => hr (congrArg Subtype.val h),
      Submodule.mem_span_singleton.mpr ⟨s, Subtype.ext hrs.symm⟩⟩
  have hfix (r : R) (hr : (ψ (κ r)).1 = 1) (k : ι) (x : I k) (hx : x ∈ E k) : r • x = x := by
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hx
    have hz : ((ρ k.1).comp κ) ((r - 1) * s) = 0 := by
      have hr' : ((ρ k.1).comp κ) r = 1 := congrFun hr k.1
      rw [map_mul, map_sub, map_one, hr', sub_self, zero_mul]
    have hann := (hD k).ann ((r - 1) * s) |>.mpr
      (show ((ρ k.1).comp κ) ((r - 1) * s) ∈ N k from hz.symm ▸ (N k).zero_mem)
    apply Subtype.ext
    have hxs : s * w k = x.val := congrArg Subtype.val hs
    change r * x.val = x.val
    rw [mul_assoc, hxs] at hann
    rw [sub_mul, one_mul] at hann
    exact sub_eq_zero.mp hann
  let : IsDedekindFiniteMonoid B := by
    let : IsNoetherianRing B := inferInstance
    infer_instance
  let : IsDedekindFiniteMonoid A := (MulEquivClass.isDedekindFiniteMonoid_iff δ).mp inferInstance
  obtain ⟨e, he, hc, heq⟩ := exists_central_lift_of_cover ψ E hE hfix P
    (eqv.symm.surjective.comp hq) hP
  refine ⟨e, he, hc, ?_⟩
  apply (δ.prodCongr (RingEquiv.refl C)).injective
  change ψ (κ e) = (δ 1, 0)
  rw [map_one]
  exact heq

end DartLean.BezoutCogenerator

end

section

namespace DartLean.BezoutCogenerator

universe u

variable {R B C : Type u} [Ring R] [Ring B] [Ring C]

private def fstCornerEquiv {z : B × C} (hz : IsIdempotentElem z) (h : z = (1, 0)) :
    hz.Corner ≃+* B := by
  subst z
  exact
    { toFun := fun x => x.val.1
      invFun := fun x => ⟨(x, 0), (Subsemigroup.mem_corner_iff hz).mpr
        ⟨Prod.ext (one_mul _) (zero_mul _), Prod.ext (mul_one _) (mul_zero _)⟩⟩
      left_inv := fun x => Subtype.ext (Prod.ext rfl (by
        have hx := congrArg Prod.snd (hz.mul_corner_val x)
        exact (zero_mul _).symm.trans hx))
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }

/-- Once the block identity lifts centrally, each corner has the requisite Bézout property. -/
theorem isBezout_op_of_central_block [IsBezout R] [IsSemisimpleRing B]
    (hcog : P_102.{u}.left R) (φ : (R ⧸ Ring.jacobson R) ≃+* B × C) (hC : HasSplitPair C)
    {e : R} (he : IsIdempotentElem e) (hc : ∀ a : R, e * a = a * e)
    (hφ : φ (Ideal.Quotient.mk (Ring.jacobson R) e) = (1, 0)) : IsBezout Rᵐᵒᵖ := by
  let π := Ideal.Quotient.mk (Ring.jacobson R)
  have hec : IsIdempotentElem (1 - e) := he.one_sub
  have hc' : e ∈ Set.center R := Semigroup.mem_center_iff.mpr fun a => (hc a).symm
  let ε := he.map π
  let β := he.cornerQuotientJacobsonEquiv.trans
    ((ε.cornerEquiv φ).trans (fstCornerEquiv (ε.map φ) hφ))
  let swap : (R ⧸ Ring.jacobson R) ≃+* C × B := φ.trans (RingEquiv.prodComm (R := B) (S := C))
  have hswap : swap (π (1 - e)) = (1, 0) := by
    change Prod.swap (φ (π (1 - e))) = _
    rw [map_sub, map_one, map_sub, map_one, hφ]
    exact Prod.ext (sub_zero _) (sub_self _)
  let ε' := hec.map π
  let γ := hec.cornerQuotientJacobsonEquiv.trans
    ((ε'.cornerEquiv swap).trans (fstCornerEquiv (ε'.map swap) hswap))
  have hBL : P_67.left he.Corner :=
    IsBezout.of_surjective
      (((RingHom.fst he.Corner hec.Corner).comp
        (AbelianCSMinimalFactor.centralCornerEquiv he hc).toRingHom))
      (Prod.fst_surjective.comp (AbelianCSMinimalFactor.centralCornerEquiv he hc).surjective)
  have hcogB := AbelianCSMinimalFactor.left_corner_of_MP_100001 MP_100001_P_102 he hc hcog
  have hPF := T_100808.mp ⟨T_593 (β.symm.isArtinianRing), hcogB⟩
  have hBR := T_100568_right ⟨T_100871 ⟨T_100836 ⟨T_88 hPF, hBL⟩,
    T_90_mirror (T_85.mp hPF).2⟩, hBL⟩
  obtain ⟨a, b, c, d, hab, hcd, had, hcb⟩ := hC
  have hγ : HasSplitPair (hec.Corner ⧸ Ring.jacobson hec.Corner) := by
    exact ⟨γ.symm a, γ.symm b, γ.symm c, γ.symm d,
      by rw [← map_mul, hab, map_one], by rw [← map_mul, hcd, map_one],
      by rw [← map_mul, had, map_zero], by rw [← map_mul, hcb, map_zero]⟩
  exact SPRRegularSI.right_of_central_corners MP_5_P_67 he hc' hBR
    (isBezout_op_of_hasSplitPair (hasSplitPair_of_jacobson_quotient hγ))

end DartLean.BezoutCogenerator

end

namespace DartLean

open BezoutCogenerator

universe u

variable {R : Type u} [Ring R]

namespace BezoutCogenerator

/-- After the finite central block lifts, the cogenerator and split-pair
factors both give the opposite Bézout property. -/
theorem bezout_op_of_jacobson_decomposition [IsBezout R] (hcog : P_102.{u}.left R)
    (h : ∃ (B C : Type u) (_ : Ring B) (_ : Ring C),
      Nonempty ((R ⧸ Ring.jacobson R) ≃+* B × C) ∧
        IsSemisimpleRing B ∧ HasSplitPair C) : IsBezout Rᵐᵒᵖ := by
  obtain ⟨B, C, _, _, ⟨φ⟩, hB, hC⟩ := h
  let : IsSemisimpleRing B := hB
  obtain ⟨e, he, hc, hφ⟩ := exists_central_block hcog φ
  exact isBezout_op_of_central_block hcog φ hC he hc hφ

end BezoutCogenerator

/-- A left Bézout left cogenerator ring is right Bézout. -/
theorem T_101813_left : P_67.left R ∧ P_102.{u}.left R → P_67.right R := by
  rintro ⟨hB, hcog⟩
  let : IsBezout R := hB
  exact bezout_op_of_jacobson_decomposition hcog (jacobson_decomposition hcog)

/-- A right Bézout right cogenerator ring is left Bézout. -/
@[dart_ring_theorem]
theorem T_101813 : P_67.right R ∧ P_102.{u}.right R → P_67.left R :=
  fun h => (RingProperty.left_iff_right_op R).mpr (T_101813_left (R := Rᵐᵒᵖ) h)

end DartLean
