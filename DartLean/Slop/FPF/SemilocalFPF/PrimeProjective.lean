module

public import DartLean.Slop.RingProperties.P_79.Def
public import DartLean.Slop.RingProperties.P_9.Def
public import DartLean.RingProperties.P_24.Def
public import DartLean.Slop.FPF.SemilocalFPF.DetectedTop

@[expose] public section

/-! # Projectivity of finite torsionless modules over prime semilocal FPF rings

A nonzero torsionless module over a prime ring is faithful. If it is finitely
generated and the ring is left FPF, its detected top therefore generates over
the semisimple residue ring.

Compare the simple multiplicities of the detected top with those of the residue
ring. A block of maximum ratio determines finite powers of the two modules
with a surjection that is injective on this block. Lift the surjection to the
ring and split it. A nonzero kernel would generate and would therefore have
the very simple type excluded by the chosen block. The lifted map is then an
isomorphism to a finite free module, so the original module is projective.
-/

namespace DartLean.SemilocalFPF

open Function

section Blocks

variable {S : Type*} [Ring S] [IsSemisimpleRing S]
variable {X : Type*} [AddCommGroup X] [Module S X] [Module.Finite S X]
variable (U : isotypicComponents S S → Ideal S)
variable (hU : ∀ i, IsSimpleModule S (U i))
variable (hE : ∀ i, i.val = isotypicComponent S S (U i))

include hU in
omit [Module.Finite S X] in
private theorem block_nontrivial {n : ℕ} (f : (Fin n → X) →ₗ[S] S) (hf : Surjective f)
    (i : isotypicComponents S S) : Nontrivial (isotypicComponent S X (U i)) := by
  classical
  let := hU i
  obtain ⟨g, hg⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  let r : U i →ₗ[S] (Fin n → X) := g.comp (U i).subtype
  have : Nontrivial (U i) := IsSimpleModule.nontrivial S _
  obtain ⟨x, hx⟩ := exists_ne (0 : U i)
  have hr : r x ≠ 0 := by
    intro e
    have hx' := LinearMap.congr_fun hg (x : S)
    change f (r x) = (x : S) at hx'
    rw [e, map_zero] at hx'
    exact hx (Subtype.ext hx'.symm)
  obtain ⟨j, hj⟩ : ∃ j, r x j ≠ 0 := by
    by_contra! H
    exact hr (funext H)
  let rj : U i →ₗ[S] X := (LinearMap.proj j).comp r
  have hle : rj.range ≤ isotypicComponent S X (U i) := by
    have ht : isotypicComponent S (U i) (U i) = ⊤ :=
      isotypicComponent_eq_top_iff.mpr (IsIsotypicOfType.of_isSimpleModule S (U i))
    have hle := LinearMap.le_comap_isotypicComponent (U i) rj
    rw [ht, top_le_iff] at hle
    rw [LinearMap.range_eq_map, Submodule.map_le_iff_le_comap, hle]
  exact ⟨⟨0, ⟨rj x, hle ⟨x, rfl⟩⟩, fun e => hj (congrArg Subtype.val e).symm⟩⟩

include hU hE in
private theorem block_iso
    (hnt : ∀ i, Nontrivial (isotypicComponent S X (U i))) :
    ∃ d : isotypicComponents S S → ℕ, (∀ i, 0 < d i) ∧
      Nonempty (X ≃ₗ[S] ∀ i, Fin (d i) → U i) := by
  classical
  let B : isotypicComponents S S → Submodule S X := fun i => isotypicComponent S X (U i)
  have hm (i : isotypicComponents S S) : B i ∈ isotypicComponents S X := by
    let := hU i
    let : Nontrivial (B i) := hnt i
    obtain ⟨V, hV⟩ := IsAtomic.exists_atom (Submodule S (B i))
    let : IsSimpleModule S V := isSimpleModule_iff_isAtom.mpr hV
    let e := V.equivMapOfInjective (B i).subtype (B i).subtype_injective
    let := IsSimpleModule.congr e.symm
    let h := IsIsotypicOfType.isotypicComponent S X (U i)
    exact ⟨_, inferInstance, (e.symm.trans (h V).some).isotypicComponent_eq.symm⟩
  let c (i : isotypicComponents S S) : isotypicComponents S X := ⟨B i, hm i⟩
  have hc : Injective c := by
    intro i j hij
    have hB : B i = B j := congrArg Subtype.val hij
    let := hU i
    let := hU j
    let : Nontrivial (B i) := hnt i
    obtain ⟨W, hW⟩ := IsAtomic.exists_atom (Submodule S (B i))
    let : IsSimpleModule S W := isSimpleModule_iff_isAtom.mpr hW
    have hi : IsIsotypicOfType S (B i) (U i) := .isotypicComponent S X _
    have hj : IsIsotypicOfType S (B i) (U j) := hB ▸ IsIsotypicOfType.isotypicComponent S X _
    have eq : isotypicComponent S S (U i) = isotypicComponent S S (U j) :=
      ((hi W).some.symm.trans (hj W).some).isotypicComponent_eq
    exact Subtype.ext ((hE i).trans (eq.trans (hE j).symm))
  have ht : ⨆ i, B i = ⊤ := by
    refine top_unique ?_
    rw [← IsSemisimpleModule.sSup_simples_eq_top S X]
    refine sSup_le ?_
    intro W hW
    let : IsSimpleModule S W := hW
    obtain ⟨V, ⟨e⟩⟩ := IsSemisimpleRing.exists_linearEquiv_ideal_of_isSimpleModule S W
    let : IsSimpleModule S V := IsSimpleModule.congr e.symm
    let i : isotypicComponents S S := ⟨isotypicComponent S S V, V, inferInstance, rfl⟩
    have hVi : V ≤ i.val := V.le_isotypicComponent
    have he := (isIsotypicOfType_submodule_iff.mp
      (show IsIsotypicOfType S i.val (U i) from by
        rw [hE i]
        exact .isotypicComponent S S _)) V hVi
    have hwi : W ≤ B i := le_sSup ⟨e.trans he.some⟩
    exact hwi.trans (le_iSup B i)
  have hind : iSupIndep B :=
    ((sSupIndep_iff _).mp (sSupIndep_isotypicComponents S X)).comp hc
  let := Fintype.ofFinite (isotypicComponents S S)
  let e := (LinearEquiv.ofBijective (DirectSum.coeLinearMap B)
    (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind ht)).symm.trans
    DFinsupp.linearEquivFunOnFintype
  have hblock (i : isotypicComponents S S) :
      ∃ d : ℕ, 0 < d ∧ Nonempty (B i ≃ₗ[S] Fin d → U i) := by
    let := hU i
    let : Nontrivial (B i) := hnt i
    obtain ⟨d, ⟨e'⟩⟩ := (IsIsotypicOfType.isotypicComponent S X (U i)).linearEquiv_fun
    have hd : d ≠ 0 := by
      rintro rfl
      exact not_subsingleton (B i) e'.subsingleton
    exact ⟨d, Nat.pos_of_ne_zero hd, ⟨e'⟩⟩
  choose d hd eD using hblock
  exact ⟨d, hd, ⟨e.trans (LinearEquiv.piCongrRight fun i => (eD i).some)⟩⟩

private def piBlockEquiv {d : isotypicComponents S S → ℕ} {k : ℕ} :
    (Fin k → ∀ i, Fin (d i) → U i) ≃ₗ[S] (∀ i, Fin (k * d i) → U i) where
  toFun f i j := f (finProdFinEquiv.symm j).1 i (finProdFinEquiv.symm j).2
  invFun f j i l := f i (finProdFinEquiv (j, l))
  left_inv f := by ext; simp
  right_inv f := by
    funext i j
    change f i (finProdFinEquiv (finProdFinEquiv.symm j)) = f i j
    rw [Equiv.apply_symm_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

include hU hE in
/-- Choose powers whose multiplicities agree for at least one simple type. -/
theorem block_map [Nontrivial S] {n : ℕ} (f : (Fin n → X) →ₗ[S] S)
    (hf : Surjective f) :
    ∃ (k t : ℕ) (_ : 0 < k) (i : isotypicComponents S S)
      (q : (Fin k → X) →ₗ[S] (Fin t → S)), Surjective q ∧
        (∀ g : U i →ₗ[S] (Fin k → X), q.comp g = 0 → g = 0) ∧
        (k ≤ t → ∃ p : X →ₗ[S] S, Surjective p) := by
  classical
  have hI : Nonempty (isotypicComponents S S) := by
    obtain ⟨A, hA⟩ := IsAtomic.exists_atom (Submodule S S)
    let : IsSimpleModule S A := isSimpleModule_iff_isAtom.mpr hA
    exact ⟨⟨isotypicComponent S S A, A, inferInstance, rfl⟩⟩
  obtain ⟨d, hd, ⟨eX⟩⟩ := block_iso U hU hE (block_nontrivial U hU f hf)
  obtain ⟨m, hm, ⟨eS⟩⟩ := block_iso (X := S) U hU hE fun i => by
    rw [← hE i]
    infer_instance
  let := Fintype.ofFinite (isotypicComponents S S)
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
    (fun i => (m i : ℚ) / (d i : ℚ)) Finset.univ_nonempty
  have hsize (j) : d i * m j ≤ m i * d j := by
    have hp : ∀ j, (0 : ℚ) < d j := fun j => by exact_mod_cast hd j
    have h := (div_le_div_iff₀ (hp j) (hp i)).mp (hi j (Finset.mem_univ j))
    exact_mod_cast (by simpa [mul_comm] using h : (d i : ℚ) * m j ≤ (m i : ℚ) * d j)
  let EX := (LinearEquiv.piCongrRight fun _ : Fin (m i) => eX).trans (piBlockEquiv U)
  let ES := (LinearEquiv.piCongrRight fun _ : Fin (d i) => eS).trans (piBlockEquiv U)
  let F : (∀ j, Fin (m i * d j) → U j) →ₗ[S] (∀ j, Fin (d i * m j) → U j) :=
    LinearMap.pi fun j => (LinearMap.funLeft S (U j) (Fin.castLE (hsize j))).comp (LinearMap.proj j)
  have hF : Surjective F := by
    intro v
    choose w hw using fun j =>
      (Fin.castLE_injective (hsize j)).surjective_comp_right' (fun _ => (0 : U j)) (v j)
    exact ⟨w, funext hw⟩
  refine ⟨m i, d i, hm i, i, ES.symm.toLinearMap.comp (F.comp EX.toLinearMap),
    ES.symm.surjective.comp (hF.comp EX.surjective), ?_, ?_⟩
  swap
  · intro hkt
    have hle (j) : m j ≤ d j := by
      have h := (Nat.mul_le_mul_right (m j) hkt).trans (hsize j)
      exact Nat.le_of_mul_le_mul_left h (hm i)
    let p : (∀ j, Fin (d j) → U j) →ₗ[S] (∀ j, Fin (m j) → U j) :=
      LinearMap.pi fun j => (LinearMap.funLeft S (U j) (Fin.castLE (hle j))).comp (LinearMap.proj j)
    refine ⟨eS.symm.toLinearMap.comp (p.comp eX.toLinearMap),
      eS.symm.surjective.comp ((show Surjective p from ?_).comp eX.surjective)⟩
    intro v
    choose w hw using fun j =>
      (Fin.castLE_injective (hle j)).surjective_comp_right' (fun _ => (0 : U j)) (v j)
    exact ⟨w, funext hw⟩
  intro g hg
  apply LinearMap.ext
  intro x
  apply EX.injective
  change EX (g x) = EX (0 : Fin (m i) → X)
  rw [map_zero]
  funext j l
  by_cases hij : i = j
  · subst j
    have hx := LinearMap.congr_fun hg x
    change ES.symm (F (EX (g x))) = 0 at hx
    have hx0 : F (EX (g x)) = 0 := ES.symm.injective (by rwa [map_zero])
    have hh := congrFun (congrFun hx0 i) (l.cast (Nat.mul_comm (m i) (d i)))
    simpa [F, LinearMap.funLeft, Fin.castLE_of_eq (Nat.mul_comm (d i) (m i))] using hh
  · let a : U i →ₗ[S] U j := (LinearMap.proj l).comp
      ((LinearMap.proj j).comp (EX.toLinearMap.comp g))
    have ha : a = 0 := by
      by_contra hne
      let := hU i
      let := hU j
      have e := LinearEquiv.ofBijective a ⟨a.injective_or_eq_zero.resolve_right hne,
        a.surjective_or_eq_zero.resolve_right hne⟩
      exact hij (Subtype.ext ((hE i).trans (e.isotypicComponent_eq.trans (hE j).symm)))
    exact LinearMap.congr_fun ha x

end Blocks

section Detected

open DetectedTop

variable {R : Type*} [Ring R]
local notation "S" => R ⧸ Ring.jacobson R
local notation "π" => Ideal.Quotient.mk (Ring.jacobson R)
variable {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

private def quotientR : R →ₗ[R] S where
  toFun := π
  map_add' := map_add π
  map_smul' a x := by change π (a * x) = π a * π x; exact map_mul π a x

private def overResidue {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Module R X] [Module R Y]
    [Module S X] [Module S Y] [IsScalarTower R S X] [IsScalarTower R S Y]
    (f : X →ₗ[R] Y) : X →ₗ[S] Y where
  toFun := f
  map_add' := map_add f
  map_smul' s x := by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective s
    have hx : (π r) • x = r • x := by
      have h := smul_assoc r (1 : S) x
      change (π r * 1) • x = r • ((1 : S) • x) at h
      simpa only [mul_one, one_smul] using h
    have hy : (π r) • f x = r • f x := by
      have h := smul_assoc r (1 : S) (f x)
      change (π r * 1) • f x = r • ((1 : S) • f x) at h
      simpa only [mul_one, one_smul] using h
    change f ((π r) • x) = (π r) • f x
    rw [hx, hy, map_smul]

private def topMap (f : M →ₗ[R] N) : Top R M →ₗ[S] Top R N :=
  overResidue ((cutoff R M).liftQ ((cutoff R N).mkQ.comp f) fun _ hx =>
    (Submodule.Quotient.mk_eq_zero _).mpr <| (mem_cutoff R N).mpr fun g =>
      (mem_cutoff R M).mp hx (g.comp f))

private theorem topMap_mk (f : M →ₗ[R] N) (x : M) :
    topMap f ((cutoff R M).mkQ x) = (cutoff R N).mkQ (f x) := rfl

private def topRMap : Top R R →ₗ[S] S :=
  overResidue ((cutoff R R).liftQ quotientR fun _ hx =>
    Ideal.Quotient.eq_zero_iff_mem.mpr ((mem_cutoff R R).mp hx LinearMap.id))

private theorem topRMap_mk (x : R) :
    topRMap ((cutoff R R).mkQ x) = π x := rfl

private def topPi (n : ℕ) : Top R (Fin n → M) →ₗ[S] (Fin n → Top R M) :=
  LinearMap.pi fun i => topMap (LinearMap.proj i)

private theorem topPi_mk (n : ℕ) (x : Fin n → M) :
    topPi n ((cutoff R (Fin n → M)).mkQ x) = fun i => (cutoff R M).mkQ (x i) := rfl

private theorem topPi_bijective (n : ℕ) :
    Bijective (topPi (R := R) (M := M) n) := by
  classical
  constructor
  · rw [← LinearMap.ker_eq_bot]
    refine eq_bot_iff.mpr ?_
    intro x hx
    obtain ⟨a, rfl⟩ := (cutoff R (Fin n → M)).mkQ_surjective x
    change topPi n ((cutoff R (Fin n → M)).mkQ a) = 0 at hx
    rw [topPi_mk] at hx
    change _ = 0
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    apply (mem_cutoff R (Fin n → M)).mpr
    intro f
    rw [← Finset.univ_sum_single a, map_sum]
    exact Submodule.sum_mem _ fun i _ =>
      (mem_cutoff R M).mp ((Submodule.Quotient.mk_eq_zero _).mp (congrFun hx i))
        (f.comp (LinearMap.single R (fun _ : Fin n => M) i))
  · intro x
    choose a ha using fun i => (cutoff R M).mkQ_surjective (x i)
    exact ⟨(cutoff R (Fin n → M)).mkQ a, by rw [topPi_mk]; exact funext ha⟩

private theorem topMap_surjective (f : M →ₗ[R] N) (hf : Surjective f) :
    Surjective (topMap f) := by
  intro y
  obtain ⟨b, rfl⟩ := (cutoff R N).mkQ_surjective y
  obtain ⟨a, rfl⟩ := hf b
  exact ⟨(cutoff R M).mkQ a, topMap_mk f a⟩

private theorem topMap_injective_of_split (f : M →ₗ[R] N) (g : N →ₗ[R] M)
    (hfg : g.comp f = LinearMap.id) : Injective (topMap f) := by
  apply LeftInverse.injective (g := topMap g)
  intro x
  obtain ⟨a, rfl⟩ := (cutoff R M).mkQ_surjective x
  rw [topMap_mk, topMap_mk]
  exact congrArg (cutoff R M).mkQ (LinearMap.congr_fun hfg a)

/-- A generator surjection descends to the detected top. -/
theorem topGenerator {n : ℕ} (f : (Fin n → M) →ₗ[R] R) (hf : Surjective f) :
    ∃ g : (Fin n → Top R M) →ₗ[S] S, Surjective g := by
  let e := LinearEquiv.ofBijective _ (topPi_bijective (R := R) (M := M) n)
  have htop : Surjective (topRMap (R := R)) := by
    intro y
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨(cutoff R R).mkQ b, topRMap_mk b⟩
  exact ⟨topRMap.comp ((topMap f).comp e.symm.toLinearMap),
    htop.comp ((topMap_surjective f hf).comp e.symm.surjective)⟩

end Detected

section Prime

open DetectedTop

universe u

variable {R : Type u} [Ring R]
local notation "S" => R ⧸ Ring.jacobson R
local notation "π" => Ideal.Quotient.mk (Ring.jacobson R)

private theorem faithful_of_prime_embedding (hp : P_9 R)
    {M : Type u} [AddCommGroup M] [Module R M] [Nontrivial M]
    {ι : Type*} (e : M →ₗ[R] (ι → R)) (he : Injective e) : FaithfulSMul R M := by
  refine ⟨fun {r s} hrs => sub_eq_zero.mp ?_⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  have hx' : e x ≠ 0 := fun h => hx (he (h.trans e.map_zero.symm))
  obtain ⟨i, hi⟩ : ∃ i, e x i ≠ 0 := by
    by_contra! H
    exact hx' (funext H)
  refine (hp (r - s) (e x i) fun a => ?_).resolve_right hi
  have h : (r - s) • (a • x) = 0 := by rw [sub_smul, hrs, sub_self]
  have heq := congrFun (congrArg e h) i
  simpa [map_smul, smul_eq_mul, mul_assoc] using heq

/-- The kernel of a split surjection is a retract of its domain. -/
theorem exists_kernel_retraction {M N : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (g : N →ₗ[R] M) (hfg : f.comp g = LinearMap.id) :
    ∃ p : M →ₗ[R] f.ker, p.comp f.ker.subtype = LinearMap.id := by
  let p := LinearMap.id - g.comp f
  have hp : ∀ x, p x ∈ f.ker := by
    intro x
    change f (x - g (f x)) = 0
    have h := LinearMap.congr_fun hfg (f x)
    change f (g (f x)) = f x at h
    rw [map_sub, h, sub_self]
  refine ⟨p.codRestrict _ hp, ?_⟩
  ext x
  change (x : M) - g (f x) = (x : M)
  simp [LinearMap.mem_ker.mp x.property]

/-- The split kernel cannot generate when the reduced map is injective on one simple type. -/
theorem not_generator_ker_of_missing_block
    {M : Type u} [AddCommGroup M] [Module R M] {k t : ℕ}
    (q : (Fin k → Top R M) →ₗ[S] (Fin t → S))
    (W : Ideal S) [IsSimpleModule S W]
    (hkill : ∀ g : W →ₗ[S] (Fin k → Top R M), q.comp g = 0 → g = 0)
    (f : (Fin k → M) →ₗ[R] (Fin t → R)) (s : (Fin t → R) →ₗ[R] (Fin k → M))
    (hs : f.comp s = LinearMap.id)
    (hfq : ∀ x j, π (f x j) = q (fun i => (cutoff R M).mkQ (x i)) j) :
    ¬ ∃ l : ℕ, ∃ gen : (Fin l → f.ker) →ₗ[R] R, Surjective gen := by
  classical
  rintro ⟨l, gen, hgen⟩
  let N := f.ker
  obtain ⟨p, hp⟩ := exists_kernel_retraction f s hs
  obtain ⟨gen', hgen'⟩ := topGenerator gen hgen
  obtain ⟨right, hright⟩ := gen'.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hgen')
  let incl : Top R N →ₗ[S] (Fin k → Top R M) := (topPi k).comp (topMap N.subtype)
  have hincl : Injective incl := (topPi_bijective (R := R) (M := M) k).injective.comp
    (topMap_injective_of_split N.subtype p hp)
  have hq_incl : q.comp incl = 0 := by
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := (cutoff R N).mkQ_surjective y
    change q (topPi k (topMap N.subtype ((cutoff R N).mkQ x))) = 0
    rw [topMap_mk, topPi_mk]
    funext j
    have h := hfq (N.subtype x) j
    simpa [show f (N.subtype x) = 0 from LinearMap.mem_ker.mp x.property] using h.symm
  let u := right.comp W.subtype
  have hu : Injective u := by
    intro x y hxy
    apply W.subtype_injective
    have hx := LinearMap.congr_fun hright (x : S)
    have hy := LinearMap.congr_fun hright (y : S)
    exact hx.symm.trans ((congrArg gen' hxy).trans hy)
  have hu0 : u = 0 := by
    apply LinearMap.ext
    intro x
    funext j
    let z := incl.comp ((LinearMap.proj j).comp u)
    have hz : q.comp z = 0 := by rw [← LinearMap.comp_assoc, hq_incl, LinearMap.zero_comp]
    have hzz := LinearMap.congr_fun (hkill z hz) x
    change incl (u x j) = 0 at hzz
    exact hincl (hzz.trans incl.map_zero.symm)
  have : Nontrivial W := IsSimpleModule.nontrivial S _
  obtain ⟨x, hx⟩ := exists_ne (0 : W)
  exact hx (hu (by rw [hu0]; rfl))

/-- Every finitely generated left module embedded in a product of copies of the ring over a
prime, left FPF, semilocal ring is projective. -/
theorem projective_of_prime (hprime : P_9 R) (hfpf : P_79.left R) (hlocal : P_24 R)
    {M : Type u} [AddCommGroup M] [Module R M] [Module.Finite R M]
    {ι : Type*} (e : M →ₗ[R] (ι → R)) (he : Injective e) : Module.Projective R M := by
  classical
  cases subsingleton_or_nontrivial M with
  | inl hM =>
    exact Module.Projective.of_split (0 : M →ₗ[R] R) 0 (Subsingleton.elim _ _)
  | inr hM =>
    have : Nontrivial R := by
      by_contra! hR
      exact not_subsingleton M (he.subsingleton)
    have : Nontrivial S := Ideal.Quotient.nontrivial_iff.mpr (Ring.jacobson_lt_top R).ne
    have : IsArtinianRing S := hlocal
    have : IsSemisimpleRing S :=
      IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (Ring.jacobson_quotient_jacobson R)
    have : Module.Finite S (Top R M) :=
      Module.Finite.of_restrictScalars_finite R S (Top R M)
    obtain ⟨k₀, f₀, hf₀⟩ := hfpf M inferInstance
      (faithful_of_prime_embedding hprime e he)
    obtain ⟨g₀, hg₀⟩ := topGenerator f₀ hf₀
    choose U hU hE using fun i : isotypicComponents S S => i.property
    obtain ⟨k, t, hk, i, q, hq, hkill, -⟩ := block_map U hU hE g₀ hg₀
    obtain ⟨f, hf, hfq⟩ := exists_surjective_lift R M hlocal (q.restrictScalars R) hq
    obtain ⟨s, hs⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
    have hker : f.ker = ⊥ := by
      by_contra hne
      let N := f.ker
      have : Nontrivial N := Submodule.nontrivial_iff_ne_bot.mpr hne
      obtain ⟨p, hp⟩ := exists_kernel_retraction f s hs
      have : Module.Finite R N := Module.Finite.of_surjective p fun x =>
        ⟨N.subtype x, LinearMap.congr_fun hp x⟩
      let emb : (Fin k → M) →ₗ[R] (Fin k → ι → R) :=
        LinearMap.pi fun j => e.comp (LinearMap.proj j)
      have hemb : Injective emb := fun a b hab => funext fun j => he (congrFun hab j)
      let eN := (LinearEquiv.piCurry R (fun (_ : Fin k) (_ : ι) => R)).symm.toLinearMap.comp
        (emb.comp N.subtype)
      exact not_generator_ker_of_missing_block q (U i) hkill f s hs hfq
        (hfpf N inferInstance (faithful_of_prime_embedding hprime eN
          ((LinearEquiv.piCurry R _).symm.injective.comp (hemb.comp N.subtype_injective))))
    have hproj : Module.Projective R (Fin k → M) := by
      let iso := LinearEquiv.ofBijective f ⟨LinearMap.ker_eq_bot.mp hker, hf⟩
      exact Module.Projective.of_split iso.toLinearMap iso.symm.toLinearMap (by ext; simp)
    let j : Fin k := ⟨0, hk⟩
    exact Module.Projective.of_split (LinearMap.single R (fun _ : Fin k => M) j)
      (LinearMap.proj j) (by ext; simp)

/-- Every finitely generated left ideal of a prime semilocal left FPF ring is projective. -/
theorem projective_ideal_of_prime (hprime : P_9 R) (hfpf : P_79.left R) (hlocal : P_24 R)
    (I : Ideal R) (hI : I.FG) : Module.Projective R I := by
  have : Module.Finite R I := Module.Finite.iff_fg.mpr hI
  let e : I →ₗ[R] (Fin 1 → R) := LinearMap.pi fun _ => I.subtype
  exact projective_of_prime hprime hfpf hlocal e (fun x y h => Subtype.ext (congrFun h 0))

end Prime

end DartLean.SemilocalFPF
