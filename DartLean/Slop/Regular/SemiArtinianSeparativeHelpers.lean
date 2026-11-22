module

public import DartLean.Slop.Regular.SeparativeMonoidHelpers
public import DartLean.Slop.Regular.ExchangeElem
public import DartLean.Slop.RingProperties.P_47.MatrixExchange
public import DartLean.Slop.RingProperties.P_177.Def
public import DartLean.Slop.RingTheorems.T_563
public import Mathlib.RingTheory.Finiteness.Prod
public import TauCeti.RingTheory.KrullSchmidt.Cancellation

@[expose] public section

universe u

/-! # Separativity of semi-Artinian rings

The monoid `V(R)` of isomorphism classes of finitely generated projective left `R`-modules,
its refinement property over an exchange ring (Warfield's exchange argument, with the
exchange property of `End(A)` obtained from `Mₙ(R)` by a corner argument), the o-ideals
`V(I) = {[P] : P = I P}`, the lifting of isomorphisms modulo `I`
(P. Ara, K. R. Goodearl, K. C. O'Meara, E. Pardo, Israel J. Math. **105** (1998), Proposition 1.4),
and the Loewy induction of G. Baccella (J. Algebra **253** (2002), Theorem 1.6) run with the
monoid extension step of `SeparativeMonoidHelpers.lean`.  The layers are handled by
cancellation of finite length summands (`TauCeti`): if `P = K P` and `K / I` is simple then
`P / I P` is semisimple of finite length.
-/

namespace DartLean

namespace SemiArtSep

open SepMonoid

variable (R : Type u) [Ring R]

/-- A finitely generated projective left `R`-module, bundled. -/
structure FPMod where
  carrier : Type u
  [acg : AddCommGroup carrier]
  [mod : Module R carrier]
  [fin : Module.Finite R carrier]
  [proj : Module.Projective R carrier]

attribute [instance] FPMod.acg FPMod.mod FPMod.fin FPMod.proj

instance FPMod.setoid : Setoid (FPMod R) where
  r X Y := Nonempty (X.carrier ≃ₗ[R] Y.carrier)
  iseqv := ⟨fun _ => ⟨LinearEquiv.refl R _⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

/-- `V(R)`. -/
def VR : Type (u + 1) := Quotient (FPMod.setoid R)

variable {R}

/-- The class of a module. -/
def VR.of (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Module.Projective R M] : VR R :=
  Quotient.mk _ ⟨M⟩

theorem VR.of_eq_of_iff {M N : Type u} [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Module.Projective R M] [AddCommGroup N] [Module R N] [Module.Finite R N]
    [Module.Projective R N] : VR.of (R := R) M = VR.of N ↔ Nonempty (M ≃ₗ[R] N) :=
  Quotient.eq

theorem VR.of_eq_of {M N : Type u} [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Module.Projective R M] [AddCommGroup N] [Module R N] [Module.Finite R N]
    [Module.Projective R N] (e : M ≃ₗ[R] N) : VR.of (R := R) M = VR.of N :=
  VR.of_eq_of_iff.mpr ⟨e⟩

theorem VR.exists_eq (x : VR R) : ∃ X : FPMod R, x = VR.of X.carrier := by
  induction x using Quotient.inductionOn with
  | h X => exact ⟨X, rfl⟩

instance : Zero (VR R) := ⟨VR.of PUnit.{u + 1}⟩

instance : Add (VR R) :=
  ⟨Quotient.map₂ (fun X Y => ⟨X.carrier × Y.carrier⟩)
    (fun _ _ ⟨e⟩ _ _ ⟨f⟩ => ⟨e.prodCongr f⟩)⟩

theorem VR.of_add_of (M N : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Module.Projective R M] [AddCommGroup N] [Module R N] [Module.Finite R N]
    [Module.Projective R N] : VR.of (R := R) M + VR.of N = VR.of (M × N) := rfl

theorem VR.zero_def : (0 : VR R) = VR.of PUnit.{u + 1} := rfl

instance : AddCommMonoid (VR R) where
  add_assoc := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
    exact Quotient.sound ⟨LinearEquiv.prodAssoc R _ _ _⟩
  zero_add := by
    rintro ⟨a⟩
    exact Quotient.sound ⟨LinearEquiv.uniqueProd⟩
  add_zero := by
    rintro ⟨a⟩
    exact Quotient.sound ⟨LinearEquiv.prodUnique⟩
  add_comm := by
    rintro ⟨a⟩ ⟨b⟩
    exact Quotient.sound ⟨LinearEquiv.prodComm R _ _⟩
  nsmul := nsmulRec

theorem VR.of_eq_zero {M : Type u} [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Module.Projective R M] (h : VR.of (R := R) M = 0) : Subsingleton M := by
  obtain ⟨e⟩ := VR.of_eq_of_iff.mp h
  exact e.toEquiv.subsingleton

theorem VR.of_eq_zero_of_subsingleton {M : Type u} [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Projective R M] [Subsingleton M] : VR.of (R := R) M = 0 :=
  VR.of_eq_of
    { toFun := fun _ => PUnit.unit, invFun := fun _ => 0, map_add' := fun _ _ => rfl,
      map_smul' := fun _ _ => rfl, left_inv := fun _ => Subsingleton.elim _ _,
      right_inv := fun _ => rfl }

/-! ## Summands -/

section Summand

variable {M : Type u} [AddCommGroup M] [Module R M]

/-- A retract of a finitely generated projective module is finitely generated projective. -/
theorem fgproj_of_retract [Module.Finite R M] [Module.Projective R M] (K : Submodule R M)
    (ρ : M →ₗ[R] K) (hρ : ∀ k : K, ρ k = k) :
    Module.Finite R K ∧ Module.Projective R K :=
  ⟨Module.Finite.of_surjective ρ (fun k => ⟨k, hρ k⟩),
    Module.Projective.of_split K.subtype ρ (LinearMap.ext hρ)⟩

/-- The retraction onto the kernel of an idempotent. -/
def kerRetract (p : Module.End R M) (hp : IsIdempotentElem p) : M →ₗ[R] LinearMap.ker p :=
  LinearMap.codRestrict _ (LinearMap.id - p) fun m => by
    have := congrArg (· m) hp.eq
    simp only [mul_apply_eq_comp] at this
    simp [LinearMap.mem_ker, this]

/-- The retraction onto the range of an idempotent. -/
def rangeRetract (p : Module.End R M) : M →ₗ[R] LinearMap.range p :=
  LinearMap.rangeRestrict p

theorem idem_apply {p : Module.End R M} (hp : IsIdempotentElem p) (m : M) : p (p m) = p m := by
  have := congrArg (· m) hp.eq
  simpa only [mul_apply_eq_comp] using this

theorem mem_range_idem {p : Module.End R M} (hp : IsIdempotentElem p) {m : M}
    (h : m ∈ LinearMap.range p) : p m = m := by
  obtain ⟨n, rfl⟩ := h
  exact idem_apply hp n

theorem fgproj_ker [Module.Finite R M] [Module.Projective R M] (p : Module.End R M)
    (hp : IsIdempotentElem p) :
    Module.Finite R (LinearMap.ker p) ∧ Module.Projective R (LinearMap.ker p) :=
  fgproj_of_retract _ (kerRetract p hp) fun k => by
    ext; simp [kerRetract, LinearMap.mem_ker.mp k.property]

theorem fgproj_range [Module.Finite R M] [Module.Projective R M] (p : Module.End R M)
    (hp : IsIdempotentElem p) :
    Module.Finite R (LinearMap.range p) ∧ Module.Projective R (LinearMap.range p) :=
  fgproj_of_retract _ (rangeRetract p) fun k => by
    ext; simp [rangeRetract, mem_range_idem hp k.property]

/-- `M ≃ range p × ker p` for an idempotent `p`. -/
def splitIdem (p : Module.End R M) (hp : IsIdempotentElem p) :
    M ≃ₗ[R] LinearMap.range p × LinearMap.ker p where
  toFun m := (rangeRetract p m, kerRetract p hp m)
  invFun x := x.1 + x.2
  map_add' a b := by ext <;> simp
  map_smul' r a := by ext <;> simp
  left_inv m := by simp [rangeRetract, kerRetract]
  right_inv x := by
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := x
    have hb' : p b = 0 := hb
    have ha' : p a = a := mem_range_idem hp ha
    ext <;> simp [rangeRetract, kerRetract, ha', hb']

end Summand

/-! ## The o-ideals `V(I)` -/

section Gen

variable {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- `M = I M`. -/
def Gen (I : Ideal R) (M : Type u) [AddCommGroup M] [Module R M] : Prop :=
  ∀ m : M, m ∈ I • (⊤ : Submodule R M)

theorem smul_top_map (I : Ideal R) (f : M →ₗ[R] N) {m : M} (h : m ∈ I • (⊤ : Submodule R M)) :
    f m ∈ I • (⊤ : Submodule R N) := by
  have : f m ∈ (I • (⊤ : Submodule R M)).map f := ⟨m, h, rfl⟩
  rw [Submodule.map_smul''] at this
  exact (Submodule.smul_le.mpr fun r hr n _ => Submodule.smul_mem_smul hr trivial) this

theorem Gen.of_surjective {I : Ideal R} (h : Gen I M) (f : M →ₗ[R] N)
    (hf : Function.Surjective f) : Gen I N := by
  intro n
  obtain ⟨m, rfl⟩ := hf n
  exact smul_top_map I f (h m)

theorem Gen.prod {I : Ideal R} (hM : Gen I M) (hN : Gen I N) : Gen I (M × N) := by
  rintro ⟨m, n⟩
  have : ((m, n) : M × N) = LinearMap.inl R M N m + LinearMap.inr R M N n := by simp
  rw [this]
  exact add_mem (smul_top_map I _ (hM m)) (smul_top_map I _ (hN n))

theorem Gen.mono {I J : Ideal R} (hIJ : I ≤ J) (h : Gen I M) : Gen J M := fun m =>
  Submodule.smul_mono_left hIJ (h m)

theorem gen_top (M : Type u) [AddCommGroup M] [Module R M] : Gen (⊤ : Ideal R) M := fun m => by
  rw [Submodule.top_smul]; trivial

theorem Gen.subsingleton_of_bot (h : Gen (⊥ : Ideal R) M) : Subsingleton M := by
  refine ⟨fun a b => ?_⟩
  have ha := h a
  have hb := h b
  rw [Submodule.bot_smul] at ha hb
  rw [(Submodule.mem_bot R).mp ha, (Submodule.mem_bot R).mp hb]

theorem Gen.of_directed [Module.Finite R M] {c : Set (Ideal R)} (hne : c.Nonempty)
    (hdir : DirectedOn (· ≤ ·) c) (h : Gen (sSup c) M) : ∃ I ∈ c, Gen I M := by
  set T : Set (Submodule R M) := (fun I : Ideal R => I • (⊤ : Submodule R M)) '' c
  have hTdir : DirectedOn (· ≤ ·) T := by
    rintro _ ⟨I, hI, rfl⟩ _ ⟨J, hJ, rfl⟩
    obtain ⟨K, hK, hIK, hJK⟩ := hdir I hI J hJ
    exact ⟨_, ⟨K, hK, rfl⟩, Submodule.smul_mono_left hIK, Submodule.smul_mono_left hJK⟩
  have hle : (⊤ : Submodule R M) ≤ sSup T := by
    intro m _
    refine (Submodule.smul_le.mpr fun r hr n _ => ?_) (h m)
    obtain ⟨I, hI, hrI⟩ := (Submodule.mem_sSup_of_directed hne hdir).mp hr
    have hIT : I • (⊤ : Submodule R M) ∈ T := ⟨I, hI, rfl⟩
    exact (le_sSup hIT : I • (⊤ : Submodule R M) ≤ sSup T) (Submodule.smul_mem_smul hrI trivial)
  have hcpt : IsCompactElement (⊤ : Submodule R M) :=
    (Submodule.fg_iff_compact _).mp Module.Finite.fg_top
  obtain ⟨_, ⟨I, hI, rfl⟩, hIle⟩ :=
    (isCompactElement_iff_le_of_directed_sSup_le _).mp hcpt T (hne.image _) hTdir hle
  exact ⟨I, hI, fun m => hIle trivial⟩

end Gen

/-- `V(I)`: classes of finitely generated projective `P` with `P = I P`. -/
def SI (I : Ideal R) : Set (VR R) := {x | ∃ X : FPMod R, x = VR.of X.carrier ∧ Gen I X.carrier}

theorem of_mem_SI {I : Ideal R} {M : Type u} [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Module.Projective R M] : VR.of M ∈ SI I ↔ Gen I M := by
  constructor
  · rintro ⟨X, hX, hg⟩
    obtain ⟨e⟩ := VR.of_eq_of_iff.mp hX
    exact hg.of_surjective e.symm.toLinearMap e.symm.surjective
  · intro h
    exact ⟨⟨M⟩, rfl, h⟩

theorem isOIdeal_SI (I : Ideal R) : IsOIdeal (SI I) where
  zero_mem := ⟨⟨PUnit⟩, rfl, fun x => by rw [Subsingleton.elim x 0]; exact zero_mem _⟩
  add_mem := by
    rintro _ _ ⟨X, rfl, hX⟩ ⟨Y, rfl, hY⟩
    exact ⟨⟨X.carrier × Y.carrier⟩, rfl, hX.prod hY⟩
  le_mem := by
    rintro a _ ⟨c, rfl⟩ ⟨Z, hZ, hg⟩
    obtain ⟨X, rfl⟩ := VR.exists_eq a
    obtain ⟨Y, rfl⟩ := VR.exists_eq c
    rw [VR.of_add_of] at hZ
    obtain ⟨e⟩ := VR.of_eq_of_iff.mp hZ
    refine ⟨X, rfl, ?_⟩
    exact hg.of_surjective ((LinearMap.fst R _ _).comp e.symm.toLinearMap)
      (fun x => ⟨e (x, 0), by simp⟩)

theorem SI_mono {I J : Ideal R} (h : I ≤ J) : SI I ⊆ SI J := by
  rintro _ ⟨X, rfl, hX⟩
  exact ⟨X, rfl, hX.mono h⟩

theorem mem_SI_top (x : VR R) : x ∈ SI (⊤ : Ideal R) := by
  obtain ⟨X, rfl⟩ := VR.exists_eq x
  exact ⟨X, rfl, gen_top _⟩

theorem sepOn_SI_bot : SepOn (SI (⊥ : Ideal R)) := by
  rintro _ _ c ⟨X, rfl, hX⟩ ⟨Y, rfl, hY⟩ - - - -
  have := hX.subsingleton_of_bot
  have := hY.subsingleton_of_bot
  rw [VR.of_eq_zero_of_subsingleton, VR.of_eq_zero_of_subsingleton]

theorem sepOn_SI_sSup {c : Set (Ideal R)} (hne : c.Nonempty) (hdir : DirectedOn (· ≤ ·) c)
    (h : ∀ I ∈ c, SepOn (SI I)) : SepOn (SI (sSup c)) := by
  rintro _ _ _ ⟨X, rfl, hX⟩ ⟨Y, rfl, hY⟩ ⟨Z, rfl, hZ⟩ habc hca hcb
  obtain ⟨I₁, h₁, g₁⟩ := hX.of_directed hne hdir
  obtain ⟨I₂, h₂, g₂⟩ := hY.of_directed hne hdir
  obtain ⟨I₃, h₃, g₃⟩ := hZ.of_directed hne hdir
  obtain ⟨J, hJ, h1J, h2J⟩ := hdir I₁ h₁ I₂ h₂
  obtain ⟨K, hK, hJK, h3K⟩ := hdir J hJ I₃ h₃
  exact h K hK _ _ _ ⟨X, rfl, g₁.mono (h1J.trans hJK)⟩ ⟨Y, rfl, g₂.mono (h2J.trans hJK)⟩
    ⟨Z, rfl, g₃.mono h3K⟩ habc hca hcb

/-! ## Endomorphism rings of finitely generated projectives over an exchange ring -/

theorem isExchange_end_fin (hR : IsExchange R) (n : ℕ) :
    IsExchange (Module.End R (Fin n → R)) := by
  have hM : IsExchange (Matrix (Fin n) (Fin n) R) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · intro a b _
      exact ⟨0, 0, Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    · exact hR.matrix n hn
  have hop : IsExchange (Module.End R (Fin n → R))ᵐᵒᵖ :=
    hM.of_ringEquiv matrixRingEquivEndVecMulOpposite
  exact (SymmetricRingProperty.symmetric_iff _ P_47).mpr hop

/-- **Every endomorphism of a finitely generated projective module over an exchange ring is
suitable**, by the corner argument of `MP_7_P_47` transported along a splitting
`A ⇄ Rⁿ`. -/
theorem suitable_end (hR : IsExchange R) (A : Type u) [AddCommGroup A] [Module R A]
    [Module.Finite R A] [Module.Projective R A] (f : Module.End R A) :
    ExchangeElem.IsSuitableElem f := by
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' R A
  obtain ⟨s, hs⟩ := Module.projective_lifting_property π LinearMap.id hπ
  have hπs : ∀ a, π (s a) = a := fun a => LinearMap.congr_fun hs a
  obtain ⟨F, hF, y, hy⟩ :=
    ExchangeElem.isSuitableElem_of_isExchange (isExchange_end_fin hR n) (s ∘ₗ f ∘ₗ π)
  have hFx : ∀ v, F v = s (f (π v)) + y (s (f (π v)) - s (f (f (π v)))) := by
    intro v
    have := LinearMap.congr_fun hy v
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.comp_apply, hπs] at this
    rw [← this]; abel
  have hFe : ∀ v, F (s (π v)) = F v := by
    intro v; rw [hFx, hFx, hπs]
  have hFF : ∀ v, F (F v) = F v := fun v => by
    have := LinearMap.congr_fun hF.eq v
    simpa only [mul_apply_eq_comp] using this
  refine ⟨π ∘ₗ F ∘ₗ s, ?_, π ∘ₗ y ∘ₗ s, ?_⟩
  · refine LinearMap.ext fun a => ?_
    simp only [mul_apply_eq_comp, LinearMap.comp_apply, hFe, hFF]
  · refine LinearMap.ext fun a => ?_
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.comp_apply, hFx, hπs,
      map_add, map_sub]
    abel

/-! ## Splittings -/

section Split

variable {M N P : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P]

/-- If `v ∘ u = p` is idempotent and `p ∘ v = v` then `N ≃ range p × ker v`. -/
def splitOff (u : M →ₗ[R] N) (v : N →ₗ[R] M) (p : Module.End R M) (hp : IsIdempotentElem p)
    (hvu : ∀ m, v (u m) = p m) (hpv : ∀ n, p (v n) = v n) :
    N ≃ₗ[R] LinearMap.range p × LinearMap.ker v where
  toFun n := (⟨v n, ⟨v n, hpv n⟩⟩, ⟨n - u (v n), by simp [hvu, hpv]⟩)
  invFun x := u x.1 + x.2
  map_add' a b := by ext <;> simp; abel
  map_smul' r a := by ext <;> simp [smul_sub]
  left_inv n := by simp
  right_inv x := by
    obtain ⟨⟨a, ha⟩, ⟨k, hk⟩⟩ := x
    have hk' : v k = 0 := hk
    have ha' : p a = a := mem_range_idem hp ha
    ext <;> simp [hk', hvu, ha']

/-- Kernels of two retractions of the same map are isomorphic. -/
def kerEquivOfRetractions (ι : M →ₗ[R] N) (p θ : N →ₗ[R] M) (hp : ∀ m, p (ι m) = m)
    (hθ : ∀ m, θ (ι m) = m) : LinearMap.ker p ≃ₗ[R] LinearMap.ker θ where
  toFun z := ⟨z - ι (θ z), by simp [hθ]⟩
  invFun w := ⟨w - ι (p w), by simp [hp]⟩
  map_add' a b := by ext; simp; abel
  map_smul' r a := by ext; simp [smul_sub]
  left_inv z := by
    obtain ⟨z, hz⟩ := z
    have hz' : p z = 0 := hz
    ext; simp [hz', hp]
  right_inv w := by
    obtain ⟨w, hw⟩ := w
    have hw' : θ w = 0 := hw
    ext; simp [hw', hθ]

theorem fgproj_fst [Module.Finite R P] [Module.Projective R P] (e : P ≃ₗ[R] M × N) :
    Module.Finite R M ∧ Module.Projective R M :=
  ⟨Module.Finite.of_surjective ((LinearMap.fst R M N).comp e.toLinearMap)
      (fun m => ⟨e.symm (m, 0), by simp⟩),
    Module.Projective.of_split (e.symm.toLinearMap.comp (LinearMap.inl R M N))
      ((LinearMap.fst R M N).comp e.toLinearMap) (LinearMap.ext fun m => by simp)⟩

theorem fgproj_snd [Module.Finite R P] [Module.Projective R P] (e : P ≃ₗ[R] M × N) :
    Module.Finite R N ∧ Module.Projective R N :=
  fgproj_fst (e.trans (LinearEquiv.prodComm R M N))

theorem range_one_sub_eq_ker {p : Module.End R M} (hp : IsIdempotentElem p) :
    LinearMap.range (1 - p) = LinearMap.ker p := by
  ext m
  constructor
  · rintro ⟨n, rfl⟩
    simp [LinearMap.mem_ker, idem_apply hp]
  · intro hm
    exact ⟨m, by simp [LinearMap.mem_ker.mp hm]⟩

end Split

/-! ## Refinement (Warfield's exchange argument) -/

theorem isRefinement_VR (hR : IsExchange R) : IsRefinement (VR R) := by
  intro a b c d h
  obtain ⟨⟨A⟩, rfl⟩ := VR.exists_eq a
  obtain ⟨⟨B⟩, rfl⟩ := VR.exists_eq b
  obtain ⟨⟨C⟩, rfl⟩ := VR.exists_eq c
  obtain ⟨⟨D⟩, rfl⟩ := VR.exists_eq d
  rw [VR.of_add_of, VR.of_add_of] at h
  obtain ⟨φ⟩ := VR.of_eq_of_iff.mp h
  set ι : A →ₗ[R] C × D := φ.toLinearMap ∘ₗ LinearMap.inl R A B with hι
  set p : C × D →ₗ[R] A := LinearMap.fst R A B ∘ₗ φ.symm.toLinearMap with hpdef
  set α₁ : A →ₗ[R] C := LinearMap.fst R C D ∘ₗ ι
  set α₂ : A →ₗ[R] D := LinearMap.snd R C D ∘ₗ ι
  set β₁ : C →ₗ[R] A := p ∘ₗ LinearMap.inl R C D
  set β₂ : D →ₗ[R] A := p ∘ₗ LinearMap.inr R C D
  have hpι : ∀ x, p (ι x) = x := fun x => by simp [hι, hpdef]
  have hsum : ∀ x, β₁ (α₁ x) + β₂ (α₂ x) = x := by
    intro x
    have : (ι x : C × D) = LinearMap.inl R C D (ι x).1 + LinearMap.inr R C D (ι x).2 := by simp
    simp only [β₁, β₂, α₁, α₂, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply]
    rw [← map_add, ← this, hpι]
  obtain ⟨e, r, s, he, her, hes⟩ := (suitable_end hR A (β₁ ∘ₗ α₁)).exists_left_witnesses
  have hera : ∀ x, r (β₁ (α₁ x)) = e x := fun x => by
    rw [her]; rfl
  have hesa : ∀ x, s (β₂ (α₂ x)) = x - e x := fun x => by
    have h1 := LinearMap.congr_fun hes x
    have h2 : β₂ (α₂ x) = x - β₁ (α₁ x) := by
      rw [eq_sub_iff_add_eq, add_comm]; exact hsum x
    simp only [LinearMap.sub_apply, one_apply_eq_self, mul_apply_eq_comp,
      LinearMap.comp_apply] at h1
    rw [h2, h1]
  have hee : ∀ x, e (e x) = e x := idem_apply he
  set δ₁ : C →ₗ[R] A := e ∘ₗ r ∘ₗ β₁
  set δ₂ : D →ₗ[R] A := (1 - e) ∘ₗ s ∘ₗ β₂
  have hδ₁ : ∀ x, δ₁ (α₁ x) = e x := fun x => by
    simp only [δ₁, LinearMap.comp_apply, hera, hee]
  have hδ₂ : ∀ x, δ₂ (α₂ x) = (1 - e) x := fun x => by
    simp only [δ₂, LinearMap.comp_apply, hesa, LinearMap.sub_apply, one_apply_eq_self,
      map_sub, hee]
    abel
  have heδ₁ : ∀ y, e (δ₁ y) = δ₁ y := fun y => by simp [δ₁, hee]
  have heδ₂ : ∀ y, e (δ₂ y) = 0 := fun y => by simp [δ₂, hee]
  have he' : IsIdempotentElem (1 - e) := he.one_sub
  have hδ₂' : ∀ y, (1 - e) (δ₂ y) = δ₂ y := fun y => by
    simp [heδ₂]
  -- the four pieces
  let eC := splitOff α₁ δ₁ e he hδ₁ heδ₁
  let eD := splitOff α₂ δ₂ (1 - e) he' hδ₂ hδ₂'
  have := (fgproj_range e he).1
  have := (fgproj_range e he).2
  have := (fgproj_ker e he).1
  have := (fgproj_ker e he).2
  have := (fgproj_snd eC).1
  have := (fgproj_snd eC).2
  have := (fgproj_snd eD).1
  have := (fgproj_snd eD).2
  -- `B ≃ ker θ ≃ ker δ₁ × ker δ₂`
  set θ : C × D →ₗ[R] A := δ₁ ∘ₗ LinearMap.fst R C D + δ₂ ∘ₗ LinearMap.snd R C D
  have hθι : ∀ x, θ (ι x) = x := fun x => by
    have h1 := hδ₁ x
    have h2 := hδ₂ x
    simp only [α₁, α₂, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply] at h1 h2
    simp only [θ, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, h1, h2, LinearMap.sub_apply, one_apply_eq_self]
    abel
  let eB₁ : B ≃ₗ[R] LinearMap.ker p :=
    { toFun := fun b => ⟨φ (0, b), by simp [hpdef]⟩
      invFun := fun z => (φ.symm z).2
      map_add' := fun a b => Subtype.ext (by
        change φ (0, a + b) = φ (0, a) + φ (0, b)
        rw [← map_add, Prod.mk_add_mk, add_zero])
      map_smul' := fun r a => Subtype.ext (by
        change φ (0, r • a) = r • φ (0, a)
        rw [← map_smul, Prod.smul_mk, smul_zero])
      left_inv := fun b => by simp
      right_inv := fun z => by
        obtain ⟨z, hz⟩ := z
        have hz' : (φ.symm z).1 = 0 := hz
        apply Subtype.ext
        change φ (0, (φ.symm z).2) = z
        rw [← hz']
        simp }
  let eB₃ : LinearMap.ker θ ≃ₗ[R] LinearMap.ker δ₁ × LinearMap.ker δ₂ :=
    { toFun := fun z => by
        refine (⟨z.val.1, ?_⟩, ⟨z.val.2, ?_⟩)
        · have hz : δ₁ z.val.1 + δ₂ z.val.2 = 0 := z.property
          have := congrArg e hz
          rw [map_add, heδ₁, heδ₂, add_zero, map_zero] at this
          exact this
        · have hz : δ₁ z.val.1 + δ₂ z.val.2 = 0 := z.property
          have := congrArg e hz
          rw [map_add, heδ₁, heδ₂, add_zero, map_zero] at this
          change δ₂ z.val.2 = 0
          rw [this, zero_add] at hz
          exact hz
      invFun := fun w => ⟨(w.1.val, w.2.val), by
        change δ₁ w.1.val + δ₂ w.2.val = 0
        rw [LinearMap.mem_ker.mp w.1.property, LinearMap.mem_ker.mp w.2.property, add_zero]⟩
      map_add' := fun a b => rfl
      map_smul' := fun r a => rfl
      left_inv := fun z => rfl
      right_inv := fun w => rfl }
  let eB : B ≃ₗ[R] LinearMap.ker δ₁ × LinearMap.ker δ₂ :=
    (eB₁.trans (kerEquivOfRetractions ι p θ hpι hθι)).trans eB₃
  let eA : A ≃ₗ[R] LinearMap.range e × LinearMap.ker e := splitIdem e he
  let eY : LinearMap.range (1 - e) ≃ₗ[R] LinearMap.ker e :=
    LinearEquiv.ofEq _ _ (range_one_sub_eq_ker he)
  refine ⟨VR.of (LinearMap.range e), VR.of (LinearMap.ker e), VR.of (LinearMap.ker δ₁),
    VR.of (LinearMap.ker δ₂), ?_, ?_, ?_, ?_⟩
  · rw [VR.of_add_of]; exact VR.of_eq_of eA
  · rw [VR.of_add_of]; exact VR.of_eq_of eB
  · rw [VR.of_add_of]; exact VR.of_eq_of eC
  · rw [VR.of_add_of]
    exact VR.of_eq_of (eD.trans (LinearEquiv.prodCongr eY (LinearEquiv.refl R _)))

/-! ## Lifting isomorphisms modulo `I` (AGOP Proposition 1.4) -/

section Lift

variable {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- A retract `K` of `M` lying inside `I M` satisfies `K = I K`. -/
theorem gen_of_retract (I : Ideal R) (K : Submodule R M) (ρ : M →ₗ[R] K)
    (hρ : ∀ k : K, ρ k = k) (hK : ∀ k : K, (k : M) ∈ I • (⊤ : Submodule R M)) : Gen I K := by
  intro k
  rw [← hρ k]
  exact smul_top_map I ρ (hK k)

theorem lift_mod (hR : IsExchange R) (I : Ideal R) (A B : Type u) [AddCommGroup A] [Module R A]
    [Module.Finite R A] [Module.Projective R A] [AddCommGroup B] [Module R B]
    [Module.Finite R B] [Module.Projective R B]
    (Φ : (A ⧸ (I • (⊤ : Submodule R A))) ≃ₗ[R] (B ⧸ (I • (⊤ : Submodule R B)))) :
    ∃ u v, u ∈ SI I ∧ v ∈ SI I ∧ VR.of A + u = VR.of B + v := by
  set IA := I • (⊤ : Submodule R A)
  set IB := I • (⊤ : Submodule R B)
  obtain ⟨φ, hφ⟩ := Module.projective_lifting_property IB.mkQ (Φ.toLinearMap ∘ₗ IA.mkQ)
    (Submodule.mkQ_surjective _)
  obtain ⟨ψ, hψ⟩ := Module.projective_lifting_property IA.mkQ (Φ.symm.toLinearMap ∘ₗ IB.mkQ)
    (Submodule.mkQ_surjective _)
  have hφa : ∀ a, IB.mkQ (φ a) = Φ (IA.mkQ a) := fun a => LinearMap.congr_fun hφ a
  have hψb : ∀ b, IA.mkQ (ψ b) = Φ.symm (IB.mkQ b) := fun b => LinearMap.congr_fun hψ b
  have hu : ∀ a, ψ (φ a) - a ∈ IA := fun a => by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub]
    have := hψb (φ a)
    simp only [Submodule.mkQ_apply] at this hφa
    rw [this, hφa, LinearEquiv.symm_apply_apply, sub_self]
  have hu' : ∀ b, φ (ψ b) - b ∈ IB := fun b => by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub]
    have := hφa (ψ b)
    simp only [Submodule.mkQ_apply] at this hψb
    rw [this, hψb, LinearEquiv.apply_symm_apply, sub_self]
  obtain ⟨g, t, s, hg, hgt, hgs⟩ := (suitable_end hR A (ψ ∘ₗ φ)).exists_left_witnesses
  have hgt' : ∀ a, t (ψ (φ a)) = g a := fun a => by rw [hgt]; rfl
  have hgs' : ∀ a, a - g a = s (a - ψ (φ a)) := fun a => by
    have := LinearMap.congr_fun hgs a
    simpa only [LinearMap.sub_apply, one_apply_eq_self, mul_apply_eq_comp,
      LinearMap.comp_apply] using this
  have hgg : ∀ a, g (g a) = g a := idem_apply hg
  have h1 : ∀ a, a - g a ∈ IA := fun a => by
    rw [hgs']
    have : a - ψ (φ a) = -(ψ (φ a) - a) := by abel
    rw [this, map_neg]
    exact neg_mem (smul_top_map I s (hu a))
  have ht : ∀ c, t c - c ∈ IA := fun c => by
    have : t c - c = t (-(ψ (φ c) - c)) + -(c - g c) := by
      rw [map_neg, map_sub, hgt']; abel
    rw [this]
    exact add_mem (smul_top_map I t (neg_mem (hu c))) (neg_mem (h1 c))
  have h2 : ∀ c, g (t c) - c ∈ IA := fun c => by
    have : g (t c) - c = g (t c - c) + -(c - g c) := by rw [map_sub]; abel
    rw [this]
    exact add_mem (smul_top_map I g (ht c)) (neg_mem (h1 c))
  set x : A →ₗ[R] B := φ ∘ₗ g
  set y : B →ₗ[R] A := g ∘ₗ t ∘ₗ ψ
  have hyx : ∀ a, y (x a) = g a := fun a => by
    simp only [x, y, LinearMap.comp_apply]
    rw [hgt', hgg, hgg]
  have hgy : ∀ b, g (y b) = y b := fun b => by simp only [y, LinearMap.comp_apply, hgg]
  have h3 : ∀ b, b - x (y b) ∈ IB := fun b => by
    have : b - x (y b) = -(φ (g (t (ψ b)) - ψ b)) + -(φ (ψ b) - b) := by
      simp only [x, y, LinearMap.comp_apply, map_sub, hgg]; abel
    rw [this]
    exact add_mem (neg_mem (smul_top_map I φ (h2 _))) (neg_mem (hu' b))
  let eB := splitOff x y g hg hyx hgy
  let eA := splitIdem g hg
  have := (fgproj_range g hg).1
  have := (fgproj_range g hg).2
  have := (fgproj_ker g hg).1
  have := (fgproj_ker g hg).2
  have := (fgproj_snd eB).1
  have := (fgproj_snd eB).2
  have gA : Gen I (LinearMap.ker g) :=
    gen_of_retract I _ (kerRetract g hg)
      (fun k => by ext; simp [kerRetract, LinearMap.mem_ker.mp k.property])
      (fun k => by simpa [LinearMap.mem_ker.mp k.property] using h1 k)
  let ρB : B →ₗ[R] LinearMap.ker y :=
    LinearMap.codRestrict _ (LinearMap.id - x ∘ₗ y) fun b => by
      simp [LinearMap.mem_ker, hyx, hgy]
  have gB : Gen I (LinearMap.ker y) :=
    gen_of_retract I _ ρB
      (fun k => by ext; simp [ρB, LinearMap.mem_ker.mp k.property])
      (fun k => by simpa [LinearMap.mem_ker.mp k.property] using h3 k)
  refine ⟨VR.of (LinearMap.ker y), VR.of (LinearMap.ker g), of_mem_SI.mpr gB,
    of_mem_SI.mpr gA, ?_⟩
  rw [VR.of_eq_of eA, VR.of_eq_of eB, ← VR.of_add_of, ← VR.of_add_of]
  abel

end Lift

/-! ## The layers: cancellation modulo `I` -/

section Layer

variable {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

theorem map_smul_top_eq (I : Ideal R) (e : M ≃ₗ[R] N) :
    (I • (⊤ : Submodule R M)).map (e : M →ₗ[R] N) = I • (⊤ : Submodule R N) := by
  rw [Submodule.map_smul'', Submodule.map_top, LinearEquiv.range]

/-- `(M × N) / I(M × N) ≃ M / IM × N / IN`. -/
def quotProd (I : Ideal R) :
    ((M × N) ⧸ (I • (⊤ : Submodule R (M × N)))) ≃ₗ[R]
      (M ⧸ (I • (⊤ : Submodule R M))) × (N ⧸ (I • (⊤ : Submodule R N))) :=
  LinearEquiv.ofLinearMap
    ((I • (⊤ : Submodule R (M × N))).liftQ
      (LinearMap.prod ((I • (⊤ : Submodule R M)).mkQ ∘ₗ LinearMap.fst R M N)
        ((I • (⊤ : Submodule R N)).mkQ ∘ₗ LinearMap.snd R M N))
      (Submodule.smul_le.mpr fun r hr n _ => by
        rw [LinearMap.mem_ker]
        refine Prod.ext ?_ ?_
        · change Submodule.Quotient.mk (r • n.1) = (0 : M ⧸ (I • (⊤ : Submodule R M)))
          exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.smul_mem_smul hr trivial)
        · change Submodule.Quotient.mk (r • n.2) = (0 : N ⧸ (I • (⊤ : Submodule R N)))
          exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.smul_mem_smul hr trivial)))
    (LinearMap.coprod
      ((I • (⊤ : Submodule R M)).liftQ ((I • (⊤ : Submodule R (M × N))).mkQ ∘ₗ LinearMap.inl R M N)
        (fun m hm => by
          simpa using smul_top_map I (LinearMap.inl R M N) hm))
      ((I • (⊤ : Submodule R N)).liftQ ((I • (⊤ : Submodule R (M × N))).mkQ ∘ₗ LinearMap.inr R M N)
        (fun m hm => by
          simpa using smul_top_map I (LinearMap.inr R M N) hm)))
    (by
      apply LinearMap.prod_ext
      · apply Submodule.linearMap_qext; ext m <;> simp
      · apply Submodule.linearMap_qext; ext m <;> simp)
    (by
      apply Submodule.linearMap_qext
      ext x <;> simp)

/-- If `K / I` is simple (or zero) and `C = K C`, then `C / I C` has finite length. -/
theorem finiteLength_quot {I K : Ideal R} (hIK : I ≤ K)
    (hsimple : ∀ J : Ideal R, I ≤ J → J ≤ K → J = I ∨ J = K)
    (C : Type u) [AddCommGroup C] [Module R C] [Module.Finite R C] (hC : Gen K C) :
    IsFiniteLength R (C ⧸ (I • (⊤ : Submodule R C))) := by
  set Q := C ⧸ (I • (⊤ : Submodule R C))
  have hkill : ∀ r ∈ I, ∀ m : Q, r • m = 0 := by
    intro r hr m
    induction m using Submodule.Quotient.induction_on with
    | H c =>
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem_smul hr trivial
  have hdich : ∀ m : Q, ∀ N' ≤ Submodule.map (LinearMap.toSpanSingleton R Q m) K,
      N' = ⊥ ∨ N' = Submodule.map (LinearMap.toSpanSingleton R Q m) K := by
    intro m N' hN'
    set f := LinearMap.toSpanSingleton R Q m
    rcases hsimple (I ⊔ (K ⊓ N'.comap f)) le_sup_left (sup_le hIK inf_le_left) with hJ | hJ
    · left
      refine eq_bot_iff.mpr fun n hn => ?_
      obtain ⟨r, hrK, rfl⟩ := hN' hn
      have : r ∈ I := hJ ▸ (le_sup_right : K ⊓ N'.comap f ≤ _) ⟨hrK, hn⟩
      simp [f, hkill r this m]
    · right
      refine le_antisymm hN' ?_
      rintro _ ⟨r, hrK, rfl⟩
      rw [← hJ] at hrK
      obtain ⟨i, hi, k, hk, rfl⟩ := Submodule.mem_sup.mp hrK
      rw [map_add]
      have hfi : f i = 0 := by simp [f, hkill i hi m]
      rw [hfi, zero_add]
      exact hk.2
  have hQ : Gen K Q := hC.of_surjective _ (Submodule.mkQ_surjective _)
  have hss : sSup {N : Submodule R Q | IsSimpleModule R N} = ⊤ := by
    refine eq_top_iff.mpr fun q _ => ?_
    refine (Submodule.smul_le.mpr fun r hr n _ => ?_) (hQ q)
    have hmem : r • n ∈ Submodule.map (LinearMap.toSpanSingleton R Q n) K := ⟨r, hr, rfl⟩
    by_cases hbot : Submodule.map (LinearMap.toSpanSingleton R Q n) K = ⊥
    · rw [hbot] at hmem
      rw [(Submodule.mem_bot R).mp hmem]
      exact zero_mem _
    · have hatom : IsAtom (Submodule.map (LinearMap.toSpanSingleton R Q n) K) :=
        ⟨hbot, fun N' hlt => (hdich n N' hlt.le).resolve_right hlt.ne⟩
      exact (le_sSup ((isSimpleModule_iff_isAtom).mpr hatom) :
        Submodule.map (LinearMap.toSpanSingleton R Q n) K ≤ _) hmem
  have : IsSemisimpleModule R Q := IsSemisimpleModule.of_sSup_simples_eq_top hss
  have hfin : Module.Finite R Q := inferInstance
  exact (IsSemisimpleModule.finite_tfae.out 1 4).mp hfin

/-- **Cancellation modulo `I` inside `V(K)`.** -/
theorem cancel_step (hR : IsExchange R) {I K : Ideal R} (hIK : I ≤ K)
    (hsimple : ∀ J : Ideal R, I ≤ J → J ≤ K → J = I ∨ J = K) :
    ∀ a b c : VR R, a ∈ SI K → b ∈ SI K → c ∈ SI K → a + c = b + c →
      ∃ u v, u ∈ SI I ∧ v ∈ SI I ∧ a + u = b + v := by
  rintro _ _ _ ⟨⟨A⟩, rfl, -⟩ ⟨⟨B⟩, rfl, -⟩ ⟨⟨C⟩, rfl, hC⟩ h
  rw [VR.of_add_of, VR.of_add_of] at h
  obtain ⟨φ⟩ := VR.of_eq_of_iff.mp h
  have hfl := finiteLength_quot hIK hsimple C hC
  have e : ((A ⧸ (I • (⊤ : Submodule R A))) × (C ⧸ (I • (⊤ : Submodule R C)))) ≃ₗ[R]
      ((B ⧸ (I • (⊤ : Submodule R B))) × (C ⧸ (I • (⊤ : Submodule R C)))) :=
    ((quotProd I).symm.trans (Submodule.Quotient.equiv _ _ φ (map_smul_top_eq I φ))).trans
      (quotProd I)
  obtain ⟨Φ⟩ := TauCeti.nonempty_linearEquiv_of_prod_linearEquiv_of_isFiniteLength hfl ⟨e⟩
  exact lift_mod hR I A B Φ

end Layer

/-! ## Loewy induction and stable finiteness -/

/-- **Baccella's theorem (separativity part)**: over a left semi-Artinian ring, `V(R)` is
separative, by Zorn induction over left ideals `I` with `V(I)` separative. -/
theorem sepOn_top (hsa : P_177.left R) : SepOn (SI (⊤ : Ideal R)) := by
  have hR : IsExchange R := T_563_mirror hsa
  have href := isRefinement_VR hR
  obtain ⟨N, hN, hmax⟩ := zorn_le₀ {I : Ideal R | SepOn (SI I)} (by
    intro c hc hchain
    rcases c.eq_empty_or_nonempty with rfl | hne
    · exact ⟨⊥, sepOn_SI_bot, by simp⟩
    · exact ⟨sSup c, sepOn_SI_sSup hne hchain.directedOn (fun I hI => hc hI),
        fun z hz => le_sSup hz⟩)
  by_cases hNtop : N = ⊤
  · exact hNtop ▸ hN
  obtain ⟨K, hNK, hKne, hmin⟩ := hsa N hNtop
  have hK : SepOn (SI K) :=
    sepOn_of_cancel href (isOIdeal_SI N) (isOIdeal_SI K) hN (cancel_step hR hNK hmin)
  exact absurd (le_antisymm (hmax hK hNK) hNK) hKne

/-- `Rⁿ⁺¹ ≃ R × Rⁿ`. -/
def finSuccEquiv (n : ℕ) : (Fin (n + 1) → R) ≃ₗ[R] R × (Fin n → R) where
  toFun v := (v 0, Fin.tail v)
  invFun x := Fin.cons x.1 x.2
  map_add' a b := rfl
  map_smul' r a := rfl
  left_inv v := Fin.cons_self_tail v
  right_inv x := by simp

theorem of_fin_eq (n : ℕ) : VR.of (R := R) (Fin n → R) = n • VR.of R := by
  induction n with
  | zero => exact VR.of_eq_zero_of_subsingleton
  | succ n ih =>
    rw [VR.of_eq_of (finSuccEquiv n), ← VR.of_add_of, ih, succ_nsmul, add_comm]

/-- **Separative ∧ Dedekind finite ⟹ stably finite** (AGOP Proposition 2.3). -/
theorem isStablyFiniteRing_of_sepOn (hsep : SepOn (SI (⊤ : Ideal R)))
    (hdf : IsDedekindFiniteMonoid R) : IsStablyFiniteRing R := by
  rw [isStablyFiniteRing_iff_injective_of_surjective]
  intro n f hf
  obtain ⟨g, hg⟩ := Module.projective_lifting_property f LinearMap.id hf
  have hfg : ∀ v, f (g v) = v := fun v => LinearMap.congr_fun hg v
  let e : (Fin n → R) ≃ₗ[R] (Fin n → R) × LinearMap.ker f :=
    { toFun := fun v => (f v, ⟨v - g (f v), by simp [hfg]⟩)
      invFun := fun x => g x.1 + x.2
      map_add' := fun a b => by ext <;> simp; abel
      map_smul' := fun r a => by ext <;> simp [smul_sub]
      left_inv := fun v => by simp
      right_inv := fun x => by
        obtain ⟨w, ⟨k, hk⟩⟩ := x
        have hk' : f k = 0 := hk
        ext <;> simp [hk', hfg] }
  have := (fgproj_snd e).1
  have := (fgproj_snd e).2
  set a : VR R := VR.of R
  set x : VR R := VR.of (LinearMap.ker f)
  have hsplit : VR.of (R := R) (Fin n → R) = VR.of (Fin n → R) + x := by
    rw [VR.of_add_of]; exact VR.of_eq_of e
  rw [of_fin_eq] at hsplit
  -- cancel copies of `a`
  have hcancel : ∀ k : ℕ, a + x + k • a = a + k • a → a + x = a := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro h
      apply ih
      refine hsep _ _ a (mem_SI_top _) (mem_SI_top _) (mem_SI_top _) ?_ ?_ ?_
      · rw [succ_nsmul, ← add_assoc, ← add_assoc] at h
        exact h
      · exact ⟨x + k • a, by abel⟩
      · exact ⟨k • a, rfl⟩
  have hK : Subsingleton (LinearMap.ker f) := by
    cases n with
    | zero =>
      rw [zero_nsmul, zero_add] at hsplit
      exact VR.of_eq_zero hsplit.symm
    | succ k =>
      have h1 : a + x = a := hcancel k (by
        rw [succ_nsmul, add_comm (k • a) a] at hsplit
        rw [hsplit]; abel)
      obtain ⟨ψ⟩ := VR.of_eq_of_iff.mp (show VR.of (R := R) (R × LinearMap.ker f) = VR.of R from h1)
      set h : R →ₗ[R] R := LinearMap.fst R R (LinearMap.ker f) ∘ₗ ψ.symm.toLinearMap
      have hlin : ∀ r, h r = r * h 1 := fun r => by
        rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
      obtain ⟨y, hy⟩ : ∃ y, h y = 1 := ⟨ψ (1, 0), by simp [h]⟩
      have hy' : h 1 * y = 1 := mul_eq_one_comm.mp (by rw [← hlin]; exact hy)
      refine ⟨fun k₁ k₂ => ?_⟩
      have key : ∀ k : LinearMap.ker f, k = 0 := by
        intro k
        have hz : h (ψ (0, k)) = 0 := by simp [h]
        rw [hlin] at hz
        have hz0 : ψ (0, k) = 0 := by
          calc ψ (0, k) = ψ (0, k) * (h 1 * y) := by rw [hy', mul_one]
            _ = 0 := by rw [← mul_assoc, hz, zero_mul]
        have : ((0 : R), k) = 0 := ψ.injective (by rw [hz0, map_zero])
        exact (Prod.ext_iff.mp this).2
      rw [key k₁, key k₂]
  intro v w hvw
  have hmem : v - w ∈ LinearMap.ker f := by simp [hvw]
  have := hK.elim ⟨v - w, hmem⟩ 0
  exact sub_eq_zero.mp (congrArg Subtype.val this)

/-- **T_100849 core**: a left semi-Artinian Dedekind-finite ring is stably finite. -/
theorem isStablyFiniteRing_of_semiArtinian (hsa : P_177.left R)
    (hdf : IsDedekindFiniteMonoid R) : IsStablyFiniteRing R :=
  isStablyFiniteRing_of_sepOn (sepOn_top hsa) hdf

end SemiArtSep

end DartLean
