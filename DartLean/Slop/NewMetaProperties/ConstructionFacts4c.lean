module

public import DartLean.Slop.NewMetaProperties.ConstructionFacts4b
public import DartLean.Slop.RingProperties.P_18.Def

@[expose] public section

/-! # Construction facts, the trivial extension `R ⋉ R` is QF / Frobenius (C4)

* **C4 (QF)** `P_19_trivSqZeroExt`: `R` quasi-Frobenius `⟹` `R ⋉ R` quasi-Frobenius.
* **C4 (Frobenius)** `P_18_trivSqZeroExt`: `R` Frobenius `⟹` `R ⋉ R` Frobenius.

`T = R ⋉ R` is a Frobenius extension of `R`: an element `x ∈ T` is determined by the pair
`(snd (ε x), snd x)`, `ε = inr 1`, so a left `R`-linear `ψ : T → R` defines the `T`-linear map
`t ↦ (ψ (ε t), ψ t)`. Baer's criterion for `T` then reduces to the self-injectivity of `R`
(applied to `ψ = snd ∘ g`). The left socle of `T` is `0 ⋉ soc(R)`, and `T/J(T) ≅ R/J(R)`.
-/

namespace DartLean

namespace ConstructionFacts4

universe u

open TrivSqZeroExt MulOpposite TSq

variable {R : Type u} [Ring R]

namespace TSq

instance isScalarTower_self : IsScalarTower R (TSq R) (TSq R) :=
  ⟨fun r t s => by
    rw [smul_eq_mul, smul_eq_mul, ← inl_mul_eq_smul, ← inl_mul_eq_smul, mul_assoc]⟩

theorem smul_def' (r : R) (t : TSq R) : r • t = inl r * t := (inl_mul_eq_smul r t).symm

/-- `R ⋉ R` is left Noetherian when `R` is. -/
theorem isNoetherianRing [IsNoetherianRing R] : IsNoetherianRing (TSq R) :=
  isNoetherian_of_tower R (inferInstanceAs (IsNoetherian R (R × R)))

/-- `ε = inr 1` is central. -/
theorem inr_one_mul (t : TSq R) : (inr 1 : TSq R) * t = inr t.fst := by ext <;> simp

theorem mul_inr_one (t : TSq R) : t * (inr 1 : TSq R) = inr t.fst := by ext <;> simp

/-- `R ⋉ R` is left self-injective when `R` is (Baer's criterion). -/
theorem injective [Module.Injective R R] : Module.Injective (TSq R) (TSq R) := by
  refine Module.Baer.injective fun I g => ?_
  let IR : Submodule R (TSq R) := I.restrictScalars R
  let ψ : IR →ₗ[R] R :=
    { toFun := fun k => (g ⟨k.val, k.property⟩).snd
      map_add' := fun k l => by
        rw [← snd_add, ← map_add]; rfl
      map_smul' := fun r k => by
        have : (⟨(r • k : IR).val, (r • k).property⟩ : I) = (inl r : TSq R) • ⟨k.val, k.property⟩ := by
          ext1; change r • k.val = inl r * k.val; exact smul_def' r k.val
        rw [this, map_smul, smul_eq_mul, snd_mul', RingHom.id_apply, smul_eq_mul]
        simp }
  obtain ⟨ψ', hψ'⟩ := Module.Injective.extension_property R R IR (TSq R) IR.subtype
    Subtype.val_injective ψ
  have hψ : ∀ x (hx : x ∈ I), ψ' x = (g ⟨x, hx⟩).snd := fun x hx =>
    congrArg (fun f => f ⟨x, hx⟩) hψ'
  let g' : TSq R →ₗ[TSq R] TSq R :=
    { toFun := fun t => inl (ψ' (inr 1 * t)) + inr (ψ' t)
      map_add' := fun s t => by
        rw [mul_add, map_add, map_add, inl_add, inr_add]; abel
      map_smul' := fun s t => by
        have e1 : (inr 1 : TSq R) * (s • t) = s.fst • ((inr 1 : TSq R) * t) := by
          rw [smul_def']; ext <;> simp
        have e2 : s • t = s.fst • t + s.snd • ((inr 1 : TSq R) * t) := by
          rw [smul_def', smul_def']; ext <;> simp [add_comm]
        rw [e1, map_smul, smul_eq_mul, RingHom.id_apply]
        conv_lhs => rw [e2]
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
        ext <;> simp [add_comm] }
  refine ⟨g', fun x hx => ?_⟩
  have hεx : (inr 1 : TSq R) * x ∈ I := I.smul_mem _ hx
  change inl (ψ' (inr 1 * x)) + inr (ψ' x) = g ⟨x, hx⟩
  rw [hψ _ hεx, hψ _ hx]
  have : (⟨inr 1 * x, hεx⟩ : I) = (inr 1 : TSq R) • ⟨x, hx⟩ := rfl
  rw [this, map_smul, smul_eq_mul, inr_one_mul]
  ext <;> simp

end TSq

/-- **C4 (QF).** If `R` is quasi-Frobenius, so is `R ⋉ R`. -/
theorem P_19_trivSqZeroExt (h : P_19 R) : P_19 (TSq R) := by
  obtain ⟨hN, hI⟩ := h
  have : IsNoetherianRing R := hN
  have : Module.Injective R R := hI
  exact ⟨TSq.isNoetherianRing, TSq.injective⟩

/-! ### C4 (Frobenius): the socle of `R ⋉ R` -/

namespace TSq

/-- `0 ⋉ S` as a left ideal of `R ⋉ R`. -/
def phi (S : Ideal R) : Ideal (TSq R) where
  carrier := {x | x.fst = 0 ∧ x.snd ∈ S}
  add_mem' := by
    rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    exact ⟨by simp [hx1, hy1], by simpa using S.add_mem hx2 hy2⟩
  zero_mem' := ⟨rfl, S.zero_mem⟩
  smul_mem' := by
    rintro t x ⟨hx1, hx2⟩
    refine ⟨by simp [hx1], ?_⟩
    simpa [hx1] using S.smul_mem t.fst hx2

theorem mem_phi {S : Ideal R} {x : TSq R} : x ∈ phi S ↔ x.fst = 0 ∧ x.snd ∈ S := Iff.rfl

/-- Second coordinates of a left ideal of `R ⋉ R`. -/
def sndImage (N : Ideal (TSq R)) : Ideal R where
  carrier := snd '' (N : Set (TSq R))
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y, N.add_mem hx hy, snd_add x y⟩
  zero_mem' := ⟨0, N.zero_mem, snd_zero⟩
  smul_mem' := by
    rintro r _ ⟨x, hx, rfl⟩
    exact ⟨inl r * x, N.smul_mem (inl r) hx, by simp⟩

theorem phi_mono {S S' : Ideal R} (h : S ≤ S') : phi S ≤ phi S' :=
  fun _ hx => ⟨hx.1, h hx.2⟩

theorem sndImage_mono {N N' : Ideal (TSq R)} (h : N ≤ N') : sndImage N ≤ sndImage N' := by
  rintro _ ⟨x, hx, rfl⟩; exact ⟨x, h hx, rfl⟩

theorem sndImage_phi (S : Ideal R) : sndImage (phi S) = S := by
  ext s
  constructor
  · rintro ⟨x, hx, rfl⟩; exact hx.2
  · intro hs; exact ⟨inr s, ⟨by simp, by simpa using hs⟩, by simp⟩

theorem eq_phi_of_le {N : Ideal (TSq R)} {S : Ideal R} (h : N ≤ phi S) :
    N = phi (sndImage N) := by
  ext x
  constructor
  · intro hx; exact ⟨(h hx).1, x, hx, rfl⟩
  · rintro ⟨hx1, y, hy, hyx⟩
    have : x = y := TrivSqZeroExt.ext (by rw [hx1, (h hy).1]) hyx.symm
    rwa [this]

theorem phi_bot : phi (⊥ : Ideal R) = ⊥ := by
  ext x
  simp only [mem_phi, Submodule.mem_bot]
  constructor
  · rintro ⟨h1, h2⟩; exact TrivSqZeroExt.ext h1 h2
  · rintro rfl; simp

theorem isAtom_phi {S : Ideal R} (hS : IsAtom S) : IsAtom (phi S) := by
  refine ⟨fun h0 => hS.1 ?_, fun N hN => ?_⟩
  · rw [← sndImage_phi S, h0, ← phi_bot, sndImage_phi]
  · have hNe := eq_phi_of_le hN.le
    have hlt : sndImage N < S := by
      refine lt_of_le_of_ne (sndImage_phi S ▸ sndImage_mono hN.le) fun he => hN.ne ?_
      rw [hNe, he]
    rw [hNe, hS.2 _ hlt, phi_bot]

theorem isAtom_of_isAtom_phi {S : Ideal R} (hS : IsAtom (phi S)) : IsAtom S := by
  refine ⟨fun h0 => hS.1 (by rw [h0, phi_bot]), fun S' hS' => ?_⟩
  have hlt : phi S' < phi S := by
    refine lt_of_le_of_ne (phi_mono hS'.le) fun he => hS'.ne ?_
    rw [← sndImage_phi S', he, sndImage_phi]
  rw [← sndImage_phi S', hS.2 _ hlt, ← phi_bot, sndImage_phi]

/-- A simple left ideal of `R ⋉ R` lies in `0 ⋉ R` (multiplication by the central `ε = inr 1`
either kills it or is onto it). -/
theorem le_phi_top_of_isAtom {m : Ideal (TSq R)} (hm : IsAtom m) : m ≤ phi ⊤ := by
  let m' := Submodule.map (LinearMap.mulRight (TSq R) (inr 1 : TSq R)) m
  have hle : m' ≤ m := by
    rw [Submodule.map_le_iff_le_comap]
    intro x hx
    simp only [Submodule.mem_comap, LinearMap.mulRight_apply, mul_inr_one]
    rw [← inr_one_mul]; exact m.smul_mem _ hx
  intro x hx
  refine ⟨?_, trivial⟩
  rcases hm.le_iff.mp hle with h | h
  · have : x * inr 1 ∈ m' := Submodule.mem_map_of_mem hx
    rw [h, Submodule.mem_bot, mul_inr_one] at this
    simpa using congrArg snd this
  · rw [← h] at hx
    obtain ⟨y, -, rfl⟩ := hx
    simp [mul_inr_one]

/-- **The left socle of `R ⋉ R` is `0 ⋉ soc(R)`.** -/
theorem socle_eq : Ring.socle (TSq R) = phi (Ring.socle R) := by
  apply le_antisymm
  · refine TauCeti.socle_le fun m hm => ?_
    have hat := isSimpleModule_iff_isAtom.mp hm
    have hme := eq_phi_of_le (le_phi_top_of_isAtom hat)
    rw [hme]
    refine phi_mono (TauCeti.le_socle (isSimpleModule_iff_isAtom.mpr ?_))
    rw [hme] at hat
    exact isAtom_of_isAtom_phi hat
  · let W : Ideal R :=
      { carrier := {s | (inr s : TSq R) ∈ Ring.socle (TSq R)}
        add_mem' := fun {a b} ha hb => by
          simpa [inr_add] using (Ring.socle (TSq R)).add_mem ha hb
        zero_mem' := by simp
        smul_mem' := fun r s hs => by
          have := (Ring.socle (TSq R)).smul_mem (inl r) hs
          have e : (inl r : TSq R) • (inr s : TSq R) = inr (r • s) := by ext <;> simp
          rwa [e] at this }
    have hW : Ring.socle R ≤ W := by
      refine TauCeti.socle_le fun S hS => ?_
      have hS' : phi S ≤ Ring.socle (TSq R) :=
        TauCeti.le_socle (isSimpleModule_iff_isAtom.mpr
          (isAtom_phi (isSimpleModule_iff_isAtom.mp hS)))
      intro s hs
      exact hS' ⟨by simp, by simpa using hs⟩
    intro x hx
    have : x = inr x.snd := TrivSqZeroExt.ext (by simp [hx.1]) (by simp)
    rw [this]
    exact hW hx.2

end TSq

open TSq in
/-- **C4 (Frobenius).** If `R` is Frobenius (`P_18`: QF with `soc(_R R) ≅ R/J(R)`), so is
`R ⋉ R`: `soc(T) = 0 ⋉ soc(R) ≅ R/J(R) ≅ T/J(T)`. -/
theorem P_18_trivSqZeroExt (h : P_18 R) : P_18 (TSq R) := by
  obtain ⟨hqf, ⟨σ⟩⟩ := h
  refine ⟨P_19_trivSqZeroExt hqf, ⟨?_⟩⟩
  have hJ : ∀ x : TSq R, x ∈ Ring.jacobson (TSq R) ↔ x.fst ∈ Ring.jacobson R :=
    fun x => mem_jacobson_iff
  -- `R/J(R) → T/J(T)`, induced by `inl`
  let Q : (R ⧸ Ring.jacobson R) →ₛₗ[inlHom R R] (TSq R ⧸ Ring.jacobson (TSq R)) :=
    (Ring.jacobson R).mapQ (Ring.jacobson (TSq R)) (inlHom R R).toSemilinearMap
      (fun a ha => by
        change inl a ∈ Ring.jacobson (TSq R)
        rw [hJ]; simpa using ha)
  have hQ : ∀ a : R, Q (Submodule.Quotient.mk a) = Submodule.Quotient.mk (inl a) := fun a => rfl
  have hsoc : ∀ x : Ring.socle (TSq R), x.val.fst = 0 ∧ x.val.snd ∈ Ring.socle R := fun x => by
    have h : (x : TSq R) ∈ phi (Ring.socle R) := by rw [← socle_eq]; exact x.property
    exact h
  let sndPart : Ring.socle (TSq R) → Ring.socle R := fun x => ⟨x.val.snd, (hsoc x).2⟩
  have hsmulQ : ∀ (t : TSq R) (z : TSq R ⧸ Ring.jacobson (TSq R)),
      (inl t.fst : TSq R) • z = t • z := by
    intro t z
    induction z using Submodule.Quotient.induction_on with
    | H w =>
      rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq,
        hJ]
      simp
  let G : Ring.socle (TSq R) →ₗ[TSq R] (TSq R ⧸ Ring.jacobson (TSq R)) :=
    { toFun := fun x => Q (σ (sndPart x))
      map_add' := fun x y => by
        have : sndPart (x + y) = sndPart x + sndPart y := Subtype.ext (by simp [sndPart])
        rw [this, map_add, map_add]
      map_smul' := fun t x => by
        have : sndPart (t • x) = t.fst • sndPart x :=
          Subtype.ext (by simp [sndPart, (hsoc x).1])
        rw [this, map_smul, Q.map_smulₛₗ, RingHom.id_apply]
        exact hsmulQ t _ }
  have hGinj : Function.Injective G := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hQ0 : ∀ y, Q y = 0 → y = 0 := by
      intro y hy
      induction y using Submodule.Quotient.induction_on with
      | H a =>
        rw [hQ, Submodule.Quotient.mk_eq_zero, hJ] at hy
        rw [Submodule.Quotient.mk_eq_zero]; simpa using hy
    have h1 := σ.injective ((hQ0 _ hx).trans σ.map_zero.symm)
    have h2 : x.val.snd = 0 := congrArg Subtype.val h1
    exact Subtype.ext (TrivSqZeroExt.ext (hsoc x).1 h2)
  have hGsurj : Function.Surjective G := by
    intro z
    induction z using Submodule.Quotient.induction_on with
    | H w =>
      let s := σ.symm (Submodule.Quotient.mk w.fst)
      have hs : (inr s.val : TSq R) ∈ Ring.socle (TSq R) := by
        rw [socle_eq]; exact ⟨by simp, by simp⟩
      refine ⟨⟨inr s.val, hs⟩, ?_⟩
      have : sndPart ⟨inr s.val, hs⟩ = s := Subtype.ext (by simp [sndPart])
      change Q (σ (sndPart ⟨inr s.val, hs⟩)) = _
      rw [this, LinearEquiv.apply_symm_apply, hQ, Submodule.Quotient.eq, hJ]
      simp
  exact LinearEquiv.ofBijective G ⟨hGinj, hGsurj⟩

end ConstructionFacts4

end DartLean
