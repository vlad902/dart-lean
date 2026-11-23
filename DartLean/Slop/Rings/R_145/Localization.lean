module

public import DartLean.Slop.Rings.R_145.Mod
public import DartLean.Slop.Idealization.TorchTrivialExtension
public import DartLean.Slop.Rings.R_144.Maximal

@[expose] public section

/-!
# The two localizations of `R_145`

Shores–Wiegand, Example 4.5: `S_{𝒩'} ≅ R_𝒩 = D₂` and `S_{ℳ'} ≅ D₁ ⋉ (F/D₁)`.
-/

noncomputable section

namespace DartLean

variable {prm : R_145.Param}

open TrivSqZeroExt

/-! ## `F/D₁` as a `D₁`-module -/

/-- `D₁`, as a `D₁`-submodule of `F144`. -/
def D1sub : Submodule D144₁ F144 where
  carrier := D144₁
  zero_mem' := D144₁.zero_mem
  add_mem' := fun ha hb => D144₁.add_mem _ _ ha hb
  smul_mem' := fun c _x hx => D144₁.mul_mem _ _ c.property hx

theorem mem_D1sub (f : F144) : f ∈ D1sub ↔ f ∈ D144₁ := by
  constructor <;> exact fun h => h

/-- `F/D₁`, the square-zero part of `S_{ℳ'}`. -/
def TorchMod : Type := F144 ⧸ D1sub

instance : AddCommGroup TorchMod := inferInstanceAs (AddCommGroup (F144 ⧸ D1sub))
instance : Module D144₁ TorchMod := inferInstanceAs (Module D144₁ (F144 ⧸ D1sub))
instance : Module (D144₁)ᵐᵒᵖ TorchMod := oppositeModuleOfComm D144₁ TorchMod
instance : IsCentralScalar D144₁ TorchMod := ⟨fun _ _ => rfl⟩

/-- The quotient map `F ↠ F/D₁`. -/
def mkT (f : F144) : TorchMod := Submodule.Quotient.mk (p := D1sub) f

theorem mkT_surjective : Function.Surjective mkT := Submodule.Quotient.mk_surjective _

theorem mkT_eq_zero_iff (f : F144) : mkT f = 0 ↔ f ∈ D144₁ :=
  (Submodule.Quotient.mk_eq_zero _).trans (mem_D1sub f)

@[simp] theorem mkT_zero : mkT 0 = 0 := Submodule.Quotient.mk_zero _

theorem mkT_smul (d : D144₁) (f : F144) : d • mkT f = mkT ((d : F144) * f) := rfl

theorem mkT_add (f g : F144) : mkT f + mkT g = mkT (f + g) := rfl

theorem mkT_sub (f g : F144) : mkT f - mkT g = mkT (f - g) := rfl

theorem TorchMod_divisible (d : D144₁) (hd : d ≠ 0) (y : TorchMod) :
    ∃ w : TorchMod, d • w = y := by
  obtain ⟨f, rfl⟩ := mkT_surjective y
  have hd0 : (d : F144) ≠ 0 := fun h => hd (Subtype.ext h)
  refine ⟨mkT (f / (d : F144)), ?_⟩
  rw [mkT_smul]
  congr 1
  field_simp

theorem TorchMod_cyclic_comparable (m₁ m₂ : TorchMod) :
    (∃ d : D144₁, d • m₁ = m₂) ∨ (∃ d : D144₁, d • m₂ = m₁) := by
  obtain ⟨f₁, rfl⟩ := mkT_surjective m₁
  obtain ⟨f₂, rfl⟩ := mkT_surjective m₂
  rcases eq_or_ne f₁ 0 with rfl | h₁
  · exact Or.inr ⟨0, by rw [zero_smul, mkT_zero]⟩
  rcases eq_or_ne f₂ 0 with rfl | h₂
  · exact Or.inl ⟨0, by rw [zero_smul, mkT_zero]⟩
  rcases D144₁.mem_or_inv_mem (f₂ / f₁) with h | h
  · refine Or.inl ⟨⟨_, h⟩, ?_⟩
    rw [mkT_smul]
    congr 1
    field_simp
  · have h' : f₁ / f₂ ∈ D144₁ := by rwa [inv_div] at h
    refine Or.inr ⟨⟨_, h'⟩, ?_⟩
    rw [mkT_smul]
    congr 1
    field_simp

theorem TorchMod_moduleMaximalCongruence :
    Torch.IsModuleMaximalCongruence D144₁ TorchMod :=
  (R_145.isModuleMaximalCongruence mem_D144₁_iff_addVal).quotient D1sub

/-- `S_{ℳ'}`'s model: `D₁ ⋉ (F/D₁)`. -/
abbrev TT145 : Type := TrivSqZeroExt D144₁ TorchMod

/-- **`D₁ ⋉ (F/D₁)` is a maximal valuation ring** — Shores–Wiegand (3.13) applied to the
maximal valuation ring `D₁ = ℂ[[x^ℚ]]`. -/
theorem TT145_isMaximalValuationRing : Torch.IsMaximalValuationRing TT145 :=
  TorchExt.isMaximalValuationRing_trivSqZeroExt TorchMod_divisible TorchMod_cyclic_comparable
    D144₁_isMaximalValuationRing TorchMod_moduleMaximalCongruence

theorem TT145_isAlmostMaximalValuationRing : Torch.IsAlmostMaximalValuationRing TT145 :=
  TT145_isMaximalValuationRing.isAlmostMaximal

/-! ## The two maximal ideals of `R_145` -/

/-- `R_145 ↠ R_144`. -/
abbrev fst145 (prm : R_144.Param) : R_145 prm →+* R_144 prm := TorchExt.fstRingHom (R_144 prm)
    (Mod145 prm)

/-- `ℳ' = ℳ ⋉ (Q/S_ℳ)`. -/
def Mprime145 (prm : R_144.Param) : Ideal (R_145 prm) := Ideal.comap (fst145 prm) (M144 prm)

/-- `𝒩' = 𝒩 ⋉ (Q/S_ℳ)`. -/
def Nprime145 (prm : R_144.Param) : Ideal (R_145 prm) := Ideal.comap (fst145 prm) (M144sec prm)

instance Mprime145_isMaximal : (Mprime145 prm).IsMaximal :=
  Ideal.comap_isMaximal_of_surjective _ TorchExt.fstRingHom_surjective

instance Nprime145_isMaximal : (Nprime145 prm).IsMaximal :=
  Ideal.comap_isMaximal_of_surjective _ TorchExt.fstRingHom_surjective

/-- `R_145` has exactly the two maximal ideals `ℳ'`, `𝒩'`: every prime contains the square-zero
ideal `P`, and `R_145 ⧸ P ≅ R_144` has exactly `M144`, `M144sec`. -/
theorem R_145_isMaximal_eq {m : Ideal (R_145 prm)} (hm : m.IsMaximal) :
    m = Mprime145 prm ∨ m = Nprime145 prm := by
  have := hm
  have hker : TrivSqZeroExt.kerIdeal (R_144 prm) (Mod145 prm) ≤ m :=
    TorchExt.kerIdeal_le_of_isPrime m hm.isPrime
  have hmax : (Ideal.map (fst145 prm) m).IsMaximal :=
    Ideal.IsMaximal.map_of_surjective_of_ker_le TorchExt.fstRingHom_surjective hker
  have heq : Ideal.comap (fst145 prm) (Ideal.map (fst145 prm) m) = m := by
    rw [Ideal.comap_map_of_surjective (fst145 prm) TorchExt.fstRingHom_surjective]
    exact sup_eq_left.mpr hker
  rcases isMaximal_eq hmax with h | h
  · left; rw [Mprime145, ← h, heq]
  · right; rw [Nprime145, ← h, heq]

/-! ## `(R_145)_{𝒩'} ≅ D₂` -/

instance algebraR145D144₂ : Algebra (R_145 prm) (D144₂ prm) := ((toD144₂ prm).comp
    (fst145 prm)).toAlgebra

theorem algebraMap_R145_D144₂ (z : R_145 prm) :
    algebraMap (R_145 prm) (D144₂ prm) z = algebraMap (R_144 prm) (D144₂ prm) (fst145 prm z) := rfl

/-- `inl` into `R_145`, with the type forced. -/
def inlR145 (a : R_144 prm) : R_145 prm := TrivSqZeroExt.inl a

@[simp] theorem fst145_inlR145 (a : R_144 prm) : fst145 prm (inlR145 a) = a := rfl

@[simp] theorem snd_inlR145 (a : R_144 prm) : TrivSqZeroExt.snd (inlR145 a) = 0 := rfl

theorem inlR145_notMem_Nprime145 {a : R_144 prm} (ha : a ∉ M144sec prm) : inlR145 a ∉
    Nprime145 prm := ha

theorem inlR145_notMem_Mprime145 {a : R_144 prm} (ha : a ∉ M144 prm) : inlR145 a ∉ Mprime145 prm :=
    ha

instance isLocalization_D144₂_145 : IsLocalization (Nprime145 prm).primeCompl (D144₂ prm) := by
  rw [isLocalization_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨s, hs⟩
    rw [algebraMap_R145_D144₂]
    exact isUnit_algebraMap_D144₂ ⟨fst145 prm s, hs⟩
  · intro z
    obtain ⟨p, hp⟩ := exists_mul_mem_R_144_of_mem_D144₂ z
    refine ⟨(inlR145 p.1, ⟨inlR145 (p.2 : R_144 prm), inlR145_notMem_Nprime145 p.2.property⟩), ?_⟩
    rw [algebraMap_R145_D144₂, algebraMap_R145_D144₂]
    change z * algebraMap (R_144 prm) (D144₂ prm) (fst145 prm (inlR145 (p.2 : R_144 prm)))
      = algebraMap (R_144 prm) (D144₂ prm) (fst145 prm (inlR145 p.1))
    rw [fst145_inlR145, fst145_inlR145]
    exact hp
  · intro x y h
    rw [algebraMap_R145_D144₂, algebraMap_R145_D144₂] at h
    have hfst : fst145 prm x = fst145 prm y :=
      incl144_injective (congrArg (fun z : D144₂ prm => (z : F144)) h)
    obtain ⟨k, hk⟩ := Mod145_exists_x_pow_smul_eq_zero
      (TrivSqZeroExt.snd x - TrivSqZeroExt.snd y)
    have hxk : (x_R144 prm ^ k : R_144 prm) ∉ M144sec prm :=
      fun hcon => x_R144_notMem_M144sec (M144sec_isPrime_inst.mem_of_pow_mem k hcon)
    refine ⟨⟨inlR145 (x_R144 prm ^ k), inlR145_notMem_Nprime145 hxk⟩, ?_⟩
    change inlR145 (x_R144 prm ^ k) * x = inlR145 (x_R144 prm ^ k) * y
    refine TorchExt.inl_mul_eq_inl_mul hfst ?_
    have hsub : (x_R144 prm ^ k : R_144 prm) • (TrivSqZeroExt.snd x - TrivSqZeroExt.snd y) = 0 := hk
    rw [smul_sub, sub_eq_zero] at hsub
    exact hsub

/-- **`(R_145)_{𝒩'} ≅ D₂`** — Shores–Wiegand: "if `𝒩` is a maximal ideal of `R` distinct from
`ℳ`, then `S_{𝒩'} ≅ R_𝒩`."  The square-zero part dies because every element of `Q/S_ℳ` is killed
by a power of `x`, which is a unit at `𝒩`. -/
def localizationAtNprime145Equiv : Localization.AtPrime (Nprime145 prm) ≃+* D144₂ prm :=
  (IsLocalization.algEquiv (Nprime145 prm).primeCompl (Localization.AtPrime (Nprime145 prm))
      (D144₂ prm)).toRingEquiv

/-! ## `(R_145)_{ℳ'} ≅ D₁ ⋉ (F/D₁)` -/

theorem mk145_add (a b : Q145 prm) : mk145 a + mk145 b = mk145 (a + b) := rfl

/-- The map `Q/S_ℳ → F/D₁` induced by `L145`. -/
def psi145 (prm : R_144.Param) : Mod145 prm → TorchMod :=
  Quotient.lift (fun q : Q145 prm => mkT (L145 prm q)) (by
    intro a b hab
    have hmem : a - b ∈ Sloc145 prm := Submodule.quotientRel_def _ |>.mp hab
    have h : L145 prm a - L145 prm b ∈ D144₁ := by
      rw [← map_sub]
      exact (mem_Sloc145_iff _).mp hmem
    rw [← sub_eq_zero, mkT_sub, mkT_eq_zero_iff]
    exact h)

@[simp] theorem psi145_mk (q : Q145 prm) : psi145 prm (mk145 q) = mkT (L145 prm q) := rfl

theorem psi145_zero : psi145 prm 0 = 0 := by
  have : (0 : Mod145 prm) = mk145 0 := (mk145_zero).symm
  rw [this, psi145_mk, map_zero, mkT_zero]

theorem psi145_add (m n : Mod145 prm) : psi145 prm (m + n) = psi145 prm m + psi145 prm n := by
  obtain ⟨a, rfl⟩ := mk145_surjective m
  obtain ⟨b, rfl⟩ := mk145_surjective n
  rw [mk145_add, psi145_mk, psi145_mk, psi145_mk, map_add, mkT_add]

theorem psi145_smul (a : R_144 prm) (m : Mod145 prm) : psi145 prm (a • m) = toD144₁ prm a •
    psi145 prm m := by
  obtain ⟨q, rfl⟩ := mk145_surjective m
  rw [mk145_smul, psi145_mk, psi145_mk, map_mul, L145_algebraMap, mkT_smul]
  rfl

theorem psi145_surjective : Function.Surjective (psi145 prm) := by
  intro t
  obtain ⟨f, rfl⟩ := mkT_surjective t
  obtain ⟨q, rfl⟩ := L145_surjective (prm := prm) f
  exact ⟨mk145 q, rfl⟩

theorem psi145_injective : Function.Injective (psi145 prm) := by
  intro m n h
  obtain ⟨a, rfl⟩ := mk145_surjective m
  obtain ⟨b, rfl⟩ := mk145_surjective n
  rw [psi145_mk, psi145_mk, ← sub_eq_zero, mkT_sub, ← map_sub, mkT_eq_zero_iff,
    ← mem_Sloc145_iff] at h
  rw [← sub_eq_zero, mk145_sub, mk145_eq_zero_iff]
  exact h

/-- The comparison map `R_145 → D₁ ⋉ (F/D₁)`. -/
def toTT145 (prm : R_144.Param) : R_145 prm →+* TT145 :=
  TorchExt.mapTE (toD144₁ prm) (psi145 prm) psi145_zero psi145_add psi145_smul

@[simp] theorem fst_toTT145 (z : R_145 prm) :
    TrivSqZeroExt.fst (toTT145 prm z) = toD144₁ prm (fst145 prm z) :=
  TorchExt.fst_mapTE _ _ _ _ _ z

@[simp] theorem snd_toTT145 (z : R_145 prm) :
    TrivSqZeroExt.snd (toTT145 prm z) = psi145 prm (TrivSqZeroExt.snd z) :=
  TorchExt.snd_mapTE _ _ _ _ _ z

instance algebraR145TT145 : Algebra (R_145 prm) TT145 := (toTT145 prm).toAlgebra

theorem algebraMap_R145_TT145 (z : R_145 prm) : algebraMap (R_145 prm) TT145 z = toTT145 prm z :=
    rfl

theorem toD144₁_injective : Function.Injective (toD144₁ prm) := by
  intro a b h
  exact incl144_injective (congrArg (fun z : D144₁ => (z : F144)) h)

instance isLocalization_TT145 : IsLocalization (Mprime145 prm).primeCompl TT145 := by
  rw [isLocalization_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨s, hs⟩
    rw [algebraMap_R145_TT145]
    refine TorchExt.isUnit_of_isUnit_fst ?_
    rw [fst_toTT145]
    exact isUnit_algebraMap_D144₁ ⟨fst145 prm s, hs⟩
  · intro w
    obtain ⟨p, hp⟩ := exists_mul_mem_R_144_of_mem_D144₁ (prm := prm) (TrivSqZeroExt.fst w)
    obtain ⟨m, hm⟩ := psi145_surjective (toD144₁ prm (p.2 : R_144 prm) • TrivSqZeroExt.snd w)
    refine ⟨((TrivSqZeroExt.inl p.1 + TrivSqZeroExt.inr m : R_145 prm),
      ⟨inlR145 (p.2 : R_144 prm), inlR145_notMem_Mprime145 p.2.property⟩), ?_⟩
    rw [algebraMap_R145_TT145, algebraMap_R145_TT145]
    refine TrivSqZeroExt.ext ?_ ?_
    · rw [TrivSqZeroExt.fst_mul, fst_toTT145, fst_toTT145, fst145_inlR145]
      have : fst145 prm ((TrivSqZeroExt.inl p.1 + TrivSqZeroExt.inr m : R_145 prm)) = p.1 :=
        TorchExt.fst_inl_add_inr p.1 m
      rw [this]
      exact hp
    · rw [TrivSqZeroExt.snd_mul, fst_toTT145, snd_toTT145, snd_toTT145, fst145_inlR145,
        snd_inlR145, psi145_zero, smul_zero, zero_add, op_smul_eq_smul]
      have : TrivSqZeroExt.snd ((TrivSqZeroExt.inl p.1 + TrivSqZeroExt.inr m : R_145 prm)) = m :=
        TorchExt.snd_inl_add_inr p.1 m
      rw [this]
      exact hm.symm
  · intro x y h
    rw [algebraMap_R145_TT145, algebraMap_R145_TT145] at h
    have hf : fst145 prm x = fst145 prm y := by
      refine toD144₁_injective ?_
      rw [← fst_toTT145, ← fst_toTT145, h]
    have hs : TrivSqZeroExt.snd x = TrivSqZeroExt.snd y := by
      refine psi145_injective ?_
      rw [← snd_toTT145, ← snd_toTT145, h]
    exact ⟨1, by rw [TrivSqZeroExt.ext hf hs]⟩

/-- **`(R_145)_{ℳ'} ≅ D₁ ⋉ (F/D₁)`** — Shores–Wiegand's `S_{ℳ'} ≅ P ⊕ R_ℳ`. -/
def localizationAtMprime145Equiv : Localization.AtPrime (Mprime145 prm) ≃+* TT145 :=
  (IsLocalization.algEquiv (Mprime145 prm).primeCompl (Localization.AtPrime (Mprime145 prm))
      TT145).toRingEquiv

/-! ## Clause (5) of `IsTorch R_145` -/

/-- **Every localization of `R_145` at a maximal ideal is an almost maximal valuation ring.** -/
theorem R_145_isAlmostMaximalValuationRing_localization :
    ∀ m : Ideal (R_145 prm), ∀ _ : m.IsMaximal,
      Torch.IsAlmostMaximalValuationRing (Localization.AtPrime m) := by
  intro m hm
  rcases R_145_isMaximal_eq hm with rfl | rfl
  · exact DartLean.Torch.IsAlmostMaximalValuationRing.of_ringEquiv' localizationAtMprime145Equiv.symm
      TT145_isAlmostMaximalValuationRing
  · exact DartLean.Torch.IsAlmostMaximalValuationRing.of_ringEquiv' localizationAtNprime145Equiv.symm
      D144₂_isAlmostMaximalValuationRing

end DartLean
