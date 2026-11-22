module

public import DartLean.Slop.Rings.R_171.BergmanIdempotentDecomp
public import DartLean.Slop.FreeAlgebra.FreeMonoidAlgebraCenter
public import DartLean.Slop.Rings.R_171.Coproduct
public import DartLean.Slop.Rings.R_171.CornerFree

@[expose] public section

namespace DartLean

universe u

/-! # `RING_000171` is compressible (`PROP_000144`)

`S = R_171`.  For every idempotent `g`, `Z(gSg) = k·g` (`R_171.cornerCenter_scalar`), hence
`Z(gSg) = g Z(S) g`.

* `S` is the coproduct over `k²` of `M₃(k)²` and `M₂(k)` (`R_171/Coproduct.lean`), so by Bergman
  (`CoprodWords.NF.exists_isDecomp`) `Sg ≅ ⊕ⱼ S pⱼ` with each `pⱼ` one of `x₀y₀`, `x₁y₁`
  (`≅ S ≅ Se ⊕ S(1-e)`), `P''₀ e Q''₀` (`≅ Se`) or `P''₀ (1-e) Q''₀` (`≅ S(1-e)`).
  Refining (`CornerScalar.IsDecomp.refine`), `Sg ≅ (Se)ⁿ ⊕ (S(1-e))ᵐ`.
* `eSe ≅ k⟨z₀, z₁, …⟩` (`R_171.cornerEquiv`) has centre `k` (`FreeMonoidAlgebra`), and the
  automorphism `e ↦ 1 - e` (`R_171.tau`) carries this to `(1-e)S(1-e)`.
* `e S (1-e) ≠ 0` (primeness), so the generalized-matrix computation
  `CornerScalar.exists_smul_of_mem_cornerCenter` gives `Z(gSg) = k·g`.

Source: G. M. Bergman, *Modules over coproducts of rings*, Trans. Amer.
Math. Soc. **200** (1974) 1–32.
-/

namespace R_171

/-- The generators' images under `e ↦ 1 - e`. -/
noncomputable def tauGen (prm : R_171.Param.{u}) : Gen → R_171 prm
  | .e => 1 - R_171.e prm
  | .x i => R_171.x prm i
  | .y i => R_171.y prm i

noncomputable def tauFree (prm : R_171.Param.{u}) : Free prm →ₐ[K prm] R_171 prm :=
  FreeAlgebra.lift (K prm) (tauGen prm)

@[simp] theorem tauFree_g (prm : R_171.Param.{u}) (t : Gen) :
    tauFree prm (g prm t) = tauGen prm t := by
  simp [tauFree, g, FreeAlgebra.lift_ι_apply]

theorem tauFree_rel (prm : R_171.Param.{u}) :
    ∀ ⦃a b : Free prm⦄, Rel prm a b → tauFree prm a = tauFree prm b := by
  rintro _ _ h
  cases h with
  | e_sq =>
      simp only [map_mul, tauFree_g, tauGen]
      rw [sub_mul, one_mul, mul_sub, mul_one, R_171.e_mul_e, sub_self, sub_zero]
  | y_x_same i =>
      simp only [map_mul, map_one, tauFree_g, tauGen]
      simpa using R_171.y_mul_x prm i i
  | y_x_diff i j hij =>
      simp only [map_mul, map_zero, tauFree_g, tauGen]
      simpa [hij] using R_171.y_mul_x prm i j
  | x_y_sum =>
      simp only [map_add, map_mul, map_one, tauFree_g, tauGen]
      exact R_171.x_mul_y_add prm

end R_171

namespace R_171

open R_171 CornerScalar

variable (prm : R_171.Param.{u})

/-- The automorphism `e ↦ 1 - e`, `xᵢ ↦ xᵢ`, `yᵢ ↦ yᵢ`. -/
noncomputable def tauHom : R_171 prm →ₐ[K prm] R_171 prm :=
  RingQuot.liftAlgHom (K prm) ⟨tauFree prm, tauFree_rel prm⟩

theorem tauHom_mk (a : Free prm) : tauHom prm (mk prm a) = tauFree prm a := by
  rw [tauHom, mk, RingQuot.liftAlgHom_mkAlgHom_apply]

theorem tauHom_e : tauHom prm (e prm) = 1 - e prm := by
  rw [e, tauHom_mk, tauFree_g]; rfl

theorem tauHom_tauHom : (tauHom prm).comp (tauHom prm) = AlgHom.id (K prm) (R_171 prm) := by
  refine RingQuot.ringQuot_ext' (K prm) _ _ (FreeAlgebra.hom_ext (funext fun t => ?_))
  change tauHom prm (tauHom prm (mk prm (g prm t))) = mk prm (g prm t)
  rw [tauHom_mk, tauFree_g]
  cases t with
  | e => rw [tauGen, map_sub, map_one, tauHom_e, sub_sub_cancel]; rfl
  | x i => rw [tauGen, x, tauHom_mk, tauFree_g]; rfl
  | y i => rw [tauGen, y, tauHom_mk, tauFree_g]; rfl

/-- `τ` as a ring automorphism. -/
noncomputable def tau : R_171 prm ≃+* R_171 prm :=
  (AlgEquiv.ofAlgHom (tauHom prm) (tauHom prm) (tauHom_tauHom prm) (tauHom_tauHom prm)).toRingEquiv

theorem tau_apply (s : R_171 prm) : tau prm s = tauHom prm s := rfl

/-- **`Z(eSe) = k e`**, from `eSe ≅ k⟨z₀, z₁, …⟩`. -/
theorem cornerCenter_e {c : R_171 prm} (hc : c ∈ cornerCenter (e prm)) :
    ∃ r : K prm, c = r • e prm := by
  have he := e_isIdempotentElem prm
  obtain ⟨⟨s, hs⟩, hcomm⟩ := hc
  have hmem : c ∈ Subsemigroup.corner (e prm) := by
    rw [Subsemigroup.mem_corner_iff he]
    constructor
    · rw [← hs, ← mul_assoc, ← mul_assoc, e_mul_e]
    · rw [← hs, mul_assoc, e_mul_e]
  set c' : C prm := ⟨c, hmem⟩
  have hcent : ∀ d : C prm, c' * d = d * c' := by
    intro d
    refine Subtype.ext ?_
    change c * d.val = d.val * c
    refine hcomm d.val ⟨d.val, ?_⟩
    change e prm * d.val * e prm = d.val
    rw [Corner.mul_val, Corner.val_mul]
  set a := (cornerEquiv prm).symm c'
  have hcomm' : ∀ b, a * b = b * a := by
    intro b
    apply (cornerEquiv prm).injective
    rw [map_mul, map_mul, RingEquiv.apply_symm_apply, hcent]
  have ha := FreeMonoidAlgebra.eq_single_one_of_commute (x := 0) (y := 1) (by decide)
    (hcomm' _) (hcomm' _)
  refine ⟨a.coeff 1, ?_⟩
  have h1 : cornerEquiv prm a = c' := RingEquiv.apply_symm_apply _ _
  rw [ha] at h1
  have h2 : cornerEquiv prm (MonoidAlgebra.single 1 (a.coeff 1)) = fK prm (a.coeff 1) := by
    change Φ prm _ = _
    rw [Φ, MonoidAlgebra.liftNCRingHom_single, (gHom prm).map_one, mul_one]
  rw [h2] at h1
  exact (congrArg Subtype.val h1).symm.trans (fK_val prm _)

/-- **`Z((1-e)S(1-e)) = k (1-e)`**, by the automorphism `τ`. -/
theorem cornerCenter_one_sub_e {c : R_171 prm} (hc : c ∈ cornerCenter (1 - e prm)) :
    ∃ r : K prm, c = r • (1 - e prm) := by
  have h1 : tau prm (1 - e prm) = e prm := by
    rw [tau_apply, map_sub, map_one, tauHom_e, sub_sub_cancel]
  have hc' : tau prm c ∈ cornerCenter (e prm) := by
    rw [← h1, ← DartLean.image_cornerCenter']; exact ⟨c, hc, rfl⟩
  obtain ⟨r, hr⟩ := cornerCenter_e prm hc'
  refine ⟨r, ?_⟩
  have := congrArg (tauHom prm) hr
  rw [tau_apply, ← AlgHom.comp_apply, tauHom_tauHom, AlgHom.id_apply, map_smul, tauHom_e] at this
  exact this

theorem one_sub_e_ne_zero : 1 - e prm ≠ 0 := fun h => e_ne_one prm (sub_eq_zero.1 h).symm

/-- A nonzero element of `e S (1-e)`. -/
theorem exists_link : ∃ a : R_171 prm, a ≠ 0 ∧ e prm * a * (1 - e prm) = a := by
  obtain ⟨c, hc⟩ := prime prm (e prm) (1 - e prm) (e_ne_zero prm) (one_sub_e_ne_zero prm)
  refine ⟨e prm * c * (1 - e prm), hc, ?_⟩
  have h1 : (1 - e prm) * (1 - e prm) = 1 - e prm := by
    rw [sub_mul, one_mul, mul_sub, mul_one, e_mul_e, sub_self, sub_zero]
  simp only [mul_assoc, h1]
  rw [← mul_assoc (e prm) (e prm), e_mul_e]

end R_171

namespace R171P144

open R_171.Cop CornerScalar Bergman Matrix

variable (prm : R_171.Param.{u})

/-- Matrix-unit systems on the factors `A₁ = M₃(k)²`, `A₂ = M₂(k)`. -/
def hA : ∀ l : Bool, AMU (R_171.K prm) (A (R_171.K prm) l)
  | false => AMU.prod (AMU.matrix 2) (AMU.matrix 2)
  | true => AMU.matrix 1

/-- The kinds of basic summands. -/
abbrev Piece : Type := Fin 2 ⊕ Σ l, (hA prm l).B

/-- The basic idempotent of a piece. -/
noncomputable def pc (π : Piece prm) : R_171 prm :=
  Sum.elim (ES prm) (fun x : Σ l, (hA prm l).B => β prm x.1 ((hA prm x.1).pb x.2)) π

/-- Does the piece split in two (`≅ S`)? -/
def two : Piece prm → Bool
  | .inl _ => true
  | .inr ⟨true, _⟩ => true
  | .inr ⟨false, _⟩ => false

/-- `x` with `pc = x f y` (resp. `x y`). -/
noncomputable def sx : Piece prm → R_171 prm
  | .inl i => R_171.x prm i
  | .inr ⟨true, _⟩ => R_171.x prm 0
  | .inr ⟨false, _⟩ => PS prm 0

/-- `y` with `pc = x f y` (resp. `x y`). -/
noncomputable def sy : Piece prm → R_171 prm
  | .inl i => R_171.y prm i
  | .inr ⟨true, _⟩ => R_171.y prm 0
  | .inr ⟨false, _⟩ => QS prm 0

/-- The corner idempotent `f ∈ {e, 1 - e}`. -/
noncomputable def sf : Piece prm → R_171 prm
  | .inr ⟨false, .inr _⟩ => 1 - R_171.e prm
  | _ => R_171.e prm

theorem sy_sx (π : Piece prm) : sy prm π * sx prm π = 1 := by
  rcases π with i | ⟨_ | _, b⟩
  · change R_171.y prm i * R_171.x prm i = 1
    simpa using R_171.y_mul_x prm i i
  · change QS prm 0 * PS prm 0 = 1
    simpa using QS_PS prm 0 0
  · change R_171.y prm 0 * R_171.x prm 0 = 1
    simpa using R_171.y_mul_x prm 0 0

theorem sf_idem (π : Piece prm) : sf prm π * sf prm π = sf prm π := by
  rcases π with i | ⟨_ | _, b | b⟩
  · exact R_171.e_mul_e prm
  · exact R_171.e_mul_e prm
  · change (1 - R_171.e prm) * (1 - R_171.e prm) = 1 - R_171.e prm
    rw [sub_mul, one_mul, mul_sub, mul_one, R_171.e_mul_e, sub_self, sub_zero]
  · exact R_171.e_mul_e prm

theorem sf_cases (π : Piece prm) : sf prm π = R_171.e prm ∨ sf prm π = 1 - R_171.e prm := by
  rcases π with i | ⟨_ | _, b | b⟩
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem pc_two (π : Piece prm) (h : two prm π = true) : pc prm π = sx prm π * sy prm π := by
  rcases π with i | ⟨_ | _, b⟩
  · rfl
  · simp [two] at h
  · change β prm true (single 0 0 1) = R_171.x prm 0 * R_171.y prm 0
    rw [xy_eq_β]

theorem pc_one (π : Piece prm) (h : two prm π = false) :
    pc prm π = sx prm π * sf prm π * sy prm π := by
  rcases π with i | ⟨_ | _, b | b⟩
  · simp [two] at h
  · change β prm false (single 0 0 1, 0) = PS prm 0 * R_171.e prm * QS prm 0
    rw [show β prm false (single 0 0 1, 0) = uS prm 0 0 from
      MatrixUnits.algHomProd_fst (isSys_u prm) (isSys_v prm) (uv_cross prm) (vu_cross prm)
        (uv_sum prm) 0 0, uS, mul_assoc]
  · change β prm false (0, single 0 0 1) = PS prm 0 * (1 - R_171.e prm) * QS prm 0
    rw [show β prm false (0, single 0 0 1) = vS prm 0 0 from
      MatrixUnits.algHomProd_snd (isSys_u prm) (isSys_v prm) (uv_cross prm) (vu_cross prm)
        (uv_sum prm) 0 0, vS, mul_assoc]
  · simp [two] at h

/-- The split summands. -/
noncomputable def zz (π : Piece prm) : Fin 2 → R_171 prm :=
  if two prm π then ![sx prm π * sf prm π, sx prm π * (1 - sf prm π)] else ![sx prm π * sf prm π, 0]

noncomputable def ee (π : Piece prm) : Fin 2 → R_171 prm :=
  if two prm π then ![sf prm π * sy prm π, (1 - sf prm π) * sy prm π] else ![sf prm π * sy prm π, 0]

noncomputable def hh (π : Piece prm) : Fin 2 → R_171 prm :=
  if two prm π then ![sf prm π, 1 - sf prm π] else ![sf prm π, 0]

theorem isSplit (π : Piece prm) : IsSplit (pc prm π) (zz prm π) (ee prm π) (hh prm π) := by
  by_cases h : two prm π = true
  · simp only [zz, ee, hh, h, ↓reduceIte]
    rw [pc_two prm π h]
    exact isSplit_two (sy_sx prm π) (sf_idem prm π)
  · have h' : two prm π = false := by simpa using h
    simp only [zz, ee, hh, h', Bool.false_eq_true, ↓reduceIte]
    rw [pc_one prm π h']
    exact isSplit_one (sy_sx prm π) (sf_idem prm π)

theorem hh_cases (π : Piece prm) (r : Fin 2) :
    hh prm π r = R_171.e prm ∨ hh prm π r = 1 - R_171.e prm ∨ hh prm π r = 0 := by
  have hf := sf_cases prm π
  unfold hh
  split_ifs
  · fin_cases r
    · rcases hf with hf | hf <;> simp [hf]
    · rcases hf with hf | hf <;> simp [hf]
  · fin_cases r
    · rcases hf with hf | hf <;> simp [hf]
    · simp

end R171P144

namespace R_171

open R171P144 CornerScalar

variable (prm : R_171.Param.{u})

/-- **`Z(gSg) = k·g` for every idempotent `g` of `R_171`.** -/
theorem cornerCenter_scalar (g : R_171 prm) (hg : IsIdempotentElem g) :
    ∀ c ∈ cornerCenter g, ∃ r : R_171.K prm, c = r • g := by
  intro c hc
  obtain ⟨n, u, v, q, hd⟩ := CoprodWords.NF.exists_isDecomp (R_171.Cop.H (R_171.K prm))
    (R_171.Cop.β prm) (R_171.Cop.ES prm) (R_171.Cop.hE prm) (R_171.Cop.γ prm) (R_171.Cop.hγ prm)
    (R_171.Cop.hgen prm) (hA prm) g hg
  have hd2 := hd.refine (R := fun _ => Fin 2) (ζ := fun j => zz prm (q j))
    (η := fun j => ee prm (q j)) (h := fun j => hh prm (q j)) (fun j => isSplit prm (q j))
  refine exists_smul_of_mem_cornerCenter hd2 hg ?_ ?_ hc
  · rintro ⟨j, r⟩ hne c' hc'
    rcases hh_cases prm (q j) r with h | h | h
    · rw [h] at hc' ⊢; exact cornerCenter_e prm hc'
    · rw [h] at hc' ⊢; exact cornerCenter_one_sub_e prm hc'
    · exact absurd h hne
  · rintro ⟨i, r⟩ ⟨j, r'⟩ hi hj
    obtain ⟨a, ha, hae⟩ := exists_link prm
    have hee : e prm * e prm * e prm = e prm := by rw [e_mul_e, e_mul_e]
    have hff : (1 - e prm) * (1 - e prm) * (1 - e prm) = 1 - e prm := by
      have : (1 - e prm) * (1 - e prm) = 1 - e prm := by
        rw [sub_mul, one_mul, mul_sub, mul_one, e_mul_e, sub_self, sub_zero]
      rw [this, this]
    rcases hh_cases prm (q i) r with h1 | h1 | h1 <;>
      rcases hh_cases prm (q j) r' with h2 | h2 | h2
    · exact ⟨e prm, e_ne_zero prm, Or.inl (by simp only [h1, h2, hee])⟩
    · exact ⟨a, ha, Or.inl (by simp only [h1, h2, hae])⟩
    · exact absurd h2 hj
    · exact ⟨a, ha, Or.inr (by simp only [h1, h2, hae])⟩
    · exact ⟨1 - e prm, one_sub_e_ne_zero prm, Or.inl (by simp only [h1, h2, hff])⟩
    · exact absurd h2 hj
    · exact absurd h1 hi
    · exact absurd h1 hi
    · exact absurd h1 hi

end R_171

/-- **`RING_000171` is compressible**: `Z(gSg) = g Z(S) g` for every idempotent `g`. -/
@[dart_ring_property]
theorem P_144_R_171 (prm : R_171.Param.{u}) : P_144 (R_171 prm) :=
  CornerScalar.P_144_of_scalar (k := R_171.K prm) (R_171.cornerCenter_scalar prm)

end DartLean
