module

public import DartLean.Slop.RingTheorems.T_101479.SocleBlocks
public import DartLean.Slop.Regular.MatrixClean
public import DartLean.Slop.RingTheorems.T_160
public import DartLean.Slop.Injectivity.PInjective
public import DartLean.Slop.Injectivity.FIInjectiveDisjointSup
public import Mathlib.RingTheory.SimpleRing.Field
public import DartLean.Slop.RingProperties.P_101.Def
public import Mathlib.RingTheory.SimpleModule.InjectiveProjective

@[expose] public section

namespace DartLean.SimpleInjectiveBlocks

open MulOpposite VRingDual

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-! # Interpolation in central simple Artinian blocks -/

private theorem graphProjections_end (a d : Module.End K V)
    (hda : d * a = a) (hdd : d * d = d) (had : ∃ z, a * z = d) :
    ∃ f g : Module.End K V, f * d = f ∧ d * f = d ∧ f * g = g ∧ g * f = f ∧
      a * g = a ∧ ∀ x, a * x = 0 → g * x = 0 := by
  have hrange : LinearMap.range a = LinearMap.range d := by
    apply le_antisymm
    · rintro y ⟨x, rfl⟩
      exact ⟨a x, LinearMap.congr_fun hda x⟩
    · obtain ⟨z, rfl⟩ := had
      rintro y ⟨x, rfl⟩
      exact ⟨z x, rfl⟩
  have hra := LinearMap.finrank_range_add_finrank_ker a
  have hrd := LinearMap.finrank_range_add_finrank_ker d
  rw [hrange] at hra
  obtain ⟨W, hd, ha⟩ := MatrixClean.exists_isCompl_isCompl (LinearMap.ker d) (LinearMap.ker a)
    (by omega)
  let f := W.projection d.ker hd
  let g := W.projection a.ker ha
  have hsub (u : Module.End K V) (h : IsCompl W u.ker) (x : V) :
      u (W.projection u.ker h x) = u x := by
    have hx := Submodule.sub_projection_mem h x
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at hx
    exact hx.symm
  refine ⟨f, g, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext x
    change f (d x) = f x
    have : d x - x ∈ d.ker := by
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
      exact LinearMap.congr_fun hdd x
    have hf : f (d x - x) = 0 := (LinearMap.mem_ker).mp
      (by rwa [Submodule.ker_projection hd] : d x - x ∈ f.ker)
    rwa [map_sub, sub_eq_zero] at hf
  · ext x
    exact hsub d hd x
  · ext x
    exact Submodule.projection_apply_of_mem_left hd (Submodule.projection_apply_mem ha x)
  · ext x
    exact Submodule.projection_apply_of_mem_left ha (Submodule.projection_apply_mem hd x)
  · ext x
    exact hsub a ha x
  · intro x hx
    ext y
    change g (x y) = 0
    apply LinearMap.mem_ker.mp
    rw [show g.ker = a.ker from Submodule.ker_projection ha]
    exact LinearMap.mem_ker.mpr (LinearMap.congr_fun hx y)

private theorem graphProjections_right {Q : Type*} [Ring Q] (hQ : P_4 Q)
    {a d : Q} (hda : d * a = a) (hdd : d * d = d) (had : ∃ z, a * z = d) :
    ∃ f g : Q, f * d = f ∧ d * f = d ∧ f * g = g ∧ g * f = f ∧
      a * g = a ∧ ∀ x, a * x = 0 → g * x = 0 := by
  obtain ⟨hs, hArt⟩ := hQ
  have : IsSemisimpleRing Q := IsSimpleRing.isSemisimpleRing_iff_isArtinianRing.mpr hArt
  obtain ⟨n, _, D, _, ⟨equiv⟩⟩ := IsSimpleRing.exists_ringEquiv_matrix_divisionRing Q
  let E : Q ≃+* Module.End Dᵐᵒᵖ (Fin n → Dᵐᵒᵖ) :=
    equiv.trans (matrixRingEquivModuleEnd D n)
  obtain ⟨f, g, hfd, hdf, hfg, hgf, hag, hann⟩ := graphProjections_end (E a) (E d)
    (by rw [← map_mul, hda]) (by rw [← map_mul, hdd])
    (by obtain ⟨z, hz⟩ := had; exact ⟨E z, by rw [← map_mul, hz]⟩)
  refine ⟨E.symm f, E.symm g, ?_, ?_, ?_, ?_, ?_, fun x hx => ?_⟩
  · apply E.injective
    simpa only [map_mul, E.apply_symm_apply] using hfd
  · apply E.injective
    simpa only [map_mul, E.apply_symm_apply] using hdf
  · apply E.injective
    simpa only [map_mul, E.apply_symm_apply] using hfg
  · apply E.injective
    simpa only [map_mul, E.apply_symm_apply] using hgf
  · apply E.injective
    simpa only [map_mul, E.apply_symm_apply] using hag
  · apply E.injective
    simpa only [map_mul, E.apply_symm_apply, map_zero] using
      hann (E x) (by rw [← map_mul, hx, map_zero])

private theorem graphProjections {Q : Type*} [Ring Q] (hQ : P_4 Q)
    {a d : Q} (had : a * d = a) (hdd : d * d = d) (hda : ∃ z, z * a = d) :
    ∃ f g : Q, d * f = f ∧ f * d = d ∧ g * f = g ∧ f * g = f ∧
      g * a = a ∧ ∀ x, x * a = 0 → x * g = 0 := by
  obtain ⟨f, g, hfd, hdf, hfg, hgf, hag, hann⟩ :=
    graphProjections_right (Q := Qᵐᵒᵖ) (P_4.symmetric hQ) (a := op a) (d := op d)
      (congrArg op had) (congrArg op hdd)
      (by obtain ⟨z, hz⟩ := hda; exact ⟨op z, congrArg op hz⟩)
  refine ⟨f.unop, g.unop, congrArg unop hfd, congrArg unop hdf, congrArg unop hfg,
    congrArg unop hgf, congrArg unop hag, fun x hx => ?_⟩
  exact congrArg unop (hann (op x) (congrArg op hx))

variable {R : Type*} [Ring R]

private theorem block_ext {B C : Block R} (h : B.id = C.id) : B = C := by
  cases B
  cases C
  cases h
  rfl

private theorem Block.proj_id_of_ne {B C : Block R} (h : B ≠ C) : C.proj B.id = 0 := by
  have zprop (A B : Block R) : B.proj A.id = 0 ∨ B.proj A.id = 1 := by
    have := B.simpleArtinian.1
    let : Field (Subring.center B.idem.Corner) := (IsSimpleRing.isField_center _).toField
    have hc : B.proj A.id ∈ Subring.center B.idem.Corner := by
      rw [Subring.mem_center_iff]
      intro x
      obtain ⟨r, rfl⟩ := B.proj_surjective x
      rw [← map_mul, ← map_mul, A.central]
    let x : Subring.center B.idem.Corner := ⟨B.proj A.id, hc⟩
    have hx : IsIdempotentElem x := Subtype.ext (A.idem.map B.proj).eq
    have hmul : x * (x - 1) = 0 := by rw [mul_sub, mul_one, hx.eq, sub_self]
    rcases mul_eq_zero.mp hmul with h0 | h1
    · exact Or.inl (congrArg Subtype.val h0)
    · exact Or.inr (congrArg Subtype.val (sub_eq_zero.mp h1))
  by_contra hc
  have hC := (zprop B C).resolve_left hc
  have hBC : B.id * C.id = C.id := (C.proj_val _).symm.trans (congrArg Subtype.val hC)
  have hB := (zprop C B).resolve_left fun hb => C.id_ne_zero (by
    rw [← hBC, B.central]
    exact (B.proj_val _).symm.trans (congrArg Subtype.val hb))
  have hBC' : C.id * B.id = B.id := (B.proj_val _).symm.trans (congrArg Subtype.val hB)
  exact h (block_ext (hBC'.symm.trans ((B.central C.id).symm.trans hBC)))

private def coordinates : R →+* (∀ B : Block R, B.idem.Corner) where
  toFun r B := B.proj r
  map_one' := funext fun B => map_one B.proj
  map_mul' x y := funext fun B => map_mul B.proj x y
  map_zero' := funext fun B => map_zero B.proj
  map_add' x y := funext fun B => map_add B.proj x y

private theorem coordinates_injective (hL : P_107.left R) (hR : P_107.right R)
    (hsemi : P_11 R) (hS : P_101.left R) : Function.Injective (coordinates (R := R)) := by
  apply (injective_iff_map_eq_zero coordinates).mpr
  intro r hr
  by_contra hr0
  let J : Ideal R := Ring.socle R ⊓ Ideal.span {r}
  have hLt : J ≠ ⊥ := hS (Ideal.span {r}) (span_singleton_ne_bot hr0)
  have : IsSemisimpleModule R J :=
    IsSemisimpleModule.of_injective (M := ↥(Ring.socle R))
      (Submodule.inclusion (show J ≤ Ring.socle R from inf_le_left))
      (Submodule.inclusion_injective _)
  obtain ⟨I, hIJ, hIs⟩ := (IsSemisimpleModule.eq_bot_or_exists_simple_le J).resolve_left hLt
  have hI : IsAtom I := isSimpleModule_iff_isAtom.mp hIs
  obtain ⟨B, hIB⟩ := exists_block hL hR hsemi hI
  obtain ⟨z, hzI, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI.1
  have hzB := (TauCeti.mem_span_singleton_iff_mul_eq_self B.idem).mp (hIB hzI)
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp ((hIJ hzI).2)
  have hrB : r * B.id = 0 := (B.proj_val r).symm.trans (congrArg (fun t => (t B).val) hr)
  exact hz0 (by rw [← hzB, mul_assoc, hrB, mul_zero])

/-- Coordinates of a corner element vanish in every other central block. -/
private theorem Block.proj_val_of_ne {B C : Block R} (h : B ≠ C) (x : B.idem.Corner) :
    C.proj x.val = 0 := by
  rw [← Corner.val_mul B.idem x, map_mul, Block.proj_id_of_ne h, mul_zero]

/-- An interpolation with cyclic image can be realized by one multiplier. -/
private theorem interpolate (hFI : P_108.left R)
    (hinj : Function.Injective (coordinates (R := R))) (t : ∀ B : Block R, B.idem.Corner)
    {a b : R} (hab : coordinates a * t = coordinates b)
    (ht : ∀ B, t B ∈ Ideal.span {B.proj b}) :
    ∃ c : R, coordinates c = t := by
  classical
  let I : Ideal R :=
    { carrier := {x | ∃ y ∈ Ideal.span {b}, coordinates x * t = coordinates y}
      zero_mem' := ⟨0, Ideal.zero_mem _, by rw [map_zero, zero_mul]⟩
      add_mem' := by
        rintro x x' ⟨y, hy, h⟩ ⟨y', hy', h'⟩
        exact ⟨y+y', Ideal.add_mem _ hy hy', by rw [map_add, map_add, add_mul, h, h']⟩
      smul_mem' := by
        rintro r x ⟨y, hy, h⟩
        exact ⟨r*y, Ideal.mul_mem_left _ _ hy, by rw [smul_eq_mul, map_mul, map_mul, mul_assoc, h]⟩ }
  have hI (x : R) : x ∈ I ↔ ∃ y ∈ Ideal.span {b}, coordinates x * t = coordinates y := Iff.rfl
  have ha : a ∈ I := (hI a).mpr ⟨b, Ideal.mem_span_singleton_self b, hab⟩
  have hB (B : Block R) : B.id ∈ I := by
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp (ht B)
    refine (hI _).mpr ⟨q.val * b, Ideal.mem_span_singleton'.mpr ⟨_, rfl⟩, ?_⟩
    funext C
    change C.proj B.id * t C = C.proj (q.val * b)
    by_cases h : B = C
    · subst C
      have he : B.proj B.id = 1 := B.proj_coe 1
      rw [he, one_mul, map_mul, B.proj_coe, hq]
    · rw [Block.proj_id_of_ne h, zero_mul, map_mul, Block.proj_val_of_ne h, zero_mul]
  choose val hval heq using fun x : I => (hI x.val).mp x.property
  let F : I →ₗ[R] R :=
    { toFun := val
      map_add' := fun x y => hinj (by
        rw [← heq (x+y), map_add, ← heq x, ← heq y, Submodule.coe_add, map_add, add_mul])
      map_smul' := fun r x => hinj (by
        rw [← heq (r • x), RingHom.id_apply, smul_eq_mul, Submodule.coe_smul,
          smul_eq_mul, map_mul, map_mul, mul_assoc, heq x]) }
  have hFb : F ⟨a, ha⟩ = b := hinj ((heq ⟨a, ha⟩).symm.trans hab)
  have hrange : F.range = Ideal.span {b} := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      exact hval x
    · rw [Ideal.span_singleton_le_iff_mem]
      exact ⟨_, hFb⟩
  obtain ⟨c, hc⟩ := (FIInjective.extends_iff_exists_mul F).mp
    (hFI I F (by rw [hrange]; exact Submodule.fg_span_singleton _))
  refine ⟨c, funext fun B => ?_⟩
  have h := congrFun ((heq ⟨B.id, hB B⟩).trans
    (congrArg coordinates (hc B.id (hB B)))) B
  have he : B.proj B.id = 1 := B.proj_coe 1
  change B.proj B.id * t B = B.proj (B.id * c) at h
  rwa [he, one_mul, map_mul, he, one_mul, eq_comm] at h

/-- An arbitrary tuple in an off-diagonal corner lifts by interpolating a cyclic projection. -/
private theorem lift_offDiagonal (hFI : P_108.left R)
    (hinj : Function.Injective (coordinates (R := R))) {e : R} (he : IsIdempotentElem e)
    (t : ∀ B : Block R, B.idem.Corner)
    (hleft : ∀ B, B.proj e * t B = 0) (hright : ∀ B, t B * B.proj e = t B) :
    ∃ y : R, coordinates y = t := by
  let s := coordinates e + t
  obtain ⟨z, hz⟩ := interpolate hFI hinj s (a := e) (b := e) (by
    funext B
    change B.proj e * (B.proj e + t B) = B.proj e
    rw [mul_add, (he.map B.proj).eq, hleft, add_zero]) fun B =>
      mem_span_of_mul_eq (by
        change (B.proj e + t B) * B.proj e = B.proj e + t B
        rw [add_mul, (he.map B.proj).eq, hright])
  exact ⟨z - e, by rw [map_sub, hz, add_sub_cancel_left]⟩

private theorem regular (hFI : P_108.left R)
    (hinj : Function.Injective (coordinates (R := R))) : IsVonNeumannRegular R := by
  classical
  intro a
  have hex (B : Block R) : ∃ x : B.idem.Corner, B.proj a = B.proj a * x * B.proj a := by
    obtain ⟨hs, ha⟩ := B.simpleArtinian
    have : IsSemisimpleRing B.idem.Corner :=
      IsSimpleRing.isSemisimpleRing_iff_isArtinianRing.mpr ha
    exact isVonNeumannRegular_of_isSemisimpleRing _ _
  choose b hb using hex
  let D (B : Block R) := b B * B.proj a
  have hD (B : Block R) : IsIdempotentElem (D B) := by
    change b B * B.proj a * (b B * B.proj a) = b B * B.proj a
    rw [mul_assoc (b B), ← mul_assoc (B.proj a), ← hb]
  obtain ⟨d, hd⟩ := interpolate hFI hinj D (a := a) (b := a) (by
    funext B
    change B.proj a * (b B * B.proj a) = B.proj a
    rw [← mul_assoc, ← hb]) fun B => Ideal.mem_span_singleton'.mpr ⟨b B, rfl⟩
  have hdB (B : Block R) : B.proj d = D B := congrFun hd B
  have hd' : IsIdempotentElem d := by
    apply hinj
    rw [map_mul]
    funext B
    change B.proj d * B.proj d = B.proj d
    rw [hdB, (hD B).eq]
  have hgraphs (B : Block R) :
      ∃ f g : B.idem.Corner, D B * f = f ∧ f * D B = D B ∧ g * f = g ∧ f * g = f ∧
        g * B.proj a = B.proj a ∧ ∀ x, x * B.proj a = 0 → x * g = 0 :=
    graphProjections B.simpleArtinian (by change B.proj a * (b B * B.proj a) = _
                                          rw [← mul_assoc, ← hb]) (hD B).eq ⟨b B, rfl⟩
  choose F G hDF hFD hGF hFG hGa hAnn using hgraphs
  let t (B : Block R) := F B - D B
  obtain ⟨y, hy⟩ := lift_offDiagonal hFI hinj (e := 1-d) (by
    change (1-d)*(1-d) = 1-d
    rw [sub_mul, one_mul, mul_sub, mul_one, hd'.eq, sub_self, sub_zero]) t
    (fun B => by
      change B.proj (1-d) * (F B - D B) = 0
      rw [map_sub, map_one, hdB, sub_mul, one_mul, mul_sub, hDF, (hD B).eq, sub_self])
    (fun B => by
      change (F B - D B) * B.proj (1-d) = F B - D B
      rw [map_sub, map_one, hdB, mul_sub, mul_one, sub_mul, hFD, (hD B).eq, sub_self, sub_zero])
  let f := y + d
  have hf (B : Block R) : B.proj f = F B := by
    have hyB : B.proj y = F B - D B := congrFun hy B
    rw [show f = y+d from rfl, map_add, hyB, hdB, sub_add_cancel]
  obtain ⟨g, hg⟩ := interpolate hFI hinj G (a := f) (b := f) (by
    funext B
    change B.proj f * G B = B.proj f
    rw [hf, hFG]) fun B =>
      mem_span_of_mul_eq (by rw [hf, hGF])
  have hgB (B : Block R) : B.proj g = G B := congrFun hg B
  have hann : ∀ x : R, x * a = 0 → x * g = 0 := by
    intro x hx
    apply hinj
    funext B
    change B.proj (x*g) = B.proj 0
    rw [map_mul, map_zero, hgB]
    exact hAnn B (B.proj x) (by rw [← map_mul, hx, map_zero])
  obtain ⟨c, hc⟩ := (P_95_iff R).mp (T_160 hFI) a g hann
  refine ⟨c, ?_⟩
  rw [← hc]
  apply hinj
  funext B
  change B.proj a = B.proj (g*a)
  rw [map_mul, hgB, hGa]

/-- A disjoint right ideal and an idempotent-generated right ideal remain disjoint in a block. -/
private theorem disjoint_in_block (B : Block R) {K : Ideal Rᵐᵒᵖ} {e : R}
    (he : IsIdempotentElem e) (hK : Disjoint K (Ideal.span {op e})) :
    Disjoint (Ideal.map (RingHom.op B.proj) K) (Ideal.span {op (B.proj e)}) := by
  apply Submodule.disjoint_def.mpr
  intro z hzK hzE
  have aux : Function.Surjective (RingHom.op B.proj) := fun w => by
    obtain ⟨x, hx⟩ := B.proj_surjective w.unop
    exact ⟨op x, by rw [show (RingHom.op B.proj) (op x) = op (B.proj x) from rfl, hx]; rfl⟩
  obtain ⟨w, hw, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ aux).mp hzK
  have hwE : (B.proj e) * (B.proj w.unop) = B.proj w.unop := congrArg unop
    ((TauCeti.mem_span_singleton_iff_mul_eq_self (show IsIdempotentElem (op (B.proj e)) from
      congrArg op (he.map B.proj).eq)).mp hzE)
  have hwE' : e * (w.unop * B.id) = w.unop * B.id := by
    rw [← map_mul] at hwE
    have h := congrArg Subtype.val hwE
    rwa [B.proj_val, B.proj_val, mul_assoc] at h
  have hbigK : op (w.unop * B.id) ∈ K := K.mul_mem_left (op B.id) hw
  have hbigE : op (w.unop * B.id) ∈ Ideal.span {op e} :=
    mem_span_of_mul_eq (congrArg op hwE')
  have hzero := congrArg unop (Submodule.disjoint_def.mp hK _ hbigK hbigE)
  apply unop_injective
  exact Subtype.ext ((B.proj_val _).trans hzero)

private theorem projection_other_side (hFI : P_108.left R)
    (hinj : Function.Injective (coordinates (R := R))) {K : Ideal Rᵐᵒᵖ} {e : R}
    (he : IsIdempotentElem e) (hK : Disjoint K (Ideal.span {op e})) :
    ∃ c : R, c * e = e ∧ ∀ k : Rᵐᵒᵖ, k ∈ K → c * k.unop = 0 := by
  classical
  have hex (B : Block R) : ∃ c : B.idem.Corner,
      c * B.proj e = B.proj e ∧ B.proj e * c = c ∧
        ∀ k : Rᵐᵒᵖ, k ∈ K → c * B.proj k.unop = 0 := by
    let T := B.idem.Corner
    obtain ⟨hs, hart⟩ := B.simpleArtinian
    have : IsSemisimpleRing T := IsSimpleRing.isSemisimpleRing_iff_isArtinianRing.mpr hart
    have hFI' : P_108.left Tᵐᵒᵖ := fun I f _ =>
      Module.Baer.of_injective (Module.injective_of_isSemisimpleRing Tᵐᵒᵖ _) I f
    obtain ⟨c, hcK, hcE⟩ := FIInjective.exists_mul_of_disjoint hFI'
      (disjoint_in_block B he hK) (Submodule.fg_span_singleton _)
    have hce : c.unop * B.proj e = B.proj e :=
      congrArg unop (hcE _ (Ideal.mem_span_singleton_self _))
    refine ⟨B.proj e * c.unop, ?_, ?_, fun k hk => ?_⟩
    · rw [mul_assoc, hce, (he.map B.proj).eq]
    · rw [← mul_assoc, (he.map B.proj).eq]
    · rw [mul_assoc, show c.unop * B.proj k.unop = 0 from
        congrArg unop (hcK _ (Ideal.mem_map_of_mem (RingHom.op B.proj) hk)), mul_zero]
  choose C hCE hEC hCK using hex
  obtain ⟨z, hz⟩ := lift_offDiagonal hFI hinj (e := 1-e) (by
    change (1-e)*(1-e) = 1-e
    rw [sub_mul, one_mul, mul_sub, mul_one, he.eq, sub_self, sub_zero])
    (fun B => C B - B.proj e)
    (fun B => by rw [map_sub, map_one, sub_mul, one_mul, mul_sub, hEC, (he.map B.proj).eq, sub_self])
    (fun B => by
      rw [map_sub, map_one, mul_sub, mul_one, sub_mul, hCE, (he.map B.proj).eq, sub_self, sub_zero])
  let c := z+e
  have hcB (B : Block R) : B.proj c = C B := by
    have hzB : B.proj z = C B - B.proj e := congrFun hz B
    rw [show c = z+e from rfl, map_add, hzB, sub_add_cancel]
  refine ⟨c, hinj (funext fun B => ?_), fun k hk => hinj (funext fun B => ?_)⟩
  · change B.proj (c*e) = B.proj e
    rw [map_mul, hcB, hCE]
  · change B.proj (c*k.unop) = B.proj 0
    rw [map_mul, map_zero, hcB, hCK _ k hk]

/-- On a regular ring, extending projections onto disjoint idempotent ideals
suffices for FI-injectivity. -/
private theorem fi_of_projections {S : Type*} [Ring S] (hreg : IsVonNeumannRegular S)
    (hp : ∀ (K : Ideal S) (e : S), IsIdempotentElem e → Disjoint K (Ideal.span {e}) →
      ∃ c : S, e * c = e ∧ ∀ k ∈ K, k * c = 0) : P_108.left S := by
  intro I α hα
  obtain ⟨e, he, hrange⟩ := exists_isIdempotentElem_span_eq_of_fg hreg α.range hα
  have heR : e ∈ α.range := hrange ▸ Ideal.mem_span_singleton_self e
  obtain ⟨a, ha⟩ := heR
  let x := e • a
  have hx : α x = e := by rw [show x = e • a from rfl, map_smul, ha, smul_eq_mul, he.eq]
  have hex : e * x.val = x.val := by change e * (e * a.val) = e * a.val; rw [← mul_assoc, he.eq]
  let K := FIInjective.kerIdeal α
  have hdisj : Disjoint K (Ideal.span {x.val}) := by
    apply Submodule.disjoint_def.mpr
    intro y hy hy'
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hy'
    obtain ⟨hyI, hy0⟩ := FIInjective.mem_kerIdeal.mp hy
    have hz : α (s • x) = 0 := hy0
    rw [map_smul, hx, smul_eq_mul] at hz
    rw [← hex, ← mul_assoc, hz, zero_mul]
  obtain ⟨p, hpid, _, hpI, hspan⟩ := exists_isIdempotentElem_span_singleton_eq hreg x.val
  obtain ⟨c, hpc, hcK⟩ := hp K p hpid (hspan ▸ hdisj)
  have hp' : p ∈ I := span_singleton_le_iff.mpr x.property hpI
  have hpval : p * α ⟨p, hp'⟩ = α ⟨p, hp'⟩ := by
    have h : p • (⟨p, hp'⟩ : I) = ⟨p, hp'⟩ := Subtype.ext hpid.eq
    exact (α.map_smul p ⟨p, hp'⟩).symm.trans (congrArg α h)
  apply (FIInjective.extends_iff_exists_mul α).mpr
  refine ⟨c * α ⟨p, hp'⟩, fun y hy => ?_⟩
  have hy' : α ⟨y, hy⟩ ∈ Ideal.span {e} := hrange ▸ LinearMap.mem_range_self α ⟨y, hy⟩
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hy'
  have hK : (y - s * x.val) ∈ K := by
    apply FIInjective.mem_kerIdeal.mpr
    refine ⟨I.sub_mem hy (I.mul_mem_left _ x.property), ?_⟩
    change α (⟨y, hy⟩ - s • x) = 0
    rw [map_sub, map_smul, hx, smul_eq_mul, hs, sub_self]
  have hxc : x.val * c = x.val := by
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp
      (hspan ▸ Ideal.mem_span_singleton_self x.val : x.val ∈ Ideal.span ({p} : Set S))
    rw [← hr, mul_assoc, hpc]
  have hyc := hcK _ hK
  rw [sub_mul, mul_assoc s, hxc, sub_eq_zero] at hyc
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp
    (hspan ▸ Ideal.mem_span_singleton_self x.val : x.val ∈ Ideal.span ({p} : Set S))
  have hxval : x.val * α ⟨p, hp'⟩ = e := by
    rw [← hr, mul_assoc, hpval, ← hx, ← smul_eq_mul, ← map_smul]
    exact congrArg α (Subtype.ext hr)
  rw [← mul_assoc, hyc, mul_assoc, hxval, hs]

/-- Left FI-injectivity interpolates the block projections and gives regularity and right FI. -/
theorem regular_and_rightFI (hFI : P_108.left R) (hR : P_107.right R)
    (hsemi : P_11 R) (hS : P_101.left R) : P_14 R ∧ P_108.right R := by
  have hL : P_107.left R := fun I f hf => hFI I f (FIInjective.fg_of_isSimpleModule hf)
  have hinj := coordinates_injective hL hR hsemi hS
  have hreg := regular hFI hinj
  refine ⟨hreg, fi_of_projections ((P_14.symmetric_iff R).mp hreg) fun K e he hK => ?_⟩
  have he' : IsIdempotentElem e.unop := congrArg unop he.eq
  obtain ⟨c, hc, hcK⟩ := projection_other_side hFI hinj (e := e.unop) he' hK
  exact ⟨op c, congrArg op hc, fun k hk => congrArg op (hcK k hk)⟩

end DartLean.SimpleInjectiveBlocks
