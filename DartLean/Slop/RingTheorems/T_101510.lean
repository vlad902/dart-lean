module

public import DartLean.Slop.RingProperties.P_31.Def
public import DartLean.Slop.Radicals.Levitzki
public import DartLean.Slop.QuasiFrobenius.NakayamaKasch
public import DartLean.Slop.Regular.OrthogonalLiftRegular
public import DartLean.Slop.Regular.FisherSniderPrimeFactors
public import DartLean.Slop.Socle.MarkovMaxPICoreLocal
public import DartLean.Slop.RingTheorems.T_153
public import DartLean.Slop.RingTheorems.T_214
public import DartLean.Slop.RingTheorems.T_387
public import DartLean.Slop.RingTheorems.T_577
public import DartLean.Slop.RingTheorems.T_68
public import DartLean.Slop.QuasiFrobenius.CountableCogeneratorMax
public import DartLean.Slop.Socle.VRingSimpleInjective
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Geometry.Convex.ConvexSpace.Defs

/-! # Countable cogenerator rings with regular top

For the left-cogenerator orientation, the same-side max theorem first gives left T-nilpotence.
Fisher–Snider's primitivity criterion and the countable size of simple injective hulls show
that every prime regular quotient is simple Artinian. Baer's criterion then gives the
right max property of the top.

To prove right T-nilpotence, take a quotient maximal among those preserving all nonzero
reversed prefixes of a radical word. The ideal annihilated by the radical on the right
contains a tail of the prefixes. The quotient of the top acting faithfully on that ideal
is prime, as regularity supplies a common idempotent acting as the identity on any two
elements of a two-sided ideal. A fixed simple type of this simple Artinian quotient
restricts the tail's detectors to finitely many injective hulls. The hulls have uniformly
bounded radical depth by Levitzki's theorem on the finite sum of accessible hulls.
The T-nilpotent lifting theorem gives the opposite-side max property.

The stronger conclusion of strong π-regularity follows from Fisher–Snider's prime-factor
criterion. T-nilpotence puts the radical in every prime ideal, so every prime factor is
regular and hence simple Artinian. No published source for the combined
implication is known.
-/

@[expose] public section

universe u

namespace DartLean
namespace CountCogOppositeMax

open CogenSemilocal CountCogMax
open scoped BigOperators

variable {R : Type u} [Ring R]

omit [Ring R] in
private theorem cardinal_lt_continuum [Countable R] :
    Cardinal.mk R < 2 ^ Cardinal.aleph0 :=
  (Cardinal.mk_le_aleph0_iff.mpr inferInstance).trans_lt (Cardinal.cantor _)

private theorem exists_hull_map (hcog : P_102.left R) {M : Type*} [AddCommGroup M] [Module R M]
    {x : M} (hx : x ≠ 0) :
    ∃ (m : Ideal R) (I : Submodule R R) (f u : R), m.IsMaximal ∧ HullData m I f u ∧
      ∃ g : M →ₗ[R] I, g x ≠ 0 := by
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal (Ideal.torsionOf R M x)
    (by rwa [Ne, Ideal.torsionOf_eq_top_iff])
  obtain ⟨I, f, u, hD⟩ := exists_hullData hcog hm
  obtain ⟨g, hg⟩ := exists_linearMap_apply_eq (Module.Baer.of_injective hD.injective)
    x (⟨u, hD.u_mem⟩ : I) (fun r hr => Subtype.ext ((hD.ann r).2
      (hle ((Ideal.mem_torsionOf_iff _ _).2 hr))))
  exact ⟨m, I, f, u, hm, hD, g, fun h => hD.u_ne_zero hm (congrArg Subtype.val (hg.symm.trans h))⟩

private theorem quotientSemisimpleOfPrimitive [Countable R] (hcog : P_102.left R)
    (K : Ideal R) [K.IsTwoSided] (hreg : IsVonNeumannRegular (R ⧸ K))
    (hprim : P_74.left (R ⧸ K)) : IsSemisimpleRing (R ⧸ K) := by
  let B := R ⧸ K
  obtain ⟨V, _, _, hV, hfaith⟩ := hprim
  let _ : Module R V := Module.compHom V (Ideal.Quotient.mk K)
  have : RingHomSurjective (Ideal.Quotient.mk K) := ⟨Ideal.Quotient.mk_surjective⟩
  let j : V →ₛₗ[Ideal.Quotient.mk K] V :=
    { toFun := id, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have : IsSimpleModule R V := (j.isSimpleModule_iff_of_bijective Function.bijective_id).2 hV
  have : Nontrivial V := IsSimpleModule.nontrivial R V
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  obtain ⟨m, I, f, u, hm, hD, g, hg⟩ := exists_hull_map hcog hx
  have hginj : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot]
    refine (eq_bot_or_eq_top g.ker).resolve_right fun h => hg ?_
    exact show x ∈ g.ker from h ▸ Submodule.mem_top
  let T : Submodule R I :=
    { carrier := {v | ∀ a ∈ K, a • v = 0}
      zero_mem' := fun _ _ => smul_zero _
      add_mem' := fun hx hy a ha => by rw [smul_add, hx a ha, hy a ha, add_zero]
      smul_mem' := fun b v hv a ha => by
        rw [smul_smul]
        exact hv (a * b) (K.mul_mem_right b ha) }
  have hT : Module.IsTorsionBySet R T (K : Set R) :=
    fun ⟨v, hv⟩ ⟨a, ha⟩ => Subtype.ext (hv a ha)
  let _ : Module B T := hT.module
  let g' : V →ₗ[R] T := g.codRestrict T fun v =>
    fun a ha => by
      rw [← map_smul]
      change g (Ideal.Quotient.mk K a • v) = 0
      rw [(Ideal.Quotient.eq_zero_iff_mem).2 ha, zero_smul, map_zero]
  let gB : V →ₗ[B] T :=
    { toFun := g'
      map_add' := g'.map_add
      map_smul' := fun b v => by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective b
        exact g'.map_smul r v }
  have hBaer : Module.Baer B T := by
    intro L t
    let _ : Module R B := Module.compHom B (Ideal.Quotient.mk K)
    let _ : Module R L := Module.compHom L (Ideal.Quotient.mk K)
    let incl : L →ₗ[R] B :=
      { toFun := Subtype.val, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    let map : L →ₗ[R] I :=
      { toFun := fun x => t x
        map_add' := fun x y => congrArg Subtype.val (t.map_add x y)
        map_smul' := fun r x => congrArg Subtype.val (t.map_smul (Ideal.Quotient.mk K r) x) }
    obtain ⟨F, hF⟩ := (Module.Baer.of_injective hD.injective).extension_property incl
      Subtype.val_injective map
    have hFT (b : B) : F b ∈ T :=
      fun a ha => by
        rw [← map_smul]
        change F (Ideal.Quotient.mk K (a : R) • b) = 0
        rw [(Ideal.Quotient.eq_zero_iff_mem).2 ha, zero_smul, map_zero]
    let G : B →ₗ[B] T :=
      { toFun := fun b => ⟨F b, hFT b⟩
        map_add' := fun a b => Subtype.ext (F.map_add a b)
        map_smul' := fun a b => by
          obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
          exact Subtype.ext (F.map_smul r b) }
    exact ⟨G, fun b hb => Subtype.ext (DFunLike.congr_fun hF ⟨b, hb⟩)⟩
  apply OrthLift.isSemisimpleRing_of_orthogonallyFinite hreg
  rintro ⟨e, he, hne⟩
  have hwit (i : ℕ) : ∃ y ∈ (Submodule.span B {e i} : Submodule B B), ∃ v : T, y • v ≠ 0 := by
    have : FaithfulSMul B V := hfaith
    obtain ⟨v, hv⟩ : ∃ v : V, e i • v ≠ 0 := by
      by_contra! h
      exact hne i (eq_of_smul_eq_smul (α := V) fun v => by rw [h v, zero_smul])
    refine ⟨e i, Submodule.mem_span_singleton_self _, gB v, ?_⟩
    rw [← map_smul]
    exact fun h => hv (hginj (by exact congrArg Subtype.val h |>.trans g.map_zero.symm))
  obtain ⟨F, hF⟩ := MaxRingIND.exists_injective_set_of_baer hBaer LinearMap.id
    Function.surjective_id _ (MaxRingIND.iSupIndep_span_of_orthogonalIdempotents he) hwit
  exact false_of_injective hF (Subtype.val_injective.comp Subtype.val_injective)
    cardinal_lt_continuum

theorem quotientSemisimpleOfPrime [Countable R] (hcog : P_102.left R)
    (K : Ideal R) [K.IsTwoSided] [Nontrivial (R ⧸ K)]
    (hreg : IsVonNeumannRegular (R ⧸ K)) (hp : P_9 (R ⧸ K)) :
    IsSemisimpleRing (R ⧸ K) :=
  quotientSemisimpleOfPrimitive hcog K hreg
    (T_577_left ⟨Ideal.Quotient.mk_surjective.countable, hp, hreg⟩)

private theorem semisimpleOfPrimeImage [Countable R] (hcog : P_102.left R)
    {B : Type u} [Ring B] [Nontrivial B] (f : R →+* B) (hf : Function.Surjective f)
    (hreg : IsVonNeumannRegular B) (hprime : P_9 B) : IsSemisimpleRing B := by
  let e := RingHom.quotientKerEquivOfSurjective hf
  have : Nontrivial (R ⧸ RingHom.ker f) := e.symm.injective.nontrivial
  have := quotientSemisimpleOfPrime hcog (RingHom.ker f)
    (P_14.well_defined e.symm hreg) (P_9.well_defined e.symm hprime)
  exact e.isSemisimpleRing

private theorem topMax [Countable R] (hcog : P_102.left R) (hreg : P_31 R) :
    P_148.right (R ⧸ Ring.jacobson R) := by
  let A := (R ⧸ Ring.jacobson R)ᵐᵒᵖ
  let p : Rᵐᵒᵖ →+* A := RingHom.op (Ideal.Quotient.mk _)
  have hp : Function.Surjective p := fun a => by
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective a.unop
    exact ⟨MulOpposite.op r, congrArg MulOpposite.op hr⟩
  have hregA : IsVonNeumannRegular A := P_14.symmetric hreg
  apply T_387
  intro M _ _
  refine sInf_coatoms_eq_bot_of_baer_quotient (fun J hJ => ?_) M
  let V := A ⧸ J
  set P := Module.annihilator A V
  let B := A ⧸ P
  let mk := Ideal.Quotient.mk P
  have : IsSimpleModule A V := (isSimpleModule_iff_isCoatom).mpr hJ.out
  have : Nontrivial V := IsSimpleModule.nontrivial A V
  let _ : Module B V := Module.quotientAnnihilator
  have : RingHomSurjective mk := ⟨Ideal.Quotient.mk_surjective⟩
  have hs : IsSimpleModule B V :=
    (LinearMap.isSimpleModule_iff_of_bijective
      (Module.isTorsionBySet_annihilator A V).semilinearMap Function.bijective_id).mp inferInstance
  have hfaith : FaithfulSMul B V := by
    refine ⟨fun {a b} hab => ?_⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    refine Ideal.Quotient.eq.mpr (Module.mem_annihilator.mpr fun v => ?_)
    have := hab v
    change a • v = b • v at this
    rw [sub_smul, this, sub_self]
  have : Nontrivial B := by
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact nontrivial_of_ne 0 1 (fun hz : (0 : B) = 1 => hv (by simpa using congrArg (· • v) hz.symm))
  have hpB : P_9 B := T_68 (Or.inl ⟨V, inferInstance, inferInstance, hs, hfaith⟩)
  have hregB : IsVonNeumannRegular B := by
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, hb⟩ := hregA a
    exact ⟨mk b, by simpa only [map_mul] using congrArg mk hb⟩
  let e := RingEquiv.opOp R
  let q : R →+* Bᵐᵒᵖ := (RingHom.op (mk.comp p)).comp e.toRingHom
  have hq : Function.Surjective q := by
    intro b
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective b.unop
    obtain ⟨r, hr⟩ := hp a
    exact ⟨e.symm (MulOpposite.op r), by
      change MulOpposite.op (mk (p (e (e.symm (MulOpposite.op r))).unop)) = b
      rw [e.apply_symm_apply, MulOpposite.unop_op, hr, ha, MulOpposite.op_unop]⟩
  have : IsSemisimpleRing B := isSemisimpleRing_mulOpposite_iff.mp
    (semisimpleOfPrimeImage hcog q hq (P_14.symmetric hregB) (P_9.symmetric hpB))
  intro L g
  obtain ⟨e, he, hspan⟩ := IsSemisimpleRing.ideal_eq_span_idempotent (Ideal.map mk L)
  have heL : e ∈ Ideal.map mk L := hspan ▸ Ideal.mem_span_singleton_self e
  obtain ⟨l₀, hl₀, rfl⟩ :=
    (Ideal.mem_map_iff_of_surjective mk Ideal.Quotient.mk_surjective).mp heL
  refine ⟨LinearMap.toSpanSingleton A _ (g ⟨l₀, hl₀⟩), fun x hx => ?_⟩
  have hxP : x - x * l₀ ∈ P := by
    have hmx : mk x ∈ Ideal.span {mk l₀} := hspan ▸ Ideal.mem_map_of_mem mk hx
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hmx
    rw [← Ideal.Quotient.eq_zero_iff_mem, show Ideal.Quotient.mk P = mk from rfl, map_sub, map_mul,
      ← hc, mul_assoc, he.eq, sub_self]
  set z : L := ⟨x, hx⟩ - x • ⟨l₀, hl₀⟩ with hz
  have hzval : (z : A) = x - x * l₀ := by simp [hz]
  have hgz : g z = 0 := by
    obtain ⟨y, hy⟩ := hregA (z : A)
    have hzy : (z : A) * y ∈ P := Ideal.mul_mem_right _ _ (hzval ▸ hxP)
    have hzz : ((z : A) * y) • z = z := Subtype.ext (by
      rw [Submodule.coe_smul, smul_eq_mul]; exact hy.symm)
    rw [← hzz, map_smul]
    exact Module.mem_annihilator.mp hzy _
  have hsplit : (⟨x, hx⟩ : L) = z + x • ⟨l₀, hl₀⟩ := by rw [hz, sub_add_cancel]
  rw [hsplit, map_add, hgz, zero_add, map_smul, LinearMap.toSpanSingleton_apply]

private theorem exists_family_hull_map
    {I : SimpleClass R → Submodule R R} {f u : SimpleClass R → R}
    (hD : ∀ c, HullData c.rep (I c) (f c) (u c)) {M : Type*} [AddCommGroup M] [Module R M]
    {x : M} (hx : x ≠ 0) : ∃ c, ∃ g : M →ₗ[R] I c, g x ≠ 0 := by
  obtain ⟨p, hp, hle⟩ := Ideal.exists_le_maximal (Ideal.torsionOf R M x)
    (by rwa [Ne, Ideal.torsionOf_eq_top_iff])
  let c := SimpleClass.mk p hp
  obtain ⟨e⟩ := SimpleClass.mk_eq_mk.1 (SimpleClass.mk_rep c)
  obtain ⟨v, hv, hann⟩ := (hD c).exists_elt e.symm
  obtain ⟨g, hg⟩ := exists_linearMap_apply_eq (Module.Baer.of_injective (hD c).injective) x
    (⟨v, hv⟩ : I c) (fun r hr => Subtype.ext ((hann r).2
      (hle ((Ideal.mem_torsionOf_iff _ _).2 hr))))
  refine ⟨c, g, fun hz => ?_⟩
  have hzv : v = 0 := congrArg Subtype.val (hg.symm.trans hz)
  exact hp.ne_top (((Ideal.eq_top_iff_one p).2) ((hann 1).1 (by rw [hzv, mul_zero])))

private theorem hullsIndependent {I : SimpleClass R → Submodule R R} {f u : SimpleClass R → R}
    (hD : ∀ c, HullData c.rep (I c) (f c) (u c)) :
    iSupIndep I :=
  iSupIndep_hulls (ms := SimpleClass.rep) SimpleClass.rep_isMaximal hD fun i j hij =>
    ⟨fun e => hij <| by
      rw [← SimpleClass.mk_rep i, ← SimpleClass.mk_rep j]
      exact SimpleClass.mk_eq_mk.2 ⟨e⟩⟩

private theorem finiteIncoming [Countable R]
    {I : SimpleClass R → Submodule R R} {f u : SimpleClass R → R}
    (hD : ∀ c, HullData c.rep (I c) (f c) (u c)) (c₀ : SimpleClass R) :
    Set.Finite {c : SimpleClass R | ∃ y ∈ I c₀, f c * y ≠ 0} := by
  by_contra hinf
  let n := Set.Infinite.natEmbedding _ hinf
  have hind : iSupIndep (fun k => I (n k).val) :=
    (hullsIndependent hD).comp (Subtype.val_injective.comp n.injective)
  have hwit (k : ℕ) : ∃ x ∈ I (n k).val, ∃ y : I c₀, x • y ≠ 0 := by
    obtain ⟨y, hy, h⟩ := (n k).property
    exact ⟨f (n k).val, (hD _).f_mem, ⟨y, hy⟩, fun hz => h (congrArg Subtype.val hz)⟩
  obtain ⟨F, hF⟩ := MaxRingIND.exists_injective_set_of_baer
    (Module.Baer.of_injective (hD c₀).injective) LinearMap.id Function.surjective_id _ hind hwit
  exact false_of_injective hF Subtype.val_injective cardinal_lt_continuum

private theorem cornerNoetherian {e : R} (he : IsIdempotentElem e)
    (hNoeth : IsNoetherian R ↥(Ideal.span ({e} : Set R))) : IsNoetherianRing he.Corner := by
  let Q := (Ideal.span ({e} : Set R) : Submodule R R)
  let map : Ideal he.Corner → Submodule R Q := fun K =>
    Submodule.span R {x : Q | ∃ q ∈ K, q.val = x.val}
  have mem_map (K : Ideal he.Corner) (q : he.Corner) :
      (⟨q.val, (TauCeti.mem_span_singleton_iff_mul_eq_self he).2 (Corner.val_mul he q)⟩ : Q) ∈ map K
        ↔ q ∈ K := by
    constructor
    · intro h
      have hle : map K ≤ Submodule.comap Q.subtype (Corner.toIdeal he K : Submodule R R) := by
        apply Submodule.span_le.2
        rintro x ⟨y, hy, heq⟩
        change x.val ∈ Corner.toIdeal he K
        rw [← heq]
        exact Corner.val_mem_toIdeal he K hy
      exact Corner.mem_of_val_mem_toIdeal he K (hle h)
    · exact fun h => Submodule.subset_span ⟨q, h, rfl⟩
  let emb : Ideal he.Corner ↪o Submodule R Q :=
    OrderEmbedding.ofMapLEIff map (fun K L => ⟨fun h q hq => (mem_map L q).1 (h ((mem_map K q).2 hq)),
      fun h => Submodule.span_mono (by rintro _ ⟨q, hq, heq⟩; exact ⟨q, h hq, heq⟩)⟩)
  let : WellFoundedGT (Submodule R Q) := isNoetherian_iff.mp hNoeth
  exact isNoetherian_iff.mpr emb.wellFoundedGT

private theorem hullBound [Countable R] (hcog : P_102.left R) (hT : P_97.left R)
    {I : SimpleClass R → Submodule R R} {f u : SimpleClass R → R}
    (hD : ∀ c, HullData c.rep (I c) (f c) (u c)) (c₀ : SimpleClass R) :
    ∃ d : ℕ, ∀ a : List R, (∀ x ∈ a, x ∈ Ring.jacobson R) → d ≤ a.length →
      ∀ x ∈ I c₀, a.prod * x = 0 := by
  classical
  let C := {c : SimpleClass R | ∃ t ∈ I c, f c₀ * t ≠ 0}
  let : Fintype C := (finite_classes hcog cardinal_lt_continuum hD (hD c₀) c₀.rep_isMaximal).fintype
  let Q : Submodule R R := ⨆ c : C, I c.val
  let L := DFinsupp.lsum ℕ (fun c : C => (I c.val).subtype)
  have hL : Function.Injective L :=
    ((hullsIndependent hD).comp (show Function.Injective (Subtype.val : C → SimpleClass R) from
      Subtype.val_injective)).dfinsupp_lsum_injective
  let linearEquiv : (∀ c : C, I c.val) ≃ₗ[R] Q :=
    (DFinsupp.linearEquivFunOnFintype (R := R)).symm.trans
      ((LinearEquiv.ofInjective L hL).trans
        (LinearEquiv.ofEq _ _ (Submodule.iSup_eq_range_dfinsupp_lsum _).symm))
  let (c : C) : Module.Injective R (I c.val) := (hD c.val).injective
  let (c : C) : IsNoetherian R (I c.val) := isNoetherian_hull hcog cardinal_lt_continuum hD c.val
  have hQ : Module.Injective R Q :=
    injective_of_linearEquiv linearEquiv (Module.Injective.pi R _)
  have hQN : IsNoetherian R Q := isNoetherian_of_linearEquiv linearEquiv
  obtain ⟨p, hp⟩ := (Module.Baer.of_injective hQ).extension_property Q.subtype
    Subtype.val_injective (LinearMap.id : Q →ₗ[R] Q)
  let e : R := p 1
  have hp' (r : R) : (p r : R) = r * e := by
    conv_lhs => rw [← mul_one r, ← smul_eq_mul, map_smul]
    rfl
  have hfix (r : R) (hr : r ∈ Q) : r * e = r :=
    (hp' r).symm.trans (congrArg Subtype.val (DFunLike.congr_fun hp ⟨r, hr⟩))
  have heQ : e ∈ Q := (p 1).property
  have he : IsIdempotentElem e := hfix e heQ
  have hQR : Q = (Ideal.span ({e} : Set R) : Submodule R R) :=
    le_antisymm (fun r hr => (TauCeti.mem_span_singleton_iff_mul_eq_self he).2 (hfix r hr))
      (Submodule.span_singleton_le_iff_mem e Q |>.2 heQ)
  let : IsNoetherianRing he.Corner := cornerNoetherian he (hQR ▸ hQN)
  let J : Ideal he.Corner :=
    { carrier := {x | x.val ∈ Ring.jacobson R}
      zero_mem' := (Ring.jacobson R).zero_mem
      add_mem' := (Ring.jacobson R).add_mem
      smul_mem' := fun c _ hx => (Ring.jacobson R).mul_mem_left c.val hx }
  let : J.IsTwoSided := ⟨fun c hm => (Ring.jacobson R).mul_mem_right c.val hm⟩
  obtain ⟨d, hd⟩ := Levitzki.isNilpotent_of_nil J fun a ha => by
    have haR : a.val ∈ Ring.jacobson R := ha
    obtain ⟨k, hk⟩ := T_153_of_left hT a.val haR
    refine ⟨k+1, Subtype.ext ?_⟩
    have hpow (n : ℕ) : (a ^ (n+1)).val = a.val ^ (n+1) := by
      induction n with
      | zero => simp
      | succ n ih =>
        calc
          (a ^ (n+1+1)).val = (a ^ (n+1)).val * a.val := by rw [pow_succ]; rfl
          _ = a.val ^ (n+1) * a.val := by rw [ih]
          _ = a.val ^ (n+1+1) := (pow_succ _ _).symm
    rw [hpow, pow_succ, hk, zero_mul]
    rfl
  have hbound : ∀ a : List R, (∀ x ∈ a, x ∈ Ring.jacobson R) →
      ∀ (c : C) (y x : R), y ∈ I c.val → f c₀ * y = y → x ∈ I c₀ →
        a.prod * x * y ≠ 0 → ∃ w : List he.Corner, w.length = a.length ∧
          (∀ j ∈ w, j ∈ J) ∧ x * y * w.prod.val ≠ 0 := by
    intro a
    induction a with
    | nil =>
      intro _ c y x hy _ _ hne
      refine ⟨[], rfl, by simp, ?_⟩
      change x * y * e ≠ 0
      rw [mul_assoc, hfix y (Submodule.mem_iSup_of_mem c hy)]
      simpa using hne
    | cons a as ih =>
      intro ha c y x hy hfy hx hne
      let z : R := as.prod * x * y
      have hz : z ∈ I c.val := (I c.val).smul_mem (as.prod * x) hy
      let S := Submodule.span R ({(⟨u c.val, (hD c.val).u_mem⟩ : I c.val)} : Set (I c.val))
      have hnot : (⟨z, hz⟩ : I c.val) ∉ S := by
        intro hzS
        obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hzS
        have hr' : r * u c.val = z := congrArg Subtype.val hr
        have hkill : a * z = 0 := by
          have : c.val.rep.IsMaximal := c.val.rep_isMaximal
          rw [← hr', ← mul_assoc, (hD c.val).ann]
          exact Ring.jacobson_le_of_isMaximal _ ((Ring.jacobson R).mul_mem_right _ (ha a (by simp)))
        exact hne (by simpa only [List.prod_cons, z, mul_assoc] using hkill)
      have hzero : S.mkQ ⟨z, hz⟩ ≠ 0 := fun h => hnot ((Submodule.Quotient.mk_eq_zero _).1 h)
      obtain ⟨ce, g, hg⟩ := exists_family_hull_map hD hzero
      let v := g.comp S.mkQ
      let t : R := v ⟨f c.val, (hD c.val).f_mem⟩
      have hv (r : I c.val) : (v r : R) = r.val * t := by
        have hrf : r = r.val • (⟨f c.val, (hD c.val).f_mem⟩ : I c.val) :=
          Subtype.ext ((hD c.val).mul_f r.val r.property).symm
        conv_lhs => rw [hrf, map_smul]
        rfl
      have ht : t ∈ Ring.jacobson R := by
        apply (hD c.val).mem_jacobson (hv ⟨_, (hD c.val).f_mem⟩).symm
        rw [← hv ⟨_, (hD c.val).u_mem⟩]
        change (g (S.mkQ _) : R) = 0
        rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2
          (Submodule.mem_span_singleton_self _), map_zero]
        rfl
      have htI : t ∈ I ce := (v _).property
      have hzt : z * t ≠ 0 := by
        rw [← hv ⟨z, hz⟩]
        exact fun heq => hg (Subtype.ext heq)
      have hyn : y * t ≠ 0 := by
        intro hh
        exact hzt (by rw [show z * t = (as.prod * x) * (y * t) from mul_assoc _ _ _, hh, mul_zero])
      have hyt : y * t ∈ I ce := (I ce).smul_mem y htI
      have hfyt : f c₀ * (y * t) = y * t := by rw [← mul_assoc, hfy]
      let ce' : C := ⟨ce, ⟨y * t, hyt, by simpa only [hfyt] using hyn⟩⟩
      let j := Corner.proj he t
      have hj : j ∈ J := (Ring.jacobson R).mul_mem_right _ ((Ring.jacobson R).mul_mem_left _ ht)
      have hyj : y * j.val = y * t := by
        change y * (e * t * e) = y * t
        rw [← mul_assoc, ← mul_assoc, hfix y (Submodule.mem_iSup_of_mem c hy),
          hfix (y*t) (Submodule.mem_iSup_of_mem ce' hyt)]
      obtain ⟨w, hw, hmem, hn⟩ := ih (fun t ht => ha t (by simp [ht])) ce' (y*t) x hyt hfyt hx
        (by simpa only [z, mul_assoc] using hzt)
      refine ⟨j :: w, by simp [hw], fun t ht => ?_, ?_⟩
      · rcases List.mem_cons.mp ht with h | h
        · exact h ▸ hj
        · exact hmem t h
      · change x * y * (j.val * w.prod.val) ≠ 0
        rw [← mul_assoc, mul_assoc x y, hyj]
        exact hn
  refine ⟨d, fun a ha hda x hx => ?_⟩
  by_contra hnonzero
  have hfc₀ : f c₀ ≠ 0 := (hD c₀).f_ne_zero c₀.rep_isMaximal
  let c : C := ⟨c₀, f c₀, (hD c₀).f_mem, by rwa [(hD c₀).idem]⟩
  obtain ⟨w, hlen, hmem, hn⟩ := hbound a ha c (f c₀) x (hD c₀).f_mem (hD c₀).idem hx
    (by rwa [mul_assoc, (hD c₀).mul_f x hx])
  have hpow : ∀ w : List he.Corner, (∀ j ∈ w, j ∈ J) → w.prod ∈ J ^ w.length := by
    intro w
    induction w with
    | nil => intro _; rw [List.prod_nil, List.length_nil, Submodule.pow_zero, Ideal.one_eq_top]; trivial
    | cons b w ih =>
      intro h
      rw [List.length_cons, Ideal.IsTwoSided.pow_succ, List.prod_cons]
      exact Ideal.mul_mem_mul (h b (by simp)) (ih (fun j hj => h j (by simp [hj])))
  have hmem := Ideal.pow_le_pow_right (show d ≤ w.length by rwa [hlen]) (hpow w hmem)
  have hz : w.prod = 0 := (Ideal.mem_bot).1 ((hd.trans Ideal.zero_eq_bot) ▸ hmem)
  exact hn (by rw [hz]; simp)

private theorem exists_quotient_retaining_path {b : ℕ → R} (hb : ∀ n, b n ≠ 0) :
    ∃ (K : Ideal R) (_ : K.IsTwoSided), (∀ n, b n ∉ K) ∧
      ∀ (H : Ideal R) [H.IsTwoSided], K < H → ∃ n, b n ∈ H := by
  classical
  let S := {K : Ideal R | K.IsTwoSided ∧ ∀ n, b n ∉ K}
  have hbot : (⊥ : Ideal R) ∈ S := ⟨inferInstance, fun n => by simpa using hb n⟩
  obtain ⟨K, _, hmax⟩ := zorn_le_nonempty₀ S (fun c hcs hch z hz => by
    have hdir := hch.directedOn
    have hmem : ∀ {x}, x ∈ sSup c ↔ ∃ I ∈ c, x ∈ I := fun {_} =>
      Submodule.mem_sSup_of_directed ⟨z, hz⟩ hdir
    have htwo : (sSup c).IsTwoSided := ⟨fun r hx => by
      obtain ⟨I, hI, hxI⟩ := hmem.1 hx
      have := (hcs hI).1
      exact le_sSup hI (I.mul_mem_right r hxI)⟩
    refine ⟨sSup c, ⟨htwo, fun n hn => ?_⟩, fun _ => le_sSup⟩
    obtain ⟨I, hI, hnI⟩ := hmem.1 hn
    exact (hcs hI).2 n hnI) ⊥ hbot
  refine ⟨K, hmax.1.1, hmax.1.2, fun H htwo hlt => ?_⟩
  by_contra! h
  exact hlt.not_ge (hmax.2 ⟨htwo, h⟩ hlt.le)

private theorem annihilatorRightNonzero (hT : P_97.left R)
    {C : Type u} [Ring C] [Nontrivial C] (p : R →+* C) :
    ∃ x : C, x ≠ 0 ∧ ∀ j ∈ Ring.jacobson R, x * p j = 0 := by
  by_contra! h
  choose a ha ha' using fun x : {x : C // x ≠ 0} => h x.val x.property
  let next (x : {x : C // x ≠ 0}) : {x : C // x ≠ 0} := ⟨x.val * p (a x), ha' x⟩
  let s : ℕ → {x : C // x ≠ 0} := fun n => next^[n] ⟨1, one_ne_zero⟩
  let g : ℕ → R := fun n => a (s n)
  have hs : ∀ n, (s (n+1)).val = p (NakayamaKasch.fwdProd g n) := by
    intro n
    induction n with
    | zero =>
      change (1 : C) * p (g 0) = p (g 0)
      rw [one_mul]
    | succ n ih =>
      change (s (n+2)).val = p (NakayamaKasch.fwdProd g n * g (n+1))
      rw [map_mul, ← ih]
      have hs' : s (n+2) = next (s (n+1)) := by simp only [s, Function.iterate_succ_apply']
      rw [hs']
  obtain ⟨n, hn⟩ := hT g (fun n => ha (s n))
  exact (s (n+1)).property (by rw [hs, NakayamaKasch.fwdProd_eq_prod, hn, map_zero])

private theorem primeOfFaithfulPath
    {C B : Type u} [Ring C] [Ring B] (p : R →+* C) (q : R →+* B)
    (hp : Function.Surjective p) (hq : Function.Surjective q)
    (L : Ideal C) [L.IsTwoSided]
    (hreg : IsVonNeumannRegular B)
    (hker : ∀ r : R, q r = 0 ↔ ∀ x ∈ L, x * p r = 0)
    (b : ℕ → C) (hb : ∀ n, b n ≠ 0)
    (hpath : ∀ (U : Ideal C) [U.IsTwoSided], U ≠ ⊥ → ∃ n, b n ∈ U)
    (hmono : ∀ (U : Ideal C) [U.IsTwoSided] {n m : ℕ}, n ≤ m → b n ∈ U → b m ∈ U) :
    P_9 B := by
  classical
  have hrel {r s : R} (hrs : q r = q s) {x : C} (hx : x ∈ L) : x * p r = x * p s := by
    have hq0 : q (r-s) = 0 := by rw [map_sub, hrs, sub_self]
    have hz := (hker _).1 hq0 x hx
    rwa [map_sub, mul_sub, sub_eq_zero] at hz
  let supported (U : TwoSidedIdeal B) : Ideal C :=
    { carrier := {x | x ∈ L ∧ ∃ r : R, q r ∈ U ∧ x * p r = x}
      zero_mem' := ⟨L.zero_mem, 0, by simp, zero_mul _⟩
      add_mem' := by
        rintro x y ⟨hx, r, hr, hxr⟩ ⟨hy, s, hs, hys⟩
        obtain ⟨e, he, heq⟩ := exists_isIdempotentElem_span_eq_of_fg hreg
          (Ideal.span {q r, q s}) (Submodule.fg_span (Set.toFinite _))
        obtain ⟨t, ht⟩ := hq e
        have htU : q t ∈ U := by
          rw [ht]
          apply (show Ideal.span {q r, q s} ≤ U.asIdeal from Ideal.span_le.2 (by
            rintro z (rfl | rfl)
            · exact hr
            · exact hs))
          rw [heq]
          exact Ideal.mem_span_singleton_self _
        have htfix (a : R) (ha : q a ∈ ({q r, q s} : Set B)) : q a * e = q a :=
          (TauCeti.mem_span_singleton_iff_mul_eq_self he).1 (heq ▸ Ideal.subset_span ha)
        refine ⟨L.add_mem hx hy, t, htU, ?_⟩
        rw [add_mul]
        congr 1
        · calc
            x * p t = (x * p r) * p t := congrArg (· * p t) hxr.symm
            _ = x * p (r*t) := by rw [map_mul, mul_assoc]
            _ = x := (hrel (by rw [map_mul, ht, htfix r (by simp)]) hx).trans hxr
        · calc
            y * p t = (y * p s) * p t := congrArg (· * p t) hys.symm
            _ = y * p (s*t) := by rw [map_mul, mul_assoc]
            _ = y := (hrel (by rw [map_mul, ht, htfix s (by simp)]) hy).trans hys
      smul_mem' := fun a x ⟨hx, r, hr, hxr⟩ =>
        ⟨L.mul_mem_left _ hx, r, hr, by rw [smul_eq_mul, mul_assoc, hxr]⟩ }
  let (U : TwoSidedIdeal B) : (supported U).IsTwoSided := ⟨fun {x} c ⟨hx, r, hr, hxr⟩ => by
    obtain ⟨s, rfl⟩ := hp c
    obtain ⟨t, ht⟩ := hreg (q (r*s))
    obtain ⟨v, hv⟩ := hq (t * q (r*s))
    refine ⟨L.mul_mem_right _ hx, v, hv ▸ U.mul_mem_left _ _ (by rw [map_mul]; exact U.mul_mem_right _ _ hr), ?_⟩
    calc
      x * p s * p v = x * p (r * s * v) := by
        simp only [map_mul, ← mul_assoc]
        rw [hxr]
      _ = x * p (r*s) := hrel (by rw [map_mul (f := q), hv, ← mul_assoc, ← ht]) hx
      _ = x * p s := by rw [map_mul, ← mul_assoc, hxr]⟩
  have hnonzero {a : B} (ha : a ≠ 0) :
      supported (TwoSidedIdeal.span {a}) ≠ ⊥ := by
    obtain ⟨r, hr⟩ := hq a
    have hn : ¬ ∀ x ∈ L, x * p r = 0 := fun hz => ha (hr ▸ (hker _).2 hz)
    push Not at hn
    obtain ⟨x, hx, hx0⟩ := hn
    obtain ⟨t, ht⟩ := hreg a
    obtain ⟨s, hs⟩ := hq (t*a)
    have hfix : x * p r * p s = x * p r := by
      rw [mul_assoc, ← map_mul]
      exact hrel (by rw [map_mul, hr, hs, ← mul_assoc, ← ht]) hx
    exact (Submodule.ne_bot_iff _).2
      ⟨x * p r, ⟨L.mul_mem_right _ hx, s,
        hs ▸ (TwoSidedIdeal.span {a}).mul_mem_left _ _
          (TwoSidedIdeal.subset_span (by simp)), hfix⟩, hx0⟩
  intro a b₁ hab
  by_contra! h
  let U := TwoSidedIdeal.span {a}
  let V := TwoSidedIdeal.span {b₁}
  obtain ⟨n, hn⟩ := hpath (supported U) (hnonzero h.1)
  obtain ⟨m, hm⟩ := hpath (supported V) (hnonzero h.2)
  let k := max n m
  obtain ⟨hx, r, hr, hxr⟩ := hmono (supported U) (le_max_left n m) hn
  obtain ⟨_, s, hs, hxs⟩ := hmono (supported V) (le_max_right n m) hm
  have hmul : q r * q s = 0 := by
    have hu : ∀ x ∈ U, ∀ t : B, x * t * b₁ = 0 := by
      intro x hx
      induction hx using TwoSidedIdeal.span_induction with
      | mem x hx =>
        have hh : x = a := by simpa using hx
        simpa only [hh] using hab
      | zero => simp
      | add x y _ _ hx hy => intro t; rw [add_mul, add_mul, hx, hy, add_zero]
      | neg x _ hx => intro t; rw [neg_mul, neg_mul, hx, neg_zero]
      | left_absorb c x _ hx => intro t; rw [mul_assoc c x t, mul_assoc c (x*t) b₁, hx, mul_zero]
      | right_absorb c x _ hx => intro t; rw [mul_assoc x c t]; exact hx _
    have hv : ∀ y ∈ V, ∀ t : B, q r * t * y = 0 := by
      intro y hy
      induction hy using TwoSidedIdeal.span_induction with
      | mem y hy =>
        have hh : y = b₁ := by simpa using hy
        simpa only [hh] using hu _ hr
      | zero => simp
      | add x y _ _ hx hy => intro t; rw [mul_add, hx, hy, add_zero]
      | neg x _ hx => intro t; rw [mul_neg, hx, neg_zero]
      | left_absorb c x _ hx => intro t; rw [← mul_assoc, mul_assoc (q r) t c]; exact hx _
      | right_absorb c x _ hx => intro t; rw [← mul_assoc, hx, zero_mul]
    simpa using hv _ hs 1
  apply hb k
  calc
    b k = b k * p s := hxs.symm
    _ = (b k * p r) * p s := by rw [hxr]
    _ = b k * p (r*s) := by rw [map_mul, mul_assoc]
    _ = 0 := (hker _).1 (by rw [map_mul, hmul]) _ hx

private theorem finiteDetectors [Countable R]
    {C B : Type u} [Ring C] [Ring B] [IsSimpleRing B] [IsSemisimpleRing B]
    (p : R →+* C) (q : R →+* B) (hp : Function.Surjective p) (hq : Function.Surjective q)
    (L : Ideal C) [L.IsTwoSided]
    (hker : ∀ r : R, q r = 0 ↔ ∀ x ∈ L, x * p r = 0)
    {I : SimpleClass R → Submodule R R} {f u : SimpleClass R → R}
    (hD : ∀ c, HullData c.rep (I c) (f c) (u c)) :
    let _ : Module R L := Module.compHom L p
    ∃ D : Set (SimpleClass R), D.Finite ∧
      ∀ c, (∃ (g : L →ₗ[R] I c) (x : L), g x ≠ 0) → c ∈ D := by
  classical
  intro
  let _ : Module R C := Module.compHom C p
  let incl : L →ₗ[R] C :=
    { toFun := Subtype.val, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  obtain ⟨U, hU⟩ := IsSemisimpleModule.exists_simple_submodule B B
  have hUa := isSimpleModule_iff_isAtom.mp hU
  obtain ⟨e, heU, he0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hUa.ne_bot
  have hspan_of (z : B) (hzu : z ∈ U) (hz : z ≠ 0) :
      (Ideal.span ({z} : Set B) : Submodule B B) = U := by
    have hle := (Submodule.span_singleton_le_iff_mem z U).2 hzu
    by_contra hn
    exact hz (by simpa using hUa.2 _ (lt_of_le_of_ne hle hn))
  have heSpan := hspan_of e heU he0
  let T : Ideal B := LinearMap.ker (LinearMap.toSpanSingleton B B e)
  have : T.IsMaximal := isMaximal_ker_toSpanSingleton
    (show IsSimpleModule B ↥(Ideal.span ({e} : Set B) : Ideal B) from heSpan.symm ▸ hU)
  let M := Ideal.comap q T
  have hM : M.IsMaximal := Ideal.comap_isMaximal_of_surjective q hq
  let c₀ := SimpleClass.mk M hM
  let D : Set (SimpleClass R) := {c | ∃ y ∈ I c₀, f c * y ≠ 0}
  refine ⟨D, finiteIncoming hD c₀, fun c ⟨g, x, hx⟩ => ?_⟩
  obtain ⟨F, hF⟩ := (Module.Baer.of_injective (hD c).injective).extension_property incl
    Subtype.val_injective g
  have hpop (r : R) (z : C) : F (p r * z) = r • F z := F.map_smul r z
  have hxF : F x.val ≠ 0 := by
    have hh : F x.val = g x := DFunLike.congr_fun hF x
    rwa [hh]
  obtain ⟨e', he'⟩ := hq e
  have hrel {r s : R} (hrs : q r = q s) {z : C} (hz : z ∈ L) : z * p r = z * p s := by
    have hq0 : q (r-s) = 0 := by rw [map_sub, hrs, sub_self]
    have hz := (hker _).1 hq0 z hz
    rwa [map_sub, mul_sub, sub_eq_zero] at hz
  have hdetect : ∃ l ∈ L, ∃ r : R, F (l * p (e' * r)) ≠ 0 := by
    by_contra! h
    let N : Ideal R :=
      { carrier := {a | ∀ l ∈ L, ∀ r : R, F (l * p (a*r)) = 0}
        zero_mem' := fun l _ r => by simp
        add_mem' := fun ha hb l hl r => by rw [add_mul, map_add, mul_add, map_add, ha l hl, hb l hl, add_zero]
        smul_mem' := fun a b hb l hl r => by
          change F (l * p ((a*b)*r)) = 0
          rw [mul_assoc a b r, map_mul p a, ← mul_assoc l]
          exact hb (l * p a) (L.mul_mem_right _ hl) r }
    let : N.IsTwoSided := ⟨fun {a} b ha l hl r => by
      rw [mul_assoc]
      exact ha l hl (b*r)⟩
    have : RingHomSurjective q := ⟨hq⟩
    have hN : N.map q = ⊤ := by
      rw [← Ideal.asIdeal_toTwoSided (N.map q), ← TwoSidedIdeal.top_asIdeal]
      exact congrArg TwoSidedIdeal.asIdeal <|
        (IsSimpleRing.simple.eq_bot_or_eq_top (N.map q).toTwoSided).resolve_left fun hbot => he0 (by
          have hh : q e' ∈ (N.map q).toTwoSided :=
            Ideal.mem_toTwoSided.mpr (Ideal.mem_map_of_mem q h)
          simpa [he', hbot] using hh)
    obtain ⟨r, hr, hrq⟩ := (Ideal.mem_map_iff_of_surjective q hq).mp
      (show (1 : B) ∈ N.map q from hN.symm ▸ Submodule.mem_top)
    have hxr := hrel (hrq.trans q.map_one.symm) x.property
    exact hxF (by simpa [hxr] using hr x.val x.property 1)
  obtain ⟨l, hl, r₀, hr₀⟩ := hdetect
  let t : I c := (e' * r₀) • F 1
  have ht (r : R) (hrt : r • t = 0) : r ∈ M := by
    change q r * e = 0
    by_contra hne
    have hrU : q r * e ∈ U := U.smul_mem (q r) heU
    have hspan := hspan_of (q r * e) hrU hne
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp
      (show e ∈ (Ideal.span {q r * e} : Ideal B) from hspan.symm ▸ heU)
    obtain ⟨s', hs'⟩ := hq s
    have hqeq : q (s' * r * e') = q e' := by
      rw [map_mul, map_mul, hs', he', mul_assoc]
      exact hs
    have hlq := hrel hqeq hl
    obtain ⟨l', rfl⟩ := hp l
    apply hr₀
    calc
      F (p l' * p (e' * r₀)) = F (p l' * p (s' * r * e') * p r₀) := by
        rw [map_mul p e' r₀, ← mul_assoc, hlq]
      _ = l' • (s' • (r • t)) := by
        simp only [map_mul, mul_assoc]
        rw [hpop l', hpop s', hpop r]
        have htt : F (p e' * p r₀) = t := by
          rw [← map_mul p, ← mul_one (p (e' * r₀)), hpop]
        rw [htt]
      _ = 0 := by simp [hrt]
  obtain ⟨E⟩ := SimpleClass.mk_eq_mk.1 (SimpleClass.mk_rep c₀)
  obtain ⟨v, hv, hvann⟩ := (hD c₀).exists_elt E.symm
  have hv0 : (⟨v, hv⟩ : I c₀) ≠ 0 := fun hz =>
    hM.ne_top ((Ideal.eq_top_iff_one M).2 ((hvann 1).1
      (by rw [one_mul]; exact congrArg Subtype.val hz)))
  obtain ⟨G, hG⟩ := exists_linearMap_apply_eq (Module.Baer.of_injective (hD c₀).injective)
    t (⟨v, hv⟩ : I c₀) (fun a ha => Subtype.ext ((hvann a).2 (ht a ha)))
  have ht_eq : t = t.val • (⟨f c, (hD c).f_mem⟩ : I c) :=
    Subtype.ext ((hD c).mul_f t.val t.property).symm
  let w := G ⟨f c, (hD c).f_mem⟩
  refine ⟨w, w.property, fun hz => hv0 ?_⟩
  rw [← hG, ht_eq, map_smul]
  apply Subtype.ext
  change t.val * w.val = (0 : R)
  rw [← (hD c).mul_f t.val t.property, mul_assoc, hz, mul_zero]

private theorem oppositeRadicalTNilpotent [Countable R] (hcog : P_102.left R) (hreg : P_31 R)
    (hT : P_97.left R) : NakayamaKasch.IsRightTNilpotent (Ring.jacobson R) := by
  classical
  intro a ha
  let b := NakayamaKasch.revProd a
  by_contra! hb
  obtain ⟨K, hKtwo, hK, hKmax⟩ := exists_quotient_retaining_path (b := b) hb
  let : K.IsTwoSided := hKtwo
  let C := R ⧸ K
  let p : R →+* C := Ideal.Quotient.mk K
  have hp : Function.Surjective p := Ideal.Quotient.mk_surjective
  have hb' (n : ℕ) : p (b n) ≠ 0 := fun hz => hK n ((Ideal.Quotient.eq_zero_iff_mem).1 hz)
  let : Nontrivial C := nontrivial_of_ne _ _ (hb' 0)
  have hpath (U : Ideal C) [U.IsTwoSided] (hU : U ≠ ⊥) : ∃ n, p (b n) ∈ U := by
    let V := Ideal.comap p U
    have hle : K ≤ V := fun r hr => by
      change p r ∈ U
      rw [(Ideal.Quotient.eq_zero_iff_mem).2 hr]
      exact U.zero_mem
    have hne : K ≠ V := by
      intro heq
      apply hU (Submodule.eq_bot_iff _ |>.2 ?_)
      intro x hx
      obtain ⟨r, rfl⟩ := hp x
      exact (Ideal.Quotient.eq_zero_iff_mem).2 (heq ▸ hx : r ∈ K)
    exact hKmax V (lt_of_le_of_ne hle hne)
  have hmono (U : Ideal C) [U.IsTwoSided] {n m : ℕ} (hnm : n ≤ m) (hn : p (b n) ∈ U) :
      p (b m) ∈ U := by
    induction hnm with
    | refl => exact hn
    | @step k _ ih =>
      change p (a (k+1) * b k) ∈ U
      rw [map_mul]
      exact U.mul_mem_left _ ih
  let N := (Ring.jacobson R).map p
  let : RingHomSurjective p := ⟨hp⟩
  let L := leftAnnihilator (N : Set C)
  let : L.IsTwoSided := ⟨fun {x} c hx a ha => by rw [mul_assoc]; exact hx _ (N.mul_mem_left c ha)⟩
  obtain ⟨x, hx0, hx⟩ := annihilatorRightNonzero hT p
  have hxL : x ∈ L := fun y hy => by
    obtain ⟨r, hr, rfl⟩ := (Ideal.mem_map_iff_of_surjective p hp).1 hy
    exact hx r hr
  have hL : L ≠ ⊥ := (Submodule.ne_bot_iff _).2 ⟨x, hxL, hx0⟩
  obtain ⟨m, hm⟩ := hpath L hL
  let Lann := rightAnnihilatorIdeal L
  let : Lann.IsTwoSided := ⟨fun {r} c hr x hx => by rw [← mul_assoc, hr x hx, zero_mul]⟩
  let M : Ideal R := Ideal.comap p Lann
  let B := R ⧸ M
  let q : R →+* B := Ideal.Quotient.mk M
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  have hker (r : R) : q r = 0 ↔ ∀ y ∈ L, y * p r = 0 := Ideal.Quotient.eq_zero_iff_mem
  have hJM : Ring.jacobson R ≤ M := fun r hr y hy => hy (p r) (Ideal.mem_map_of_mem p hr)
  let : Nontrivial B := nontrivial_of_ne 1 0 (fun he => hx0 (by
    have hh := (hker 1).1 (by simpa using he) x hxL
    simpa using hh))
  have hregB : IsVonNeumannRegular B := by
    intro z
    obtain ⟨r, rfl⟩ := hq z
    let φ := Ideal.Quotient.factor hJM
    obtain ⟨s, hs⟩ := hreg (Ideal.Quotient.mk (Ring.jacobson R) r)
    refine ⟨φ s, ?_⟩
    simpa only [map_mul, φ, q, Ideal.Quotient.factor_mk] using congrArg φ hs
  have hpB := primeOfFaithfulPath p q hp hq L hregB hker (p ∘ b) hb' hpath hmono
  let : IsSemisimpleRing B := quotientSemisimpleOfPrime hcog M hregB hpB
  let : IsSimpleRing B := T_214Aux.isSimpleRing_of_prime hpB
  choose I f u hD using fun c : SimpleClass R => exists_hullData hcog c.rep_isMaximal
  let : Module R L := Module.compHom L p
  obtain ⟨D, hDfin, hdet⟩ := finiteDetectors p q hp hq L hker hD
  choose d hd using fun c : SimpleClass R => hullBound hcog hT hD c
  let k := hDfin.toFinset.sup d
  let l : L := ⟨p (b (m+k)), hmono L (Nat.le_add_right m k) hm⟩
  have hl : l ≠ 0 := fun h => hb' _ (congrArg Subtype.val h)
  obtain ⟨c, g, hg⟩ := exists_family_hull_map hD hl
  have hcd : d c ≤ k := Finset.le_sup (f := d) (hDfin.mem_toFinset.2 (hdet c ⟨g, l, hg⟩))
  let w : ℕ → List R := Nat.rec [] (fun n w => a (m+n+1) :: w)
  have hlen (n : ℕ) : (w n).length = n := by
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg Nat.succ ih
  have hwJ (n : ℕ) : ∀ r ∈ w n, r ∈ Ring.jacobson R := by
    induction n with
    | zero => simp [w]
    | succ n ih =>
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact ha _
      · exact ih r hr
  have hw (n : ℕ) : b (m+n) = (w n).prod * b m := by
    induction n with
    | zero => simp [w]
    | succ n ih =>
      change a (m+n+1) * b (m+n) = (a (m+n+1) :: w n).prod * b m
      rw [List.prod_cons, mul_assoc, ← ih]
  let y : L := ⟨p (b m), hm⟩
  have hly : l = (w k).prod • y := Subtype.ext (by
    change p (b (m+k)) = p ((w k).prod) * p (b m)
    rw [hw, map_mul])
  apply hg
  rw [hly, map_smul]
  exact Subtype.ext (hd c (w k) (hwJ k) (by rwa [hlen]) (g y) (g y).property)

private theorem P97_right_of_rev (h : NakayamaKasch.IsRightTNilpotent (Ring.jacobson R)) :
    P_97.right R := by
  intro a ha
  let g : ℕ → R := fun n => (a n).unop
  obtain ⟨n, hn⟩ := h g (fun n => TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mp
    (by simpa [g] using ha n))
  have hprod (k : ℕ) : (NakayamaKasch.fwdProd a k).unop = NakayamaKasch.revProd g k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change (a (k+1)).unop * (NakayamaKasch.fwdProd a k).unop =
        g (k+1) * NakayamaKasch.revProd g k
      rw [ih]
  refine ⟨n, MulOpposite.unop_injective ?_⟩
  rw [← NakayamaKasch.fwdProd_eq_prod, hprod, hn, MulOpposite.unop_zero]

theorem oppositeMax [Countable R] (hcog : P_102.left R) (hreg : P_31 R) : P_148.right R := by
  have hLeftMax := CountCogMax.P_148_left_of_P_102_left_of_countable hcog
  have hTR : P_97.right R := P97_right_of_rev (oppositeRadicalTNilpotent hcog hreg (T_388_mirror hLeftMax))
  let p := RingHom.op (Ideal.Quotient.mk (Ring.jacobson R))
  let e := RingHom.quotientKerEquivOfSurjective
    (show Function.Surjective p from fun s => by
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective s.unop
      exact ⟨MulOpposite.op r, congrArg MulOpposite.op hr⟩)
  have hker : RingHom.ker p = Ring.jacobson Rᵐᵒᵖ := ker_op_quotient_mk R
  have hq : P_148.left (Rᵐᵒᵖ ⧸ Ring.jacobson Rᵐᵒᵖ) :=
    P_148.well_defined (e.symm.trans (Ideal.quotEquivOfEq hker)) (topMax hcog hreg)
  exact MarkovMaxPI.P_148_left_of_quotient_jacobson hq hTR

private theorem jacobson_le_prime (hT : P_97.left R) {P : TwoSidedIdeal R} (hP : IsPrimeIdeal P) :
    Ring.jacobson R ≤ P.asIdeal := by
  intro x hx
  by_contra hxp
  have hstep (a : {r : R // r ∈ Ring.jacobson R ∧ r ∉ P}) :
      ∃ r : R, a.val * r * a.val ∉ P := by
    by_contra! h
    exact (hP.2 _ _ h).elim a.property.2 a.property.2
  choose r hr using hstep
  let next (a : {x : R // x ∈ Ring.jacobson R ∧ x ∉ P}) :
      {x : R // x ∈ Ring.jacobson R ∧ x ∉ P} :=
    ⟨a.val * r a * a.val, (Ring.jacobson R).mul_mem_left _ a.property.1, hr a⟩
  let s : ℕ → {x : R // x ∈ Ring.jacobson R ∧ x ∉ P} :=
    Nat.rec ⟨x, hx, hxp⟩ (fun _ a => next a)
  let g : ℕ → R := Nat.rec x (fun n _ => r (s n) * (s n).val)
  have hg : ∀ n, g n ∈ Ring.jacobson R := by
    intro n
    cases n with
    | zero => exact hx
    | succ n => exact (Ring.jacobson R).mul_mem_left _ (s n).property.1
  have hs (n : ℕ) : NakayamaKasch.fwdProd g n = (s n).val := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change NakayamaKasch.fwdProd g n * (r (s n) * (s n).val) = (s n).val * r (s n) * (s n).val
      rw [ih, mul_assoc]
  obtain ⟨n, hn⟩ := hT g hg
  exact (s n).property.2 (by rw [← hs, NakayamaKasch.fwdProd_eq_prod, hn]; exact P.zero_mem)

theorem stronglyPiRegular [Countable R] (hcog : P_102.left R) (hreg : P_31 R) : P_45 R := by
  have hT := T_388_mirror (CountCogMax.P_148_left_of_P_102_left_of_countable hcog)
  apply FisherSnider.P_45_of_forall_isPrimeIdeal
  intro P hP
  obtain ⟨hNT, hprime⟩ := MarkovMaxPI.quotient_of_isPrimeIdeal hP
  let : Nontrivial P.ringCon.Quotient := hNT
  let q : R →+* P.ringCon.Quotient := P.ringCon.mk'
  let φ : R ⧸ Ring.jacobson R →+* P.ringCon.Quotient :=
    Ideal.Quotient.lift (Ring.jacobson R) q
      (fun x hx => (MarkovMaxPI.mk'_eq_zero_iff P x).2 (jacobson_le_prime hT hP hx))
  have hregP : IsVonNeumannRegular P.ringCon.Quotient := by
    intro x
    obtain ⟨a, rfl⟩ := P.ringCon.mk'_surjective x
    obtain ⟨b, hb⟩ := hreg (Ideal.Quotient.mk (Ring.jacobson R) a)
    exact ⟨φ b, by simpa only [map_mul, φ, Ideal.Quotient.lift_mk, q] using congrArg φ hb⟩
  let : IsSemisimpleRing P.ringCon.Quotient :=
    semisimpleOfPrimeImage hcog q P.ringCon.mk'_surjective hregP hprime
  exact MarkovMaxPICore.P_148_left_and_P_45_of_isArtinianRing.2

end CountCogOppositeMax

/-- Countable right cogenerator rings with regular top are left max and strongly π-regular. -/
@[dart_ring_theorem]
theorem T_101510 {R : Type u} [Ring R] :
    P_149 R ∧ P_102.right R ∧ P_31 R → P_148.left R ∧ P_45 R := by
  rintro ⟨hcount, hcog, hreg⟩
  let : Countable Rᵐᵒᵖ := P_149.symmetric hcount
  have hregOp := P_31.symmetric hreg
  exact ⟨P_148.well_defined (RingEquiv.opOp R).symm
      (CountCogOppositeMax.oppositeMax (R := Rᵐᵒᵖ) hcog hregOp),
    (P_45.symmetric_iff R).mpr (CountCogOppositeMax.stronglyPiRegular hcog hregOp)⟩

/-- Countable left cogenerator rings with regular top are right max and strongly π-regular. -/
theorem T_101510_right {R : Type u} [Ring R] :
    P_149 R ∧ P_102.left R ∧ P_31 R → P_148.right R ∧ P_45 R := by
  rintro ⟨hcount, hcog, hreg⟩
  let : Countable R := hcount
  exact ⟨CountCogOppositeMax.oppositeMax hcog hreg, CountCogOppositeMax.stronglyPiRegular hcog hreg⟩

end DartLean
