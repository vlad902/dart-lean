module

public import DartLean.Slop.Injectivity.SelfInjectiveSocle
public import DartLean.Slop.Framework.RingRelationMeta
public import DartLean.Slop.CSContinuous.CSRegularClosureChain
public import DartLean.Slop.Socle.MaxRingOrthogonalIdempotents
public import DartLean.Slop.RingTheorems.T_552
public import DartLean.Slop.RingProperties.P_177.Meta
public import DartLean.Slop.Injectivity.FIInjective
public import DartLean.Slop.Regular.EquivalentIdempotents
public import DartLean.Slop.Socle.MaxRingSemiArtinian
public import DartLean.Slop.RingTheorems.T_101427
public import DartLean.Slop.RingTheorems.T_563
public import DartLean.Slop.RingTheorems.T_101575
public import DartLean.Slop.RingTheorems.T_100189

@[expose] public section

/-! # FI-injective, semi-Artinian rings are semiregular and max on the opposite side

The exchange condition supplies the cyclic separation needed to make nilpotents regular in
the Jacobson top. Loewy induction then makes the top regular. An off-diagonal element of
the top gives orthogonal equivalent idempotents, whose corners are semisimple by
FI-injective interpolation. Thus all off-diagonal elements lie in the socle, the socle
quotient is strongly regular, and the Jacobson top is max on both sides. The radical is
T-nilpotent on the side opposite to semi-Artinianness, which lifts the max condition.

The maximal-submodule transfer uses Markov's theorem. No published source for the
implication with the two hypotheses below is known.
-/

/-! ## Equivalent orthogonal corners of a semi-Artinian FI-injective ring

A second summand isomorphic to the first supplies a cyclic image for FI-injectivity. This
gives countable interpolation over orthogonal idempotents in the first corner. In a regular
semi-Artinian Jacobson top, that interpolation forces the corner to be semisimple by the
socle argument from Utumi, *On Continuous Rings and Self Injective Rings* (1965).
-/

namespace DartLean
namespace FISemiArtinian

open MulOpposite

universe u

variable {R : Type u} [Ring R]

private noncomputable def glue {U V : Ideal R} (h : Disjoint U V)
    (f : U →ₗ[R] R) (g : V →ₗ[R] R) : (U ⊔ V : Ideal R) →ₗ[R] R :=
  (LinearPMap.sup ⟨U, f⟩ ⟨V, g⟩ fun x y hxy => by
    have hx : (x : R) = 0 := Submodule.disjoint_def.mp h _ x.property (hxy ▸ y.property)
    change f x = g y
    rw [show x = 0 from Subtype.ext hx, show y = 0 from Subtype.ext (hxy.symm.trans hx),
      map_zero, map_zero]).toFun

private theorem glue_apply {U V : Ideal R} (h : Disjoint U V)
    (f : U →ₗ[R] R) (g : V →ₗ[R] R) (x : U) (y : V)
    (z : (U ⊔ V : Ideal R)) (hz : (x : R) + y = z) :
    glue h f g z = f x + g y :=
  LinearPMap.sup_apply (f := ⟨U, f⟩) (g := ⟨V, g⟩) _ x y z hz

private theorem span_le_fixed {e : R} {E : Set R} (h : ∀ x ∈ E, x * e = x) :
    ∀ x ∈ Ideal.span E, x * e = x := by
  intro x hx
  have hh : Ideal.span E ≤ (LinearMap.mulRight R e - LinearMap.id).ker := by
    refine Ideal.span_le.mpr fun x hx => ?_
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (h x hx))
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hh hx))

private theorem span_le_killed {e : R} {E : Set R} (h : ∀ x ∈ E, x * e = 0) :
    ∀ x ∈ Ideal.span E, x * e = 0 := by
  have hh : Ideal.span E ≤ (LinearMap.mulRight R e).ker :=
    Ideal.span_le.mpr fun x hx => LinearMap.mem_ker.mpr (h x hx)
  exact fun x hx => LinearMap.mem_ker.mp (hh hx)

private theorem interpolate (hfi : P_108.left R) {e f : R}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (hfe : f * e = 0) (hiso : IsoIdemElem e f)
    {g : ℕ → R} (hg : OrthogonalIdempotents g) (hge : ∀ i, g i * e = g i)
    (T : Set ℕ) :
    ∃ p : R, (∀ i ∈ T, g i * p = g i) ∧ (∀ i ∉ T, g i * p = 0) := by
  obtain ⟨a, b, _, haf, _, hbe, hab, _⟩ := hiso.exists_corner he hf
  let U := Ideal.span (g '' T)
  let V := Ideal.span (g '' Tᶜ)
  let F : Ideal R := Ideal.span {f}
  let E : Ideal R := Ideal.span {e}
  have hU (x : R) (hx : x ∈ U) : x * e = x :=
    span_le_fixed (by rintro _ ⟨i, _, rfl⟩; exact hge i) x hx
  have hV (x : R) (hx : x ∈ V) : x * e = x :=
    span_le_fixed (by rintro _ ⟨i, _, rfl⟩; exact hge i) x hx
  have hF (x : R) (hx : x ∈ F) : x * e = 0 := span_le_killed (by simpa using hfe) x hx
  have hUF : Disjoint U F := by
    rw [Submodule.disjoint_def]
    exact fun x hx hy => (hU x hx).symm.trans (hF x hy)
  have span_image (S : Set ℕ) :
      Ideal.span (g '' S) = ⨆ i ∈ S, Ideal.span {g i} := by
    rw [show g '' S = ⋃ i, ⋃ (_ : i ∈ S), ({g i} : Set R) by ext; simp [eq_comm]]
    simp only [Ideal.span_iUnion]
  have hUV : Disjoint U V := by
    change Disjoint (Ideal.span (g '' T)) (Ideal.span (g '' Tᶜ))
    rw [span_image, span_image]
    exact (MaxRingIND.iSupIndep_span_of_orthogonalIdempotents hg).disjoint_biSup_biSup disjoint_compl_right
  have hUVF : Disjoint (U ⊔ F) V := by
    rw [Submodule.disjoint_def]
    intro z hz hzV
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hz
    have hxy := hV (x + y) hzV
    rw [add_mul, hU x hx, hF y hy, add_zero] at hxy
    rw [← hxy] at hzV ⊢
    exact Submodule.disjoint_def.mp hUV _ hx hzV
  let m := (LinearMap.mulRight R b).comp F.subtype
  let projection := glue hUVF (glue hUF U.subtype m) 0
  have hmem : ∀ z, projection z ∈ E := by
    intro z
    obtain ⟨q, hq, v, hv, hqv⟩ := Submodule.mem_sup.mp z.property
    obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp hq
    rw [show projection z = x + y * b by
      rw [show projection z = glue hUF U.subtype m ⟨q, hq⟩ + (0 : R) from
        glue_apply hUVF _ _ ⟨q, hq⟩ ⟨v, hv⟩ z hqv,
        glue_apply hUF _ _ ⟨x, hx⟩ ⟨y, hy⟩ ⟨q, hq⟩ hxy, add_zero]
      rfl]
    exact E.add_mem (Ideal.mem_span_singleton'.mpr ⟨x, hU x hx⟩)
      (Ideal.mem_span_singleton'.mpr ⟨y * b, by rw [mul_assoc, hbe]⟩)
  have hRange : LinearMap.range projection = E := by
    refine le_antisymm (by rintro _ ⟨z, rfl⟩; exact hmem z) ?_
    have haF : a ∈ F := Ideal.mem_span_singleton'.mpr ⟨a, haf⟩
    refine Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
    let q : (U ⊔ F : Ideal R) := ⟨a, Submodule.mem_sup_right haF⟩
    let z : ((U ⊔ F) ⊔ V : Ideal R) := ⟨a, Submodule.mem_sup_left q.property⟩
    refine ⟨z, ?_⟩
    change glue hUVF (glue hUF U.subtype m) 0 z = e
    rw [glue_apply hUVF _ _ q 0 z (add_zero _),
      glue_apply hUF _ _ 0 ⟨a, haF⟩ q (zero_add _)]
    simpa [m] using hab
  obtain ⟨p, hp⟩ := (FIInjective.extends_iff_exists_mul projection).mp
    (hfi _ projection (hRange.symm ▸ Submodule.fg_span_singleton e))
  refine ⟨p, ?_, ?_⟩
  · intro i hi
    have hiU : g i ∈ U := Ideal.subset_span ⟨i, hi, rfl⟩
    let q : (U ⊔ F : Ideal R) := ⟨g i, Submodule.mem_sup_left hiU⟩
    let z : ((U ⊔ F) ⊔ V : Ideal R) := ⟨g i, Submodule.mem_sup_left q.property⟩
    rw [← hp _ z.property]
    change glue hUVF (glue hUF U.subtype m) 0 z = g i
    rw [glue_apply hUVF _ _ q 0 z (add_zero _),
      glue_apply hUF _ _ ⟨g i, hiU⟩ 0 q (add_zero _)]
    simp [m]
  · intro i hi
    have hiV : g i ∈ V := Ideal.subset_span ⟨i, hi, rfl⟩
    let z : ((U ⊔ F) ⊔ V : Ideal R) := ⟨g i, Submodule.mem_sup_right hiV⟩
    rw [← hp _ z.property]
    change glue hUVF (glue hUF U.subtype m) 0 z = 0
    rw [glue_apply hUVF _ _ 0 ⟨g i, hiV⟩ z (zero_add _)]
    simp

private theorem cornerRegular (hreg : IsVonNeumannRegular R) {e : R}
    (he : IsIdempotentElem e) : IsVonNeumannRegular he.Corner := by
  intro x
  obtain ⟨y, hy⟩ := hreg x.val
  refine ⟨Corner.proj he y, Subtype.ext ?_⟩
  change x.val = x.val * (e * y * e) * x.val
  calc
    _ = x.val * y * x.val := hy
    _ = (x.val * e) * y * (e * x.val) := by rw [Corner.val_mul he x, Corner.mul_val he x]
    _ = _ := by noncomm_ring

private theorem corner_op_interpolation (hfi : P_108.left R)
    (hnil : ∀ a ∈ Ring.jacobson R, IsNilpotent a)
    {e f : R} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (hfe : f * e = 0) (hiso : IsoIdemElem e f) :
    HasNatInterpolation (he.map (Ideal.Quotient.mk (Ring.jacobson R))).Cornerᵐᵒᵖ := by
  let Q := Ideal.Quotient.mk (Ring.jacobson R)
  let he' := he.map Q
  intro g hg T
  have hg' : OrthogonalIdempotents (fun i => (g i).unop : ℕ → he'.Corner) := by
    refine ⟨fun i => congrArg unop (hg.idem i).eq, fun i j hij => ?_⟩
    exact congrArg unop (hg.ortho (Ne.symm hij))
  have hk : ∀ x ∈ RingHom.ker (Corner.quotHom he), IsNilpotent x := by
    intro x hx
    have hj : x.val ∈ Ring.jacobson R :=
      (mem_corner_jacobson_iff he).mp (Corner.ker_quotHom he ▸ hx)
    obtain ⟨n, hn⟩ := hnil x.val hj
    have pow_val (k : ℕ) : (x ^ (k + 1)).val = x.val ^ (k + 1) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ]
        change (x ^ (k + 1)).val * x.val = _
        rw [ih, pow_succ x.val (k + 1)]
    refine ⟨n + 1, Subtype.ext ?_⟩
    rw [pow_val, pow_succ, hn, zero_mul]
    rfl
  obtain ⟨lift, hlift, hmap⟩ := OrthogonalIdempotents.exists_lift_nat
    (Corner.quotHom he) (Corner.quotHom_surjective he) hk hg'
  have hLift : OrthogonalIdempotents (fun i => (lift i).val) :=
    ⟨fun i => congrArg Subtype.val (hlift.idem i).eq,
      fun _ _ hij => congrArg Subtype.val (hlift.ortho hij)⟩
  obtain ⟨p, hp, hp₀⟩ := interpolate hfi he hf hfe hiso hLift (fun i => Corner.val_mul he (lift i)) T
  refine ⟨op (Corner.quotHom he (Corner.proj he p)), ?_, ?_⟩
  · intro i hi
    apply unop_injective
    rw [unop_mul, unop_op, ← hmap, ← map_mul]
    congr 1
    apply Subtype.ext
    change (lift i).val * (e * p * e) = (lift i).val
    rw [← mul_assoc, ← mul_assoc, Corner.val_mul he, hp i hi, Corner.val_mul he]
  · intro i hi
    apply unop_injective
    rw [unop_mul, unop_op, ← hmap, ← map_mul, unop_zero, ← map_zero (Corner.quotHom he)]
    congr 1
    apply Subtype.ext
    change (lift i).val * (e * p * e) = 0
    rw [← mul_assoc, ← mul_assoc, Corner.val_mul he, hp₀ i hi, zero_mul]

/-- Orthogonal equivalent idempotents of the regular Jacobson top belong to its socle. -/
theorem mem_socle_of_equivalent_orthogonal_top (hfi : P_108.left R)
    (hnil : ∀ a ∈ Ring.jacobson R, IsNilpotent a)
    (hreg : IsVonNeumannRegular (R ⧸ Ring.jacobson R))
    (hsa : P_177.right (R ⧸ Ring.jacobson R))
    {e f : R ⧸ Ring.jacobson R} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (hef : e * f = 0) (hfe : f * e = 0) (hiso : IsoIdemElem e f) :
    e ∈ Ring.socle (R ⧸ Ring.jacobson R) := by
  let Q := Ideal.Quotient.mk (Ring.jacobson R)
  have hk : ∀ x ∈ RingHom.ker Q, IsNilpotent x := fun x hx => hnil x (by simpa only [Q, Ideal.mk_ker] using hx)
  obtain ⟨e', he', rfl⟩ := exists_isIdempotentElem_eq_of_ker_isNilpotent Q hk e
    (Ideal.Quotient.mk_surjective e) he
  obtain ⟨f', hf', rfl, hf'e', he'f'⟩ := exists_isIdempotentElem_mul_eq_zero_of_ker_isNilpotent Q hk
    f (Ideal.Quotient.mk_surjective f) hf e' he' hfe hef
  obtain ⟨a, b, hea, haf, hfb, hbe, hab, hba⟩ := hiso.exists_corner he hf
  obtain ⟨a', ha'⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b', hb'⟩ := Ideal.Quotient.mk_surjective b
  let a₀ := e' * a' * f'
  let b₀ := f' * b' * e'
  have hqa : Q a₀ = a := by rw [show Q a₀ = Q e' * Q a' * Q f' by simp [a₀], ha', hea, haf]
  have hqb : Q b₀ = b := by rw [show Q b₀ = Q f' * Q b' * Q e' by simp [b₀], hb', hfb, hbe]
  have hiso' := IsoIdemElem.of_sub_mem_jacobson he' hf' (a := a₀) (b := b₀)
    (by change e' * (e' * a' * f') = _; rw [← mul_assoc, ← mul_assoc, he'.eq])
    (by change e' * a' * f' * f' = _; rw [mul_assoc, hf'.eq])
    (by change f' * (f' * b' * e') = _; rw [← mul_assoc, ← mul_assoc, hf'.eq])
    (by change f' * b' * e' * e' = _; rw [mul_assoc, he'.eq])
    (Ideal.Quotient.eq_zero_iff_mem.mp (by change Q (e' - a₀ * b₀) = 0; rw [map_sub, map_mul, hqa,
      hqb, hab, sub_self]))
    (Ideal.Quotient.eq_zero_iff_mem.mp (by change Q (f' - b₀ * a₀) = 0; rw [map_sub, map_mul, hqa,
      hqb, hba, sub_self]))
  have hregOp : IsVonNeumannRegular (he'.map Q).Cornerᵐᵒᵖ :=
    P_14.symmetric (cornerRegular hreg (he'.map Q))
  have hsaOp : P_177.left (he'.map Q).Cornerᵐᵒᵖ :=
    P_177.well_defined (RingRelationMeta.cornerOp (he'.map Q)).symm
      (MP_7_P_177 (RingRelationMeta.idemOp (he'.map Q)) hsa)
  have hss := socle_eq_top_of_natInterpolation hregOp
    (isSemiprime_of_isVonNeumannRegular hregOp) hsaOp (T_552_mirror hsaOp)
    (corner_op_interpolation hfi hnil he' hf' hf'e' hiso')
  let _ : IsSemisimpleRing (he'.map Q).Corner :=
    isSemisimpleRing_mulOpposite_iff.mp ((socle_eq_top_iff_isSemisimpleRing _).mp hss)
  exact CSRegSocle.mem_socle_of_isSemisimpleRing_corner hreg (he'.map Q)

end FISemiArtinian
end DartLean

/-! ## The Jacobson top of a semi-Artinian FI-injective ring

Exchange separates a disjoint pair of left ideals by an idempotent when one left ideal is
finitely generated. The cyclic-separation argument for FI-injectivity then makes the images
of nilpotents regular. Nilpotents lift through the nil Jacobson radical. Loewy induction over
regular ideals gives regularity of the top because its quotients by regular ideals are
semiprime.
-/

namespace DartLean
namespace FISemiArtinian

universe u

variable {R : Type u} [Ring R]

private theorem exchangeSeparator (hfi : P_108.left R) (hex : P_47 R)
    {P C : Submodule R R} (hCP : Disjoint C P) (hP : P.FG) :
    ∃ Q : Submodule R R, C ≤ Q ∧ Disjoint Q P ∧ Q.FG := by
  obtain ⟨c, hc, hp⟩ := FIInjective.exists_mul_of_disjoint hfi hCP hP
  obtain ⟨r, s, he, hf, hsum⟩ := hex c (1 - c) (by abel)
  let e := c * r
  let f := (1 - c) * s
  have hef : e + f = 1 := hsum
  have hff : f * f = f := hf.eq
  have hC (x : R) (hx : x ∈ C) : x * e = 0 := by
    change x * (c * r) = 0
    rw [← mul_assoc, hc x hx, zero_mul]
  have hP' (x : R) (hx : x ∈ P) : x * f = 0 := by
    change x * ((1 - c) * s) = 0
    rw [← mul_assoc, mul_sub, mul_one, hp x hx, sub_self, zero_mul]
  refine ⟨Ideal.span {f}, ?_, ?_, Submodule.fg_span_singleton f⟩
  · intro x hx
    apply Ideal.mem_span_singleton'.mpr
    refine ⟨x, ?_⟩
    have := congrArg (x * ·) hef
    rwa [mul_add, hC x hx, zero_add, mul_one] at this
  · rw [Submodule.disjoint_def]
    intro x hxQ hxP
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp hxQ
    simpa only [mul_assoc, hff] using hP' (y * f) hxP

private theorem semiprime_mod_regular_ideal
    (hsq : ∀ a : R, a * a = 0 → ∃ b : R, a * b * a = a)
    {I : Ideal R} [I.IsTwoSided] (hI : ∀ a ∈ I, ∃ b : R, a * b * a = a)
    {a : R} (ha : ∀ b : R, a * b * a ∈ I) : a ∈ I := by
  have ha2 : a * a ∈ I := by simpa using ha 1
  obtain ⟨y, hy⟩ := hI (a * a) ha2
  let d := y * (a * a)
  have hd : d ∈ I := I.mul_mem_left y ha2
  have ha2d : a * a * d = a * a := by simpa [d, mul_assoc] using hy
  let w := a * (1 - d)
  have hzero : (a * a) * (1 - d) = 0 := by
    rw [mul_sub, mul_one, ha2d, sub_self]
  have haw : a * w = 0 := by rw [show a * w = a * a * (1 - d) by simp [w, mul_assoc], hzero]
  have hdw : d * w = 0 := by
    have : d * w = (y * a) * (a * w) := by simp [d, mul_assoc]
    rw [this, haw, mul_zero]
  have hw : w * w = 0 := by
    have : w * w = a * w - a * (d * w) := by rw [show w * w = (a * (1 - d)) * w by rfl]; noncomm_ring
    rw [this, haw, hdw, mul_zero, sub_self]
  obtain ⟨b, hb⟩ := hsq w hw
  have hwI : w ∈ I := by
    rw [← hb, show w * b * w = (a * ((1 - d) * b) * a) * (1 - d) by simp [w, mul_assoc]]
    exact I.mul_mem_right _ (ha _)
  have hadd : w + a * d = a := by rw [show w = a * (1 - d) by rfl]; noncomm_ring
  exact hadd ▸ I.add_mem hwI (I.mul_mem_left _ hd)

private theorem regular_of_squareZero_regular
    (hsq : ∀ a : R, a * a = 0 → ∃ b : R, a * b * a = a) (hsa : P_177.left R) :
    IsVonNeumannRegular R := by
  have key : ∀ z ∈ (⊤ : Ideal R), ∃ c : R, z * c * z = z := by
    refine semiArtinian_induction (fun I => ∀ z ∈ I, ∃ c : R, z * c * z = z)
      (fun z hz => ⟨0, by simp [(Submodule.mem_bot R).mp hz]⟩)
      (fun c hne hdir hc z hz => ?_) (fun I hI2 hIC hItop => ?_)
    · obtain ⟨J, hJc, hzJ⟩ := (Submodule.mem_sSup_of_directed hne hdir).mp hz
      exact (hc J hJc).2 z hzJ
    · let _ := hI2
      let f := Ideal.Quotient.mk I
      have hsurj := Ideal.Quotient.mk_surjective (I := I)
      let _ : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hItop
      have hsp (a : R ⧸ I) (ha : ∀ r : R ⧸ I, a * r * a = 0) : a = 0 := by
        obtain ⟨a, rfl⟩ := hsurj a
        apply Ideal.Quotient.eq_zero_iff_mem.mpr
        exact semiprime_mod_regular_ideal hsq hIC fun r =>
          Ideal.Quotient.eq_zero_iff_mem.mp (by simpa only [map_mul] using ha (f r))
      refine ⟨Ideal.comap f (Ring.socle (R ⧸ I)), ?_, inferInstance, fun z hz => ?_⟩
      · refine lt_of_le_of_ne (fun x hx => ?_) fun hcon =>
          socle_ne_bot_of_semiArtinian (p177_quotient I hsa) ?_
        · change f x ∈ Ring.socle _
          rw [show f x = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hx]
          exact (Ring.socle _).zero_mem
        · rw [← Ideal.map_comap_of_surjective f hsurj (Ring.socle _), ← hcon]
          exact Ideal.map_quotient_self (I := I)
      · obtain ⟨c', hc'⟩ := exists_mul_mul_self_of_mem_socle hsp (Ideal.mem_comap.mp hz)
        obtain ⟨c, rfl⟩ := hsurj c'
        have hu : z - z * c * z ∈ I := by
          apply Ideal.Quotient.eq_zero_iff_mem.mp
          change f (z - z * c * z) = 0
          rw [map_sub, map_mul, map_mul, hc', sub_self]
        obtain ⟨w, hw⟩ := hIC _ hu
        refine ⟨c + (1 - c * z) * w * (1 - z * c), ?_⟩
        calc
          _ = z * c * z + (z - z * c * z) * w * (z - z * c * z) := by noncomm_ring
          _ = z := by rw [hw]; abel
  intro z
  obtain ⟨c, hc⟩ := key z Submodule.mem_top
  exact ⟨c, hc.symm⟩

/-- FI-injectivity, exchange and a nil Jacobson radical make all square-zero elements of the
Jacobson top regular. -/
theorem squareZero_regular_top (hfi : P_108.left R) (hex : P_47 R)
    (hnil : ∀ a ∈ Ring.jacobson R, IsNilpotent a)
    (a : R ⧸ Ring.jacobson R) (ha : a * a = 0) :
    ∃ b : R ⧸ Ring.jacobson R, a * b * a = a := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨n, hn⟩ := hnil (x ^ 2)
    (Ideal.Quotient.eq_zero_iff_mem.mp (by simpa only [pow_two, map_mul] using ha))
  obtain ⟨b, hb⟩ := FIPiRegular.regular_image_of_isNilpotent hfi (exchangeSeparator hfi hex)
    ⟨2 * n, by rw [pow_mul, hn]⟩
  exact ⟨b, hb.symm⟩

/-- The Jacobson top is regular and the radical is nil when an FI-injective ring is
semi-Artinian on either side. -/
theorem regularTop (hfi : P_108.left R) (hsa : P_177.left R ∨ P_177.right R) :
    IsVonNeumannRegular (R ⧸ Ring.jacobson R) ∧ (∀ a ∈ Ring.jacobson R, IsNilpotent a) := by
  have hn : ∀ a ∈ Ring.jacobson R, IsNilpotent a := by
    intro a ha
    rcases hsa with h | h
    · exact isNilpotent_of_mem_jacobson_of_semiArtinian h ha
    · obtain ⟨n, hn⟩ := isNilpotent_of_mem_jacobson_of_semiArtinian h
        (TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr ha)
      exact ⟨n, by simpa using congrArg MulOpposite.unop hn⟩
  refine ⟨?_, hn⟩
  rcases hsa with h | h
  · exact regular_of_squareZero_regular (squareZero_regular_top hfi (T_563_mirror h) hn)
      (p177_quotient _ h)
  · apply isVonNeumannRegular_of_op
    refine regular_of_squareZero_regular (fun a ha => ?_)
      (MaxRingSA.P_177_right_of_surjective (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective h)
    obtain ⟨b, hb⟩ := squareZero_regular_top hfi (T_563 h) hn a.unop
      (by simpa using congrArg MulOpposite.unop ha)
    exact ⟨MulOpposite.op b, MulOpposite.unop_injective (by simpa [mul_assoc] using hb)⟩

end FISemiArtinian
end DartLean

namespace DartLean
namespace FISemiArtinian

open MulOpposite

universe u

variable {R : Type u} [Ring R]

theorem topSemiArtinian
    (hreg : IsVonNeumannRegular (R ⧸ Ring.jacobson R)) (hsa : P_177.left R ∨ P_177.right R) :
    P_177.left (R ⧸ Ring.jacobson R) ∧ P_177.right (R ⧸ Ring.jacobson R) := by
  let A := R ⧸ Ring.jacobson R
  rcases hsa with h | h
  · have hleft := p177_quotient (Ring.jacobson R) h
    exact ⟨hleft, (T_100189_iff.mpr ⟨hreg, hleft⟩).2⟩
  · have hright : P_177.right A :=
      MaxRingSA.P_177_right_of_surjective (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective h
    exact ⟨(T_100189_iff.mp ⟨hreg, hright⟩).2, hright⟩

/-- Off-diagonal elements of the regular Jacobson top lie in its socle. -/
theorem offDiagonal_mem_socle (hfi : P_108.left R)
    (hnil : ∀ a ∈ Ring.jacobson R, IsNilpotent a)
    (hreg : IsVonNeumannRegular (R ⧸ Ring.jacobson R))
    (hsa : P_177.right (R ⧸ Ring.jacobson R))
    {e : R ⧸ Ring.jacobson R} (he : IsIdempotentElem e) (r : R ⧸ Ring.jacobson R) :
    e * r * (1 - e) ∈ Ring.socle (R ⧸ Ring.jacobson R) := by
  let x := e * r * (1 - e)
  obtain ⟨y, hy⟩ := hreg x
  have hex : e * x = x := by simp [x, ← mul_assoc, he.eq]
  have hxe : x * (1 - e) = x := by
    change e * r * (1 - e) * (1 - e) = e * r * (1 - e)
    rw [mul_assoc (e * r), he.one_sub.eq]
  let t := (1 - e) * y * e
  have hxtx : x * t * x = x := by
    calc x * t * x = (x * (1 - e)) * y * (e * x) := by dsimp [t]; noncomm_ring
      _ = x := by rw [hxe, hex, ← hy]
  let f := t * x
  let p := x * t
  have hf : IsIdempotentElem f := by
    change (t * x) * (t * x) = t * x
    calc _ = t * (x * t * x) := by noncomm_ring
      _ = _ := by rw [hxtx]
  have hp : IsIdempotentElem p := by
    change (x * t) * (x * t) = x * t
    calc _ = (x * t * x) * t := by noncomm_ring
      _ = _ := by rw [hxtx]
  have hxx : x * x = 0 := by
    calc x * x = e * r * ((1 - e) * e) * r * (1 - e) := by dsimp [x]; noncomm_ring
      _ = 0 := by rw [he.one_sub_mul_self, mul_zero, zero_mul, zero_mul]
  have htt : t * t = 0 := by
    calc t * t = (1 - e) * y * (e * (1 - e)) * y * e := by dsimp [t]; noncomm_ring
      _ = 0 := by rw [he.mul_one_sub_self, mul_zero, zero_mul, zero_mul]
  have hfp : f * p = 0 := by
    calc f * p = t * (x * x) * t := by dsimp [f, p]; noncomm_ring
      _ = 0 := by rw [hxx, mul_zero, zero_mul]
  have hpf : p * f = 0 := by
    calc p * f = x * (t * t) * x := by dsimp [f, p]; noncomm_ring
      _ = 0 := by rw [htt, mul_zero, zero_mul]
  have hiso : IsoIdemElem f p := ⟨t, x, rfl, rfl⟩
  have hfsoc := mem_socle_of_equivalent_orthogonal_top hfi hnil hreg hsa hf hp hfp hpf hiso
  have h := (Ring.socle (R ⧸ Ring.jacobson R)).mul_mem_left x hfsoc
  change x * (t * x) ∈ Ring.socle _ at h
  rwa [← mul_assoc, hxtx] at h

theorem topMax (hfi : P_108.left R) (hsa : P_177.left R ∨ P_177.right R) :
    P_50 R ∧ P_148.left (R ⧸ Ring.jacobson R) ∧ P_148.right (R ⧸ Ring.jacobson R) := by
  let A := R ⧸ Ring.jacobson R
  obtain ⟨hreg, hnil⟩ := regularTop hfi hsa
  have hoff := fun e (he : IsIdempotentElem e) r =>
    offDiagonal_mem_socle hfi hnil hreg (topSemiArtinian hreg hsa).2 he r
  have hregOp : IsVonNeumannRegular Aᵐᵒᵖ := P_14.symmetric hreg
  have hoffOp (e : Aᵐᵒᵖ) (he : IsIdempotentElem e) (r : Aᵐᵒᵖ) :
      e * r * (1 - e) ∈ Ring.socle Aᵐᵒᵖ := by
    have hu : IsIdempotentElem e.unop := congrArg unop he.eq
    have hm := hoff (1 - e.unop) hu.one_sub r.unop
    rw [sub_sub_cancel] at hm
    simpa only [op_mul, op_sub, op_one, op_unop, mul_assoc] using
      SimpleInjectiveRules.op_mem_socle_op (isSemiprime_of_isVonNeumannRegular hreg) hm
  exact ⟨T_132.mpr ⟨T_152 hnil, hreg⟩,
    HereditaryFI.leftMax_of_socle_quotient (T_386 (HereditaryFI.stronglyRegular_quotient_socle hreg hoff)).1,
    HereditaryFI.leftMax_of_socle_quotient (T_386 (HereditaryFI.stronglyRegular_quotient_socle hregOp hoffOp)).1⟩

theorem rightMax_of_leftSA (hSA : P_177.left R)
    (hq : P_148.right (R ⧸ Ring.jacobson R)) : P_148.right R :=
  MarkovMaxPI.P_148_left_of_quotient_jacobson
    (P_148.well_defined (P50.opQuotJacobsonEquiv R) hq) (T_555_mirror hSA)

theorem leftFI_leftSA (hfi : P_108.left R) (hsa : P_177.left R) :
    P_50 R ∧ P_148.right R := by
  obtain ⟨h50, _, hqr⟩ := topMax hfi (.inl hsa)
  exact ⟨h50, rightMax_of_leftSA hsa hqr⟩

theorem leftFI_rightSA (hfi : P_108.left R) (hsa : P_177.right R) :
    P_50 R ∧ P_148.left R := by
  obtain ⟨h50, hql, _⟩ := topMax hfi (.inr hsa)
  exact ⟨h50, MarkovMaxPI.P_148_left_of_quotient_jacobson hql (T_555 hsa)⟩

end FISemiArtinian

variable {R : Type u} [Ring R]

/-- Right FI-injectivity and right semi-Artinianness imply semiregularity and left max. -/
@[dart_ring_theorem]
theorem T_101750 : P_108.right R ∧ P_177.right R → P_50 R ∧ P_148.left R := by
  rintro ⟨hfi, hsa⟩
  obtain ⟨h50, hmax⟩ := FISemiArtinian.leftFI_leftSA hfi hsa
  exact ⟨(SymmetricRingProperty.symmetric_iff R P_50).mpr h50,
    P_148.well_defined (RingEquiv.opOp R).symm hmax⟩

/-- Left FI-injectivity and left semi-Artinianness imply semiregularity and right max. -/
theorem T_101750_mirror : P_108.left R ∧ P_177.left R → P_50 R ∧ P_148.right R :=
  fun ⟨hfi, hsa⟩ => FISemiArtinian.leftFI_leftSA hfi hsa

end DartLean
