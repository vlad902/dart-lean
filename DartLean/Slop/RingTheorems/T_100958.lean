module

public import DartLean.RingProperties.P_5.Def
public import DartLean.RingProperties.P_70.Def
public import DartLean.Slop.RingProperties.P_92.Def
public import DartLean.Slop.RingProperties.P_97.Def
public import DartLean.Slop.Modules.ProjectiveQuotientTransfer
public import DartLean.Slop.Regular.OrthogonalLiftRegular
public import DartLean.Slop.Matrix.RegularContinuousCorners
public import DartLean.Slop.CSContinuous.CSRegularClosureChain
public import DartLean.Slop.Distributive.SerialSemiprimeNoetherian
public import DartLean.Slop.RingTheorems.T_100004
public import DartLean.Slop.RingTheorems.T_620
public import DartLean.Slop.RingTheorems.T_100229
public import DartLean.Slop.Framework.LocalStalkEngines
public import DartLean.Slop.Regular.RegularCountablyGenerated
public import DartLean.Slop.RingTheorems.T_94
public import DartLean.Slop.RingTheorems.T_105
public import DartLean.Slop.RingTheorems.T_116
public import DartLean.Slop.RingTheorems.T_138
public import DartLean.Slop.RingTheorems.T_157
public import DartLean.Slop.RingTheorems.T_100238
public import DartLean.Slop.RingTheorems.T_101421


@[expose] public section

universe u

open MulOpposite

namespace DartLean

/-! # `T_100958` — hereditary (L) ∧ continuous (R) ⟹ semisimple

No published source is known (only same-side Osofsky-type statements); the proof is this
project's own.

The radical is right T-nilpotent for free: right continuous ⟹ right CS (`T_138`, `T_157`), which
with left hereditary gives right Goldie (`T_101421`), so ACC on right annihilators (`T_116`); a right
continuous ring with that chain condition is semiprimary (`T_100238`), hence right perfect (`T_94`,
`T_105_right`).  The argument below then uses T-nilpotence as a hypothesis.

**Proof** (written for the mirror, where continuity and T-nilpotence are on the left, so that
the CS theory of `S = R/J` is native; heredity is then on the right).  Call a ring *good* if it is
right hereditary and `S = R/J` is von Neumann regular and left CS (`T100958.Good`); a left continuous
right hereditary ring is good (Utumi: `S` is regular and left CS).

1. *Corners of good rings are good* (`good_corner`): heredity passes to corners
   (`Corner.projective_corner'`), `eRe ⧸ J(eRe) ≅ ē S ē` (`CornerJ.quotientJacobsonEquiv`) and a
   corner of a regular left CS ring is regular and left CS (`CornerJ.isCSRing`).
2. *Key* (`key`): if `R` is good and `S` is not semisimple, there is `a ∈ J` such that for every
   idempotent `e` with `a = a e` the corner `eRe ⧸ J` is not semisimple.  Otherwise put
   `T = soc S` and `I = π⁻¹(T)`.  Each such `e` has `ē ∈ T`
   (`CSRegSocle.mem_socle_of_isSemisimpleRing_corner`), so `J ⊆ I²`; regularity of `S` gives
   `I ⊆ I² + J`, so `I = I²`.  Hence `R ⧸ I` is right hereditary
   (`ProjQuot.forall_projective_of_surjective`); it is a quotient of the regular Baer ring `S`
   (Baer: `T_620`), so Osofsky's lemma makes it orthogonally finite
   (`OrthLift.P_39_of_surjective`) and so semisimple; then `S ⧸ soc S` is semisimple and
   Utumi's socle argument makes `S` semisimple (`CSRegSocle.isSemisimpleRing_of_quotient_socle`).
3. *Chain*: starting from `g₀ = 1`, key in the corner `gₖ R gₖ` gives `0 ≠ aₖ ∈ gₖ J gₖ`;
   right Rickartness (heredity) gives a support `gₖ₊₁ ∈ gₖ R gₖ` with `aₖ x = 0 → gₖ₊₁ x = 0`,
   `aₖ = aₖ gₖ₊₁` and `gₖ₊₁ R gₖ₊₁ ⧸ J` again not semisimple.  Then `a₀ a₁ ⋯ aₙ ≠ 0` for every
   `n` (by induction from the right), contradicting left T-nilpotence of `J`.  So `S` is
   semisimple.
4. *Endgame*: `S` semisimple makes `R` orthogonally finite; right Rickart + orthogonally finite
   gives left Rickart (`T_100004_right`); in a left continuous ring every `x ∈ J` has essential
   left annihilator (`T_100229`), which is now a summand, so `x = 0`.  Thus `J = 0` and
   `R ≅ S` is semisimple.
-/

namespace T100958

variable {R : Type u} [Ring R]

/-- The class of rings the corner induction runs in: right hereditary, with `R ⧸ J(R)` regular
and left CS. -/
def Good (R : Type u) [Ring R] : Prop :=
  P_70.right R ∧ IsVonNeumannRegular (R ⧸ Ring.jacobson R) ∧ IsCSRing (R ⧸ Ring.jacobson R)

/-- **Right Rickart, from right heredity**, with the support written as `g = 1 - e`:
`a x = 0 ↔ g x = 0` and `a = a g`. -/
theorem exists_support (h70 : P_70.right R) (a : R) :
    ∃ g : R, IsIdempotentElem g ∧ (∀ x, a * x = 0 ↔ g * x = 0) ∧ a * g = a := by
  have hrick : IsLeftRickartRing Rᵐᵒᵖ :=
    isLeftRickartRing_of_projective_span_singleton (fun b => h70 _)
  obtain ⟨E, hE, hx⟩ := hrick (op a)
  have hE' : IsIdempotentElem E.unop := by
    change E.unop * E.unop = E.unop; rw [← unop_mul, hE.eq]
  have key : ∀ x : R, a * x = 0 ↔ E.unop * x = x := by
    intro x
    have := hx (op x)
    rw [← op_mul, op_eq_zero_iff, ← op_unop E, ← op_mul, op_inj] at this
    exact this
  refine ⟨1 - E.unop, hE'.one_sub, fun x => ?_, ?_⟩
  · rw [key, sub_mul, one_mul, sub_eq_zero, eq_comm]
  · have : a * E.unop = 0 := (key _).mpr hE'.eq
    rw [mul_sub, mul_one, this, sub_zero]

/-- **The support of a corner element can be chosen inside the corner.** -/
theorem exists_support_corner (h70 : P_70.right R) {g a : R} (hg : IsIdempotentElem g)
    (hag : a * g = a) :
    ∃ g' : R, IsIdempotentElem g' ∧ g * g' = g' ∧ g' * g = g' ∧
      (∀ x, a * x = 0 → g' * x = 0) ∧ a * g' = a := by
  obtain ⟨g'', hg'', hiff, hag''⟩ := exists_support h70 a
  have h1 : g'' * (1 - g) = 0 := (hiff _).mp (by rw [mul_sub, mul_one, hag, sub_self])
  have h2 : g'' * g = g'' := by rw [mul_sub, mul_one, sub_eq_zero] at h1; exact h1.symm
  refine ⟨g * g'', ?_, ?_, ?_, fun x hx => ?_, ?_⟩
  · change g * g'' * (g * g'') = g * g''
    rw [mul_assoc, ← mul_assoc g'' g, h2, hg''.eq]
  · rw [← mul_assoc, hg.eq]
  · rw [mul_assoc, h2]
  · rw [mul_assoc, (hiff x).mp hx, mul_zero]
  · rw [← mul_assoc, hag, hag'']

/-- **Corners of good rings are good.** -/
theorem good_corner (hR : Good R) {e : R} (he : IsIdempotentElem e) : Good he.Corner := by
  obtain ⟨h70, hreg, hcs⟩ := hR
  have he' : IsIdempotentElem (op e) := by rw [IsIdempotentElem, ← op_mul, he.eq]
  refine ⟨?_, ?_, ?_⟩
  · have : ∀ K : Ideal he'.Corner, Module.Projective he'.Corner K := fun K =>
      Corner.projective_corner' he' K h70
    exact P_70.well_defined (SerialSemiprimeNoeth.opCornerEquiv he he').symm this
  · exact DartLean.IsVonNeumannRegular.of_ringEquiv (CornerJ.quotientJacobsonEquiv he).symm
      (Corner.isVonNeumannRegular (he.map (Ideal.Quotient.mk (Ring.jacobson R))) hreg)
  · exact DartLean.isCSRing_of_ringEquiv' (CornerJ.quotientJacobsonEquiv he).symm
      (CornerJ.isCSRing (he.map (Ideal.Quotient.mk (Ring.jacobson R))) hreg hcs)

/-- A zero corner has semisimple quotient by its radical. -/
theorem isSemisimpleRing_corner_zero :
    IsSemisimpleRing ((IsIdempotentElem.zero : IsIdempotentElem (0 : R)).Corner ⧸
      Ring.jacobson (IsIdempotentElem.zero : IsIdempotentElem (0 : R)).Corner) := by
  have hsub : Subsingleton (IsIdempotentElem.zero : IsIdempotentElem (0 : R)).Corner :=
    ⟨fun x y => Subtype.ext (by
      rw [← Corner.mul_val IsIdempotentElem.zero x, ← Corner.mul_val IsIdempotentElem.zero y,
        zero_mul, zero_mul])⟩
  have : Subsingleton ((IsIdempotentElem.zero : IsIdempotentElem (0 : R)).Corner ⧸
      Ring.jacobson (IsIdempotentElem.zero : IsIdempotentElem (0 : R)).Corner) :=
    ⟨fun x y => by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [Subsingleton.elim x y]⟩
  infer_instance

/-- **Key lemma.**  In a good ring with `R ⧸ J` not semisimple some `a ∈ J` has every support
corner non-semisimple modulo its radical. -/
theorem key (hR : Good R) (hns : ¬ IsSemisimpleRing (R ⧸ Ring.jacobson R)) :
    ∃ a ∈ Ring.jacobson R, ∀ (e : R) (he : IsIdempotentElem e), a = a * e →
      ¬ IsSemisimpleRing (he.Corner ⧸ Ring.jacobson he.Corner) := by
  classical
  obtain ⟨h70, hreg, hcs⟩ := hR
  by_contra hcon
  push Not at hcon
  set J := Ring.jacobson R
  set S := R ⧸ J
  set mkJ := Ideal.Quotient.mk J
  set T := Ring.socle S
  set I : Ideal R := T.comap mkJ with hIdef
  have hmemI : ∀ x, x ∈ I ↔ mkJ x ∈ T := fun x => Iff.rfl
  have hJI : ∀ x ∈ J, x ∈ I := fun x hx => by
    rw [hmemI, Ideal.Quotient.eq_zero_iff_mem.mpr hx]; exact T.zero_mem
  -- (1) support idempotents with semisimple corner lie in `I`
  have hsupp : ∀ a ∈ J, ∃ e ∈ I, a = a * e := by
    intro a ha
    obtain ⟨e, he, hae, hss⟩ := hcon a ha
    refine ⟨e, ?_, hae⟩
    have : IsSemisimpleRing (he.map (Ideal.Quotient.mk (Ring.jacobson R))).Corner :=
      (CornerJ.quotientJacobsonEquiv he).toRingHom.isSemisimpleRing_of_surjective
        (CornerJ.quotientJacobsonEquiv he).surjective
    exact CSRegSocle.mem_socle_of_isSemisimpleRing_corner hreg
      (he.map (Ideal.Quotient.mk (Ring.jacobson R)))
  -- (2) the kernel of `Rᵐᵒᵖ → (R ⧸ I)ᵐᵒᵖ` is idempotent
  set π : Rᵐᵒᵖ →+* (R ⧸ I)ᵐᵒᵖ := RingHom.op (Ideal.Quotient.mk I) with hπ
  have hπop : ∀ x : R, π (op x) = op (Ideal.Quotient.mk I x) := fun x => rfl
  have hπsurj : Function.Surjective π := by
    intro z
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective z.unop
    exact ⟨op x, by rw [hπop, hx, op_unop]⟩
  have hπ0 : ∀ x : R, π (op x) = 0 ↔ x ∈ I := by
    intro x
    rw [hπop, op_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
  have hgen : ∀ x y : R, x ∈ I → y ∈ I → op (x * y) ∈ ProjQuot.idemSpan π := by
    intro x y hx hy
    refine Ideal.subset_span ⟨op y, op x, (hπ0 y).mpr hy, (hπ0 x).mpr hx, ?_⟩
    rw [op_mul]
  have hK : ∀ k, π k = 0 → k ∈ ProjQuot.idemSpan π := by
    intro k hk
    induction k using MulOpposite.rec' with | _ x => ?_
    have hxI : x ∈ I := (hπ0 x).mp hk
    -- regularity of `S` modulo the socle
    obtain ⟨y', hy'⟩ := hreg (mkJ x)
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y'
    have hd : x - x * y * x ∈ J := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_mul]
      change mkJ x - mkJ x * mkJ y * mkJ x = 0
      rw [← hy', sub_self]
    obtain ⟨e, heI, hde⟩ := hsupp _ hd
    have hdI : x - x * y * x ∈ I := hJI _ hd
    have hsplit : op x = op ((x - x * y * x) * e) + op (x * (y * x)) := by
      rw [← hde, ← op_add, ← mul_assoc]; congr 1; abel
    rw [hsplit]
    refine Submodule.add_mem _ (hgen _ _ hdI heI) (hgen _ _ hxI ?_)
    exact I.mul_mem_left _ hxI
  -- (3) `R ⧸ I` is semisimple
  have hher := ProjQuot.forall_projective_of_surjective π hπsurj hK h70
  set ψ : Sᵐᵒᵖ →+* (R ⧸ I)ᵐᵒᵖ := RingHom.op (Ideal.Quotient.factor (fun x hx => hJI x hx))
  have hψsurj : Function.Surjective ψ := by
    intro z
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective z.unop
    exact ⟨op (mkJ x), by
      apply unop_injective
      exact hx⟩
  have h7 : P_7 S := DartLean.P_7_of_P_110_left_of_P_73_left (fun I _ => hcs I)
    (CleanContinuous.isLeftNonsingular_of_isVonNeumannRegular hreg)
  have h7op : P_7 Sᵐᵒᵖ := (SymmetricRingProperty.symmetric_iff' S P_7).mp h7
  have h39 : P_39 (R ⧸ I)ᵐᵒᵖ :=
    OrthLift.P_39_of_surjective (DartLean.isVonNeumannRegular_op hreg) h7op ψ hψsurj hher
  have hregC : IsVonNeumannRegular (R ⧸ I)ᵐᵒᵖ :=
    DartLean.isVonNeumannRegular_of_surjective ψ hψsurj (DartLean.isVonNeumannRegular_op hreg)
  have hssop : IsSemisimpleRing (R ⧸ I)ᵐᵒᵖ :=
    OrthLift.isSemisimpleRing_of_orthogonallyFinite hregC h39
  have hssC : IsSemisimpleRing (R ⧸ I) := (SymmetricRingProperty.symmetric_iff' _ P_5).mpr hssop
  -- (4) `S ⧸ soc S` is semisimple, so `S` is
  let f : R ⧸ I →+* S ⧸ T :=
    Ideal.Quotient.lift I ((Ideal.Quotient.mk T).comp mkJ) fun x hx =>
      Ideal.Quotient.eq_zero_iff_mem.mpr ((hmemI x).mp hx)
  have : IsSemisimpleRing (S ⧸ T) := f.isSemisimpleRing_of_surjective (by
    intro z
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective s
    exact ⟨Ideal.Quotient.mk I x, rfl⟩)
  exact hns (CSRegSocle.isSemisimpleRing_of_quotient_socle hreg hcs)

/-- An idempotent whose corner is not semisimple modulo its radical. -/
def Bad (g : R) : Prop :=
  ∃ hg : IsIdempotentElem g, ¬ IsSemisimpleRing (hg.Corner ⧸ Ring.jacobson hg.Corner)

/-- **One step of the chain.** -/
theorem step (hR : Good R) {g : R} (hgb : Bad g) :
    ∃ a ∈ Ring.jacobson R, g * a = a ∧ a ≠ 0 ∧ ∃ g' : R, Bad g' ∧ ∀ x, a * x = 0 → g' * x = 0 := by
  obtain ⟨hg, hns⟩ := hgb
  obtain ⟨a', ha'J, ha'⟩ := key (good_corner hR hg) hns
  have haJ : a'.val ∈ Ring.jacobson R := (DartLean.mem_corner_jacobson_iff hg (q := a')).mp ha'J
  have hga : g * a'.val = a'.val := Corner.mul_val hg a'
  have hag : a'.val * g = a'.val := Corner.val_mul hg a'
  obtain ⟨g', hg', hgg', hg'g, hann, hag'⟩ := exists_support_corner hR.1 hg hag
  have hmem : g' ∈ Subsemigroup.corner g := (Subsemigroup.mem_corner_iff hg).mpr ⟨hgg', hg'g⟩
  set e : hg.Corner := ⟨g', hmem⟩
  have he : IsIdempotentElem e := Subtype.ext hg'.eq
  have hae : a' = a' * e := Subtype.ext hag'.symm
  have hns' := ha' e he hae
  have hbad : Bad g' := ⟨hg', fun hss => hns' (by
    have := hss
    exact isSemisimpleRing_quotient_jacobson_of_ringEquiv
      (CornerJ.cornerCornerEquiv hg he hg').symm)⟩
  refine ⟨a'.val, haJ, hga, fun h0 => ?_, g', hbad, hann⟩
  -- `a = 0` would force `g' = 0`, whose corner is trivial
  have hg'0 : g' = 0 := by simpa using hann 1 (by rw [h0, zero_mul])
  obtain ⟨hz, hzns⟩ := hbad
  subst hg'0
  exact hzns isSemisimpleRing_corner_zero

end T100958

open T100958 in
/-- The opposite form of **T_100958**, with T-nilpotence as a hypothesis: hereditary (R) ∧
continuous (L) ∧ T-nilpotent radical (L) ⟹ semisimple. -/
theorem T_100958_mirror {R : Type u} [Ring R] :
    P_70.right R ∧ P_92.left R ∧ P_97.left R → P_5 R := by
  rintro ⟨h70, h92, h97⟩
  obtain ⟨hcs, hC2⟩ := (p92_left_iff R).mp h92
  have hsemi : IsSemiregularRing R := isSemiregularRing_of_isCSRing_of_isC2 hcs hC2
  have hreg : IsVonNeumannRegular (R ⧸ Ring.jacobson R) :=
    isVonNeumannRegular_quotient_of_isSemiregularRing hsemi
  have hR : T100958.Good R := ⟨h70, hreg, CleanContinuous.isCSRing_quotient_jacobson hcs hC2⟩
  -- Step A: `R ⧸ J` is semisimple
  have hS : IsSemisimpleRing (R ⧸ Ring.jacobson R) := by
    by_contra hns
    have hbad1 : Bad (1 : R) := ⟨IsIdempotentElem.one, fun hss => hns (by
      have := hss
      exact isSemisimpleRing_quotient_jacobson_of_ringEquiv Corner.oneEquiv)⟩
    have hstep : ∀ g : {g : R // Bad g}, ∃ p : R × {g : R // Bad g},
        p.1 ∈ Ring.jacobson R ∧ g.val * p.1 = p.1 ∧ p.1 ≠ 0 ∧ ∀ x, p.1 * x = 0 → p.2.val * x = 0 := by
      rintro ⟨g, hg⟩
      obtain ⟨a, haJ, hga, ha0, g', hg', hann⟩ := step hR hg
      exact ⟨(a, ⟨g', hg'⟩), haJ, hga, ha0, hann⟩
    choose F hF using hstep
    let seq : ℕ → {g : R // Bad g} := fun n => Nat.rec ⟨1, hbad1⟩ (fun _ g => (F g).2) n
    have hseq : ∀ n, seq (n + 1) = (F (seq n)).2 := fun n => rfl
    let a : ℕ → R := fun n => (F (seq n)).1
    have hprod : ∀ m k, (List.ofFn fun i : Fin (m + 1) => a (k + i)).prod ≠ 0 ∧
        (seq k).val * (List.ofFn fun i : Fin (m + 1) => a (k + i)).prod =
          (List.ofFn fun i : Fin (m + 1) => a (k + i)).prod := by
      intro m
      induction m with
      | zero =>
        intro k
        simp only [zero_add, List.ofFn_succ, List.ofFn_zero,
          List.prod_cons, List.prod_nil, mul_one]
        exact ⟨(hF (seq k)).2.2.1, (hF (seq k)).2.1⟩
      | succ m ih =>
        intro k
        have hsplit : (List.ofFn fun i : Fin (m + 1 + 1) => a (k + i)).prod =
            a k * (List.ofFn fun i : Fin (m + 1) => a (k + 1 + i)).prod := by
          rw [List.ofFn_succ, List.prod_cons]
          refine congrArg₂ (· * ·) (by simp) ?_
          congr 2
          funext i
          simp only [Fin.val_succ]
          rw [show k + (↑i + 1) = k + 1 + ↑i by omega]
        rw [hsplit]
        obtain ⟨hne, hfix⟩ := ih (k + 1)
        refine ⟨fun h0 => hne ?_, ?_⟩
        · have := (hF (seq k)).2.2.2 _ h0
          rw [← hseq] at this
          rw [← hfix, this]
        · rw [← mul_assoc, (hF (seq k)).2.1]
    obtain ⟨n, hn⟩ := h97 a fun i => (hF (seq i)).1
    exact (hprod n 0).1 (by simpa using hn)
  -- Step B: `J = 0`
  have horth : P_39 R := by
    rintro ⟨e, he, hne⟩
    have := hS
    have hnoeth : IsNoetherianRing (R ⧸ Ring.jacobson R) := inferInstance
    refine orthogonallyFinite_of_isNoetherianRing hnoeth
      ⟨fun n => Ideal.Quotient.mk _ (e n), ⟨fun n => (he.idem n).map _, fun i j hij => ?_⟩,
        fun n hn => hne n ?_⟩
    · simp only [← map_mul, he.ortho hij, map_zero]
    · exact eq_zero_of_isIdempotentElem_of_mem_jacobson (he.idem n)
        (Ideal.Quotient.eq_zero_iff_mem.mp hn)
  have h72r : P_72.right R :=
    (DartLean.T_100045Aux.p_72_left_iff_isLeftRickartRing (R := Rᵐᵒᵖ)).mpr
      (isLeftRickartRing_of_projective_span_singleton (fun b => h70 _))
  have h72 : P_72.left R := T_100004_right ⟨horth, h72r⟩
  have hJ : Ring.jacobson R = ⊥ := by
    refine eq_bot_iff.mpr fun x hx => ?_
    obtain ⟨p, hp⟩ := h72 x
    have hess := isEssential_leftAnnihilator_of_mem_jacobson_of_p92 h92 hx
    have hL : leftAnnihilator {x} = LinearMap.ker (LinearMap.mulRight R x) := by
      ext y; simp
    have hp0 : p = ⊥ := by
      by_contra hp0
      apply hess p hp0
      rw [hL]; exact hp.disjoint.eq_bot
    have htop : LinearMap.ker (LinearMap.mulRight R x) = ⊤ := by
      have := hp.sup_eq_top; rwa [hp0, sup_bot_eq] at this
    have h1 : (1 : R) ∈ LinearMap.ker (LinearMap.mulRight R x) := by rw [htop]; trivial
    simpa using h1
  have := hS
  refine (Ideal.Quotient.lift (Ring.jacobson R) (RingHom.id R) fun x hx => ?_)
    |>.isSemisimpleRing_of_surjective ?_
  · rw [hJ] at hx; exact (Submodule.mem_bot _).mp hx
  · intro x; exact ⟨Ideal.Quotient.mk _ x, rfl⟩

/-- **T_100958**: hereditary (L) ∧ continuous (R) ⟹ semisimple. -/
@[dart_ring_theorem]
theorem T_100958 {R : Type u} [Ring R] : P_70.left R ∧ P_92.right R → P_5 R := by
  rintro ⟨h70, h92⟩
  have h110 : P_110.right R := T_157 (R := Rᵐᵒᵖ) (T_138 (R := Rᵐᵒᵖ) h92)
  have h89 : P_89.right R := (T_116.mp (T_101421 ⟨h70, h110⟩).2).1
  have h20 : P_20 R := (SymmetricRingProperty.symmetric_iff' R P_20).mpr
    (T_100238 (R := Rᵐᵒᵖ) ⟨h92, h89⟩)
  have h97 : P_97.right R := (T_105_right.mp (T_94 h20).2).1
  refine (SymmetricRingProperty.symmetric_iff' R P_5).mpr (T_100958_mirror (R := Rᵐᵒᵖ)
    ⟨(RingProperty.left_iff_right_op R).mp h70, h92, h97⟩)

end DartLean
