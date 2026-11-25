module

public import DartLean.Slop.RingProperties.P_29.Def
public import DartLean.Slop.RingProperties.P_50.Def
public import DartLean.Slop.RingProperties.P_79.Def
public import DartLean.Slop.Regular.VonNeumannRegular
public import DartLean.Slop.Radicals.JacobsonQuasiRegular
public import DartLean.Slop.FPF.FPFCharacterObstruction
public import Mathlib.RingTheory.SimpleModule.WedderburnArtin
public import Mathlib.Order.Zorn

/-! # Semiregular right FPF rings with simple top

Let `R` be semiregular (`B = R ⧸ J(R)` von Neumann regular, idempotents lift modulo `J(R)`) and
right FPF, with `B` simple but not Artinian. Then some `x ≠ 0` has the image of its left
annihilator `l(x)` in `B` essential and proper; in particular `l(x)` is not finitely generated
(`isArtinianRing_of_fg_ker_mulRight`). The proof (an elementary rewrite of the injective-hull
argument):

1. *Splitting.* A nonzero idempotent `h` of a regular ring that admits no idempotent strictly
   between `0` and `h` generates a minimal left ideal `Bh` (`isAtom_span_of_primitive`); a simple
   ring with a minimal left ideal is Artinian. So in non-Artinian `B` every nonzero idempotent
   splits (`exists_split`).
2. *Adding a summand.* If `F, Q` are idempotents of `R` and `Q - Q w (1 - F) Q ∈ J(R)`, then
   `F' = F + (1 - F) Q σ` (for a suitable `σ` with `σ Q = Q`, `σ F = 0`) is an idempotent fixing
   `F` and `Q` from the left (`extend_fixer`, `exists_sigma`).
3. *Zorn.* Among the right ideals `S` of `R` in which every element `y` has an idempotent
   `F ∈ S` with `F y = y`, and with `S + J(R) ≠ R` (`Good`), a maximal one has left annihilator
   inside `J(R)` (`mem_jacobson_of_maximal`): otherwise steps 1 and 2 enlarge it.
4. *FPF.* Then `R ⧸ S` is a cyclic right module whose dual is killed by `J(R)` modulo
   `J(R)`, so it is not a generator; right FPF makes it unfaithful, giving `x ≠ 0` with
   `R x ⊆ S` (`exists_ne_zero_of_fpf`).
5. *Essentiality.* For such `x`, every `b v` (`v ∈ B`) lifts to `a` with `a x ∈ S`; its fixer
   `F` gives `(1 - F) a ∈ l(x)`, whose image `(1 - F̄) b v` is nonzero once `b v ∉ S̄`, and such
   `b` exists by simplicity of `B`. So the image of `l(x)` meets every nonzero left ideal of
   `B` and is proper, hence is not of the form `B e` (`false_of_fg`).
-/

@[expose] public section

namespace DartLean

namespace FPFSimpleTop

open MulOpposite

universe u

/-! ### Step 1: splitting idempotents in a simple non-Artinian regular ring -/

section Split

variable {B : Type*} [Ring B]

/-- A nonzero idempotent `h` of a regular ring with no idempotent strictly between `0` and `h`
generates a minimal left ideal. -/
theorem isAtom_span_of_primitive (hreg : IsVonNeumannRegular B) {h : B} (hh : IsIdempotentElem h)
    (h0 : h ≠ 0)
    (hprim : ∀ e : B, IsIdempotentElem e → e * h = e → h * e = e → e = 0 ∨ e = h) :
    IsAtom (Ideal.span {h} : Ideal B) := by
  refine ⟨fun hb => h0 ?_, fun L hL => ?_⟩
  · have : h ∈ (Ideal.span {h} : Ideal B) := Ideal.mem_span_singleton_self h
    rwa [hb, Ideal.mem_bot] at this
  by_contra hL0
  obtain ⟨x, hxL, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL0
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (hL.le hxL)
  have hxh : x * h = x := by rw [← hc, mul_assoc, hh.eq]
  obtain ⟨y, hy⟩ := hreg x
  set e := y * x with he_def
  have hee : e * e = e := by rw [he_def, mul_assoc, ← mul_assoc x y x, ← hy]
  have heh : e * h = e := by rw [he_def, mul_assoc, hxh]
  have h1 : IsIdempotentElem (h * e) := by
    change h * e * (h * e) = h * e
    rw [mul_assoc, ← mul_assoc e h e, heh, hee]
  rcases hprim (h * e) h1 (by rw [mul_assoc, heh]) (by rw [← mul_assoc, hh.eq]) with h2 | h2
  · apply hx0
    have : e = 0 := by
      calc e = e * e := hee.symm
        _ = e * h * e := by rw [heh]
        _ = 0 := by rw [mul_assoc, h2, mul_zero]
    rw [hy, mul_assoc, ← he_def, this, mul_zero]
  · apply hL.not_ge
    rw [Ideal.span_singleton_le_iff_mem, ← h2, he_def, ← mul_assoc]
    exact L.mul_mem_left _ hxL

/-- **In a simple, regular, non-Artinian ring every nonzero idempotent splits.** -/
theorem exists_split [IsSimpleRing B] (hreg : IsVonNeumannRegular B) (hna : ¬ IsArtinianRing B)
    {h : B} (hh : IsIdempotentElem h) (h0 : h ≠ 0) :
    ∃ q : B, IsIdempotentElem q ∧ q * h = q ∧ h * q = q ∧ q ≠ 0 ∧ q ≠ h := by
  by_contra hcon
  push Not at hcon
  apply hna
  have hat := isAtom_span_of_primitive hreg hh h0 fun e he heh hhe => by
    by_contra hne
    push Not at hne
    exact hne.2 (hcon e he heh hhe hne.1)
  have key : (∃ I : Ideal B, IsAtom I) ↔ IsArtinianRing B := (IsSimpleRing.tfae (R := B)).out 3 2
  exact key.mp ⟨_, hat⟩

end Split

/-! ### Step 2: adding an idempotent to a fixer -/

section Extend

variable {R : Type*} [Ring R]

/-- **Adding a summand to a fixing idempotent.** If `F, Q` are idempotent and `σ Q = Q`,
`σ F = 0`, then `F + (1 - F) Q σ` is an idempotent fixing `F` and `Q` from the left. -/
theorem extend_fixer {F Q σ : R} (hF : F * F = F) (hQ : Q * Q = Q) (hσQ : σ * Q = Q)
    (hσF : σ * F = 0) :
    (F + (1 - F) * Q * σ) * (F + (1 - F) * Q * σ) = F + (1 - F) * Q * σ ∧
      (F + (1 - F) * Q * σ) * F = F ∧ (F + (1 - F) * Q * σ) * Q = Q := by
  have h1 : σ * (1 - F) = σ := by rw [mul_sub, mul_one, hσF, sub_zero]
  have h2 : F * (1 - F) = 0 := by rw [mul_sub, mul_one, hF, sub_self]
  have hHF : (1 - F) * Q * σ * F = 0 := by rw [mul_assoc, hσF, mul_zero]
  have hFH : F * ((1 - F) * Q * σ) = 0 := by rw [← mul_assoc, ← mul_assoc, h2, zero_mul, zero_mul]
  have hHQ : (1 - F) * Q * σ * Q = (1 - F) * Q := by rw [mul_assoc, hσQ, mul_assoc, hQ]
  have hHH : (1 - F) * Q * σ * ((1 - F) * Q * σ) = (1 - F) * Q * σ := by
    calc _ = (1 - F) * Q * (σ * (1 - F)) * Q * σ := by simp only [mul_assoc]
      _ = _ := by rw [h1, mul_assoc ((1 - F) * Q) σ Q, hσQ, mul_assoc (1 - F) Q Q, hQ]
  refine ⟨?_, ?_, ?_⟩
  · rw [add_mul, mul_add, mul_add, hF, hFH, hHF, hHH, add_zero, zero_add]
  · rw [add_mul, hF, hHF, add_zero]
  · rw [add_mul, hHQ, ← add_mul, add_sub_cancel, one_mul]

/-- The auxiliary `σ` of `extend_fixer`: if `Q` is idempotent and `Q - Q w (1 - F) Q ∈ J(R)`, some
`σ` has `σ Q = Q` and `σ F = 0` (`F` idempotent). -/
theorem exists_sigma {F Q w : R} (hF : F * F = F) (hQ : Q * Q = Q)
    (hj : Q - Q * w * (1 - F) * Q ∈ Ring.jacobson R) : ∃ σ : R, σ * Q = Q ∧ σ * F = 0 := by
  obtain ⟨u, hu⟩ := isUnit_one_sub_of_mem_jacobson hj
  have ht : Q * w * (1 - F) * Q = (u : R) * Q := by
    rw [hu, sub_mul, one_mul, sub_mul, hQ, mul_assoc (Q * w * (1 - F)) Q Q, hQ, sub_sub_cancel]
  refine ⟨Q * ↑u⁻¹ * (Q * w * (1 - F)), ?_, ?_⟩
  · rw [mul_assoc, ht, ← mul_assoc, mul_assoc Q, Units.inv_mul, mul_one, hQ]
  · have h0 : (1 - F) * F = 0 := by rw [sub_mul, one_mul, hF, sub_self]
    simp only [mul_assoc, h0, mul_zero]

end Extend

/-- In a regular ring, if `h f = 0` and `h q = q` with `q` idempotent, then `q = q z (1 - f) q`
for some `z` (the right ideals `f B` and `q B` are independent, so `(1 - f)` is injective on
`q B`). -/
theorem exists_mul_mul_eq {B : Type*} [Ring B] (hreg : IsVonNeumannRegular B) {f q h : B}
    (hhf : h * f = 0) (hhq : h * q = q) : ∃ z : B, q * z * (1 - f) * q = q := by
  obtain ⟨z, hzdef⟩ : ∃ z, z = (1 - f) * q := ⟨_, rfl⟩
  obtain ⟨z', hz⟩ := hreg z
  refine ⟨z', ?_⟩
  have hk1 : (1 - f) * (q - q * z' * z) = 0 := by
    have : (1 - f) * (q - q * z' * z) = z - z * z' * z := by rw [hzdef]; noncomm_ring
    rw [this, ← hz, sub_self]
  have hk2 : q - q * z' * z = f * (q - q * z' * z) := by
    rw [← sub_eq_zero, ← hk1]; noncomm_ring
  have hk3 : h * (q - q * z' * z) = q - q * z' * z := by
    simp only [mul_sub, ← mul_assoc, hhq]
  have hk : q - q * z' * z = 0 := by rw [← hk3, hk2, ← mul_assoc, hhf, zero_mul]
  rw [sub_eq_zero] at hk
  conv_rhs => rw [hk, hzdef]
  simp only [mul_assoc]

/-! ### Step 3: a maximal "fixable" right ideal -/

section Main

variable {R : Type u} [Ring R]

/-- A right ideal `S` of `R` in which every element is fixed from the left by an idempotent of
`S`, with `S + J(R) ≠ R`. -/
structure Good (S : Set R) : Prop where
  zero_mem : (0 : R) ∈ S
  add_mem : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S
  mul_mem : ∀ x ∈ S, ∀ r : R, x * r ∈ S
  fixer : ∀ y ∈ S, ∃ F ∈ S, F * F = F ∧ F * y = y
  proper : ∀ s ∈ S, 1 - s ∉ Ring.jacobson R

/-- A maximal `Good` set exists (Zorn), as soon as `J(R) ≠ R`. -/
theorem exists_maximal (h1 : (1 : R) ∉ Ring.jacobson R) :
    ∃ S : Set R, Maximal (fun S => Good S) S := by
  have h0 : Good ({0} : Set R) :=
    { zero_mem := rfl
      add_mem := by rintro x rfl y rfl; simp
      mul_mem := by rintro x rfl r; simp
      fixer := by rintro y rfl; exact ⟨0, rfl, by simp, by simp⟩
      proper := by rintro s rfl; simpa using h1 }
  obtain ⟨m, -, hm⟩ := zorn_subset_nonempty {S : Set R | Good S} (fun c hc hch hne => by
    refine ⟨⋃₀ c, ?_, fun s hs => Set.subset_sUnion_of_mem hs⟩
    obtain ⟨t, ht⟩ := hne
    exact
      { zero_mem := ⟨t, ht, (hc ht).zero_mem⟩
        add_mem := by
          rintro x ⟨s₁, hs₁, hx⟩ y ⟨s₂, hs₂, hy⟩
          rcases hch.total hs₁ hs₂ with h | h
          · exact ⟨s₂, hs₂, (hc hs₂).add_mem x (h hx) y hy⟩
          · exact ⟨s₁, hs₁, (hc hs₁).add_mem x hx y (h hy)⟩
        mul_mem := by
          rintro x ⟨s, hs, hx⟩ r
          exact ⟨s, hs, (hc hs).mul_mem x hx r⟩
        fixer := by
          rintro y ⟨s, hs, hy⟩
          obtain ⟨F, hF, hFF, hFy⟩ := (hc hs).fixer y hy
          exact ⟨F, ⟨s, hs, hF⟩, hFF, hFy⟩
        proper := by
          rintro x ⟨s, hs, hx⟩
          exact (hc hs).proper x hx }) {0} h0
  exact ⟨m, hm⟩

/-- **A maximal `Good` right ideal has left annihilator inside `J(R)`** (for `R` semiregular with
simple, non-Artinian top). -/
theorem mem_jacobson_of_maximal (hlift : P50.LiftRad R)
    (hreg : IsVonNeumannRegular (R ⧸ Ring.jacobson R)) [IsSimpleRing (R ⧸ Ring.jacobson R)]
    (hna : ¬ IsArtinianRing (R ⧸ Ring.jacobson R)) {S : Set R} (hS : Maximal (fun S => Good S) S)
    {a : R} (ha : ∀ s ∈ S, a * s = 0) : a ∈ Ring.jacobson R := by
  set π := Ideal.Quotient.mk (Ring.jacobson R)
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  by_contra haJ
  obtain ⟨y, hy⟩ := hreg (π a)
  obtain ⟨y', rfl⟩ := hπ y
  have hidem : IsIdempotentElem (π (y' * a)) := by
    change π (y' * a) * π (y' * a) = π (y' * a)
    rw [map_mul, mul_assoc, ← mul_assoc (π a), ← hy]
  obtain ⟨H, hH, hHe⟩ := hlift (y' * a) hidem
  set h := π H with hh_def
  have hhS : ∀ s ∈ S, h * π s = 0 := fun s hs => by
    rw [hHe, map_mul, mul_assoc, ← map_mul, ha s hs, map_zero, mul_zero]
  have hH' : IsIdempotentElem h := by
    change π H * π H = π H
    rw [← map_mul, hH.eq]
  have h0 : h ≠ 0 := by
    intro h0
    apply haJ
    rw [← Ideal.Quotient.eq_zero_iff_mem, hy, mul_assoc, ← map_mul, ← hHe, h0, mul_zero]
  obtain ⟨q, hq, hqh, hhq, hq0, hqh'⟩ := exists_split hreg hna hH' h0
  obtain ⟨q', hq'⟩ := hπ q
  obtain ⟨Q, hQ, hQq⟩ := hlift q' (hq' ▸ hq)
  replace hQq : π Q = q := hQq.trans hq'
  have hgood : Good {z : R | ∃ s ∈ S, ∃ r : R, z = s + Q * r} :=
    { zero_mem := ⟨0, hS.prop.zero_mem, 0, by simp⟩
      add_mem := by
        rintro _ ⟨s, hs, r, rfl⟩ _ ⟨s', hs', r', rfl⟩
        exact ⟨s + s', hS.prop.add_mem s hs s' hs', r + r', by noncomm_ring⟩
      mul_mem := by
        rintro _ ⟨s, hs, r, rfl⟩ t
        exact ⟨s * t, hS.prop.mul_mem s hs t, r * t, by rw [add_mul, mul_assoc]⟩
      fixer := by
        rintro _ ⟨s, hs, r, rfl⟩
        obtain ⟨F, hFS, hF, hFs⟩ := hS.prop.fixer s hs
        obtain ⟨z', hz'⟩ := exists_mul_mul_eq hreg (hhS F hFS) hhq
        obtain ⟨w, rfl⟩ := hπ z'
        have hj : Q - Q * w * (1 - F) * Q ∈ Ring.jacobson R := by
          rw [← Ideal.Quotient.eq_zero_iff_mem]
          change π (Q - Q * w * (1 - F) * Q) = 0
          simp only [map_sub, map_mul, map_one, hQq]
          rw [hz', sub_self]
        obtain ⟨σ, hσQ, hσF⟩ := exists_sigma hF hQ.eq hj
        obtain ⟨e1, e2, e3⟩ := extend_fixer hF hQ.eq hσQ hσF
        refine ⟨F + (1 - F) * Q * σ,
          ⟨F * (1 - Q * σ), hS.prop.mul_mem F hFS _, σ, by noncomm_ring⟩, e1, ?_⟩
        have hs' : (F + (1 - F) * Q * σ) * s = s := by
          conv_lhs => rw [← hFs]
          rw [← mul_assoc, e2, hFs]
        rw [mul_add, hs', ← mul_assoc, e3]
      proper := by
        rintro _ ⟨s, hs, r, rfl⟩ hJ
        have e1 : (1 : R ⧸ Ring.jacobson R) = π s + q * π r := by
          have := (Ideal.Quotient.eq_zero_iff_mem).mpr hJ
          change π (1 - (s + Q * r)) = 0 at this
          rw [map_sub, map_one, map_add, map_mul, hQq, sub_eq_zero] at this
          exact this
        have e2 : h = q * π r := by
          calc h = h * 1 := (mul_one h).symm
            _ = h * π s + h * q * π r := by rw [e1, mul_add, mul_assoc]
            _ = q * π r := by rw [hhS s hs, zero_add, hhq]
        apply hqh'
        have e3 : (h - q) * h = h - q := by rw [sub_mul, hH'.eq, hqh]
        have e4 : (h - q) * (q * π r) = 0 := by
          rw [← mul_assoc, sub_mul, hhq, hq.eq, sub_self, zero_mul]
        rw [← e2, e3] at e4
        exact (sub_eq_zero.mp e4).symm }
  have hQS : Q ∈ S :=
    hS.2 hgood (fun s hs => ⟨s, hs, 0, by simp⟩) ⟨0, hS.prop.zero_mem, 1, by simp⟩
  apply hq0
  rw [← hhq, ← hQq]
  exact hhS Q hQS

/-! ### Step 4: right FPF gives an element `x ≠ 0` with `R x ⊆ S` -/

/-- **Right FPF.** If `S` is `Good` and its left annihilator lies in `J(R)`, then the cyclic right
module `R ⧸ S` is not a generator, so it is not faithful: some `x ≠ 0` has `R x ⊆ S`. -/
theorem exists_ne_zero_of_fpf (h79 : P_79.right R) [Nontrivial (R ⧸ Ring.jacobson R)]
    {S : Set R} (hS : Good S) (hann : ∀ a : R, (∀ s ∈ S, a * s = 0) → a ∈ Ring.jacobson R) :
    ∃ x : R, x ≠ 0 ∧ ∀ r : R, r * x ∈ S := by
  let L : Ideal Rᵐᵒᵖ :=
    { carrier := {z | unop z ∈ S}
      add_mem' := fun {a b} ha hb => hS.add_mem _ ha _ hb
      zero_mem' := hS.zero_mem
      smul_mem' := fun c z hz => by
        change unop (c * z) ∈ S
        rw [unop_mul]
        exact hS.mul_mem _ hz _ }
  have hL : ∀ z : Rᵐᵒᵖ, z ∈ L ↔ unop z ∈ S := fun _ => Iff.rfl
  by_contra hne
  have hne' : ∀ x : R, (∀ r : R, r * x ∈ S) → x = 0 := fun x hx =>
    by_contra fun h => hne ⟨x, h, hx⟩
  have hfaith : FaithfulSMul Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ L) := ⟨fun {c₁ c₂} h => by
    have key : ∀ r : R, r * (unop c₁ - unop c₂) ∈ S := fun r => by
      have := h (Submodule.Quotient.mk (op r))
      rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq,
        hL] at this
      simpa [mul_sub] using this
    exact unop_injective (sub_eq_zero.mp (hne' _ key))⟩
  obtain ⟨n, f, hf⟩ := h79 (Rᵐᵒᵖ ⧸ L) inferInstance hfaith
  refine not_surjective_of_character_kills_dual
    (RingHom.op (Ideal.Quotient.mk (Ring.jacobson R))) ?_ n f hf
  intro g m
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective L m
  rw [quotient_dual_apply L g c, map_mul]
  have hmem : unop (g (Submodule.Quotient.mk 1)) ∈ Ring.jacobson R := hann _ fun s hs => by
    have := quotient_dual_one_ann L g (l := op s) ((hL _).mpr hs)
    simpa using congrArg unop this
  have : RingHom.op (Ideal.Quotient.mk (Ring.jacobson R)) (g (Submodule.Quotient.mk 1)) = 0 := by
    change op (Ideal.Quotient.mk (Ring.jacobson R) (unop (g (Submodule.Quotient.mk 1)))) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem, op_zero]
  rw [this, mul_zero]

/-! ### Step 5: the left annihilator of such an `x` is not finitely generated -/

/-- **The obstruction.** If `S` is `Good`, `x ≠ 0` and `R x ⊆ S`, then the left annihilator
`l(x)` is not finitely generated (for `R ⧸ J(R)` simple and regular). -/
theorem false_of_fg (hreg : IsVonNeumannRegular (R ⧸ Ring.jacobson R))
    [IsSimpleRing (R ⧸ Ring.jacobson R)] {S : Set R} (hS : Good S) {x : R} (hx0 : x ≠ 0)
    (hxS : ∀ r : R, r * x ∈ S) (hfg : (LinearMap.ker (LinearMap.mulRight R x)).FG) : False := by
  set π := Ideal.Quotient.mk (Ring.jacobson R)
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  set K : Ideal R := LinearMap.ker (LinearMap.mulRight R x)
  have hmemK : ∀ a : R, a ∈ K ↔ a * x = 0 := fun a => by simp [K]
  have hfg' : (K.map π).FG := Ideal.FG.map hfg π
  obtain ⟨e, he, hKe⟩ := exists_isIdempotentElem_span_eq_of_fg hreg _ hfg'
  have heK : e ∈ K.map π := hKe ▸ Ideal.mem_span_singleton_self e
  obtain ⟨a₀, ha₀K, ha₀⟩ := (Ideal.mem_map_iff_of_surjective π hπ).mp heK
  have hK1 : ∀ a ∈ K, π a * (1 - e) = 0 := fun a ha => by
    have : π a ∈ (Ideal.span {e} : Ideal _) := hKe ▸ Ideal.mem_map_of_mem π ha
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp this
    rw [← hc, mul_assoc, mul_sub, mul_one, he.eq, sub_self, mul_zero]
  by_cases he1 : e = 1
  · have hJ : 1 - a₀ ∈ Ring.jacobson R := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      change π (1 - a₀) = 0
      rw [map_sub, map_one, ha₀, he1, sub_self]
    obtain ⟨u, hu⟩ := isUnit_one_sub_of_mem_jacobson hJ
    rw [sub_sub_cancel] at hu
    have h0 := (hmemK a₀).mp ha₀K
    rw [← hu] at h0
    exact hx0 ((Units.mul_right_eq_zero u).mp h0)
  · have hv0 : (1 : R ⧸ Ring.jacobson R) - e ≠ 0 := fun h => he1 (sub_eq_zero.mp h).symm
    have hvv : (1 - e) * (1 - e) = 1 - e := he.one_sub.eq
    have hb : ∃ b : R ⧸ Ring.jacobson R, ∀ s ∈ S, b * (1 - e) ≠ π s := by
      by_contra hcon
      push Not at hcon
      let T : TwoSidedIdeal (R ⧸ Ring.jacobson R) :=
        TwoSidedIdeal.mk' {z | ∀ b, ∃ s ∈ S, b * z = π s}
          (fun b => ⟨0, hS.zero_mem, by simp⟩)
          (fun {z z'} hz hz' b => by
            obtain ⟨s, hs, e1⟩ := hz b
            obtain ⟨s', hs', e2⟩ := hz' b
            exact ⟨s + s', hS.add_mem s hs s' hs', by rw [mul_add, e1, e2, map_add]⟩)
          (fun {z} hz b => by
            obtain ⟨s, hs, e1⟩ := hz b
            exact ⟨s * (-1), hS.mul_mem s hs _, by
              rw [mul_neg, e1, map_mul, map_neg, map_one, mul_neg_one]⟩)
          (fun {z z'} hz' b => by
            obtain ⟨s, hs, e1⟩ := hz' (b * z)
            exact ⟨s, hs, by rw [← mul_assoc, e1]⟩)
          (fun {z z'} hz b => by
            obtain ⟨s, hs, e1⟩ := hz b
            obtain ⟨t, rfl⟩ := hπ z'
            exact ⟨s * t, hS.mul_mem s hs t, by rw [← mul_assoc, e1, map_mul]⟩)
      have hvT : 1 - e ∈ T := by
        rw [TwoSidedIdeal.mem_mk']
        exact hcon
      have h1T := IsSimpleRing.one_mem_of_ne_zero_mem T hv0 hvT
      rw [TwoSidedIdeal.mem_mk'] at h1T
      obtain ⟨s, hs, e1⟩ := h1T 1
      apply hS.proper s hs
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      change π (1 - s) = 0
      rw [map_sub, map_one, ← e1, one_mul, sub_self]
    obtain ⟨b, hbS⟩ := hb
    obtain ⟨b', rfl⟩ := hπ b
    have hπa : π (b' * (1 - a₀)) = π b' * (1 - e) := by rw [map_mul, map_sub, map_one, ha₀]
    obtain ⟨F, hFS, -, hFy⟩ := hS.fixer _ (hxS (b' * (1 - a₀)))
    have hc : (1 - F) * (b' * (1 - a₀)) ∈ K := by
      rw [hmemK, mul_assoc, sub_mul, one_mul, hFy, sub_self]
    have h1 := hK1 _ hc
    rw [map_mul, hπa, mul_assoc, mul_assoc, hvv, map_sub, map_one, sub_mul, one_mul,
      sub_eq_zero] at h1
    apply hbS _ (hS.mul_mem F hFS (b' * (1 - a₀)))
    rw [map_mul, hπa]
    exact h1

/-- **Main theorem.** A semiregular right FPF ring `R` with simple top in which every element has
a finitely generated left annihilator has simple Artinian top. -/
theorem isArtinianRing_of_fg_ker_mulRight (h50 : P_50 R) (h79 : P_79.right R) (h29 : P_29 R)
    (hfg : ∀ x : R, (LinearMap.ker (LinearMap.mulRight R x)).FG) :
    IsArtinianRing (R ⧸ Ring.jacobson R) := by
  have : IsSimpleRing (R ⧸ Ring.jacobson R) := h29
  obtain ⟨hlift, hreg⟩ := h50
  have hreg : IsVonNeumannRegular (R ⧸ Ring.jacobson R) := hreg
  by_contra hna
  have h1 : (1 : R) ∉ Ring.jacobson R := fun h => one_ne_zero
    ((Ideal.Quotient.eq_zero_iff_mem.mpr h).symm ▸ (map_one (Ideal.Quotient.mk _)).symm :
      (1 : R ⧸ Ring.jacobson R) = 0)
  obtain ⟨S, hS⟩ := exists_maximal h1
  obtain ⟨x, hx0, hxS⟩ :=
    exists_ne_zero_of_fpf h79 hS.prop fun a ha => mem_jacobson_of_maximal hlift hreg hna hS ha
  exact false_of_fg hreg hS.prop hx0 hxS (hfg x)

/-- Over a left coherent ring every left annihilator `l(x)` is finitely generated: it is the
kernel of `R → R x`, and `R x` is finitely presented. -/
theorem fg_ker_mulRight_of_P_87 (h87 : P_87.left R) (x : R) :
    (LinearMap.ker (LinearMap.mulRight R x)).FG := by
  have : Module.FinitePresentation R (Ideal.span {x} : Ideal R) :=
    h87 _ (Submodule.fg_span_singleton x)
  let l : R →ₗ[R] (Ideal.span {x} : Ideal R) := LinearMap.codRestrict _ (LinearMap.mulRight R x)
    fun r => Ideal.mul_mem_left _ r (Ideal.mem_span_singleton_self x)
  have hl : Function.Surjective l := by
    rintro ⟨z, hz⟩
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hz
    exact ⟨a, rfl⟩
  have := Module.FinitePresentation.fg_ker l hl
  have hk : LinearMap.ker l = LinearMap.ker (LinearMap.mulRight R x) := by
    ext a
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  rwa [hk] at this

end Main

end FPFSimpleTop

end DartLean
