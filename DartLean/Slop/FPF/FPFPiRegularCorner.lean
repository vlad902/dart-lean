module

public import DartLean.Slop.FPF.FPFStronglyRegularTop
public import DartLean.Slop.FPF.FPFQuasiContinuous
public import DartLean.Slop.ChainConditions.Semiperfect
public import DartLean.Slop.FPF.FPFPiRegularPatch
public import DartLean.Slop.RingProperties.P_46.Meta
public import DartLean.Slop.RingProperties.P_79.Meta
public import DartLean.Slop.RingProperties.P_80.Meta
public import DartLean.Slop.Matrix.CornerMorita
public import DartLean.Slop.Radicals.JacobsonIdempotent

@[expose] public section

universe u

namespace DartLean

/-! # Left FPF rings with nil radical and strongly regular top are self-injective

Left-handed throughout: "FPF" is `P_79.left`, `J = Ring.jacobson R`, `Z` is the left singular
ideal (`l(w)` essential).

* `FPFPiRegSing.isEssential_of_sq` — in a ring where right annihilators of disjoint left ideals
  split (`IsAnnSplitRing`), `b ∈ J` with `b² ∈ Z` lies in `Z`.  Elementary replacement for the
  injective-hull argument (Lam 13.1) of the source: if `K ∩ l(b) = 0` with `K ≠ 0`, then
  `K ∩ K b = 0`, the graph `K (1 + b)` is disjoint from `K`, and the split `1 = u + v` gives
  `x (1 + b u) = 0` for `x ∈ K`.
* `FPFPiRegSing.isEssential_of_isNilpotent` — hence `J ⊆ Z` for nil elements of `J`.
* `FPFPiRegSing.mem_jacobson_of_isEssential` — `Z ⊆ J` when `R ⧸ J` is regular and idempotents
  lift modulo `J` (corner-unit argument).
* `FPFPiRegSing.P_96_right_of_regular_reduced` — a strongly regular top makes `R` right quasi-duo.
* `FPFPiRegSing.injective_of_fpf_of_quasiDuo` — left FPF + right quasi-duo + `J` nil + `R ⧸ J`
  regular ⟹ left self-injective.
* `FPFPiRegSing.injective_of_fpf_of_nil` — left FPF + `J` nil + `R ⧸ J` strongly regular ⟹ left
  self-injective.

Source: the "Removing the central-lift assumption" argument for right FPF rings with nil `J`
(π-injectivity from FPF, then `J ⊆ Z`, `Z ⊆ J`), with the hull step replaced as above.
-/

namespace FPFPiRegSing

open MulOpposite

variable {R : Type u} [Ring R]

/-- An idempotent with essential left annihilator vanishes. -/
theorem eq_zero_of_isIdempotentElem {e : R} (he : IsIdempotentElem e)
    (hZ : IsEssential (leftAnnihilator {e})) : e = 0 := by
  by_contra he0
  have hK : (Ideal.span {e} : Ideal R) ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact he0
  obtain ⟨z, ⟨hz1, hz2⟩, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hZ _ hK)
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hz2
  have : a * e * e = 0 := mem_leftAnnihilator_singleton.mp hz1
  rw [mul_assoc, he.eq] at this
  exact hz0 this

/-- **`b ∈ J`, `b² ∈ Z` ⟹ `b ∈ Z`** in a ring whose right annihilators of disjoint left ideals
split (e.g. a left FPF right quasi-duo ring). -/
theorem isEssential_of_sq (h : IsAnnSplitRing R) {b : R} (hb : b ∈ Ring.jacobson R)
    (hb2 : IsEssential (leftAnnihilator {b * b})) : IsEssential (leftAnnihilator {b}) := by
  intro K hK0 hdisj
  -- right multiplication by `b` is injective on `K`
  have hinj : ∀ x ∈ K, x * b = 0 → x = 0 := fun x hx hxb => by
    have : x ∈ leftAnnihilator {b} ⊓ K := ⟨mem_leftAnnihilator_singleton.mpr hxb, hx⟩
    rwa [hdisj, Submodule.mem_bot] at this
  -- `x ∈ K`, `x b ∈ K` ⟹ `x = 0`
  have hKb : ∀ x ∈ K, x * b ∈ K → x = 0 := by
    intro x hx hxb
    by_contra hx0
    have hRx : (Ideal.span {x} : Ideal R) ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]; exact hx0
    obtain ⟨z, ⟨hz1, hz2⟩, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hb2 _ hRx)
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp hz2
    have htx : t * x ∈ K := K.smul_mem t hx
    have h1 : t * x * b ≠ 0 := fun h0 => hz0 (hinj _ htx h0)
    have h2 : t * x * b ∈ K := by rw [mul_assoc]; exact K.smul_mem t hxb
    have h3 : t * x * b * b = 0 := by
      rw [mul_assoc]; exact mem_leftAnnihilator_singleton.mp hz1
    exact hz0 (hinj _ htx (hinj _ h2 h3))
  -- the graph `K (1 + b)` is disjoint from `K`
  set G : Ideal R := K.map (LinearMap.mulRight R (1 + b)) with hG
  have hGK : Disjoint G K := by
    rw [Submodule.disjoint_def]
    rintro z ⟨x, hx, rfl⟩ hzK
    simp only [LinearMap.mulRight_apply] at hzK ⊢
    have hxb : x * b ∈ K := by
      have : x * b = x * (1 + b) - x := by noncomm_ring
      rw [this]; exact K.sub_mem hzK hx
    rw [hKb x hx hxb, zero_mul]
  obtain ⟨u, v, hu, hv, h1⟩ := h G K hGK
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK0
  have hxu : x * u = x := by
    have := congrArg (x * ·) h1
    simp only [mul_one, mul_add, hv x hx, add_zero] at this
    exact this.symm
  have hgu : x * (1 + b) * u = 0 := hu _ ⟨x, hx, rfl⟩
  have hzero : x * (1 - -(b * u)) = 0 := by
    have : x * (1 - -(b * u)) = x * (1 + b) * u + (x - x * u) := by noncomm_ring
    rw [this, hgu, hxu, sub_self, add_zero]
  obtain ⟨w, hw⟩ := (isUnit_one_sub_of_mem_jacobson
    ((Ring.jacobson R).neg_mem (Ideal.mul_mem_right _ _ hb))).exists_right_inv
  exact hx0 (by rw [← mul_one x, ← hw, ← mul_assoc, hzero, zero_mul])

/-- **Nil elements of `J` are left singular** in an `IsAnnSplitRing`. -/
theorem isEssential_of_isNilpotent (h : IsAnnSplitRing R) {c : R} (hc : c ∈ Ring.jacobson R)
    (hnil : IsNilpotent c) : IsEssential (leftAnnihilator {c}) := by
  obtain ⟨n, hn⟩ := hnil
  have key : ∀ k m : ℕ, 1 ≤ m → n ≤ m + k → c ^ m ∈ singularIdeal R := by
    intro k
    induction k with
    | zero =>
      intro m _ hm
      rw [show m = n + (m - n) by omega, pow_add, hn, zero_mul]
      exact (singularIdeal R).zero_mem
    | succ k ih =>
      intro m hm1 hm
      have hsucc := ih (m + 1) (by omega) (by omega)
      rw [mem_singularIdeal] at hsucc ⊢
      refine isEssential_of_sq h (Ideal.pow_mem_of_mem _ hc _ (by omega)) ?_
      have : c ^ m * c ^ m = c ^ (m + 1) * c ^ (m - 1) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      rw [this]
      exact isEssential_leftAnnihilator_mul_right hsucc _
  simpa using mem_singularIdeal.mp (key n 1 le_rfl (by omega))

/-- **`Z ⊆ J`** when `R ⧸ J` is regular and idempotents lift modulo `J`. -/
theorem mem_jacobson_of_isEssential (hlift : IdempotentsLiftModJacobson R)
    (hreg : ∀ a : R, ∃ b, a - a * b * a ∈ Ring.jacobson R) {w : R}
    (hw : IsEssential (leftAnnihilator {w})) : w ∈ Ring.jacobson R := by
  obtain ⟨b, hb⟩ := hreg w
  have hf : w * b * (w * b) - w * b ∈ Ring.jacobson R := by
    have : w * b * (w * b) - w * b = -((w - w * b * w) * b) := by noncomm_ring
    rw [this]; exact (Ring.jacobson R).neg_mem (Ideal.mul_mem_right _ _ hb)
  obtain ⟨e, he, hex⟩ := hlift _ hf
  set x := e - w * b with hx
  have hexe : e * x * e ∈ Ring.jacobson R :=
    Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hex)
  obtain ⟨u, hu⟩ := (isUnit_one_sub_of_mem_jacobson hexe).exists_left_inv
  have heq : u * (e * (w * b) * e) = e := by
    have : e * (w * b) * e = (1 - e * x * e) * e := by
      have h3 : e * (w * b) * e = e * e * e - e * x * e := by rw [hx]; noncomm_ring
      rw [h3, he.eq, he.eq, sub_mul, one_mul, mul_assoc (e * x), he.eq]
    rw [this, ← mul_assoc, hu, one_mul]
  have hZe : IsEssential (leftAnnihilator {e}) := by
    rw [← heq]
    refine isEssential_leftAnnihilator_mul ?_ _
    rw [show e * (w * b) * e = e * w * (b * e) by noncomm_ring]
    exact isEssential_leftAnnihilator_mul_right (isEssential_leftAnnihilator_mul hw _) _
  have he0 := eq_zero_of_isIdempotentElem he hZe
  have hwb : w * b ∈ Ring.jacobson R := by
    have := (Ring.jacobson R).neg_mem hex
    rwa [hx, he0, zero_sub, neg_neg] at this
  have : w = (w - w * b * w) + w * b * w := by abel
  rw [this]
  exact Ideal.add_mem _ hb (Ideal.mul_mem_right _ _ hwb)

/-- **A strongly regular top makes `R` right quasi-duo**: modulo `J`, `a b` is a central
idempotent, so `s a ≡ a b s a`. -/
theorem P_96_right_of_regular_reduced (hreg : ∀ a : R, ∃ b, a - a * b * a ∈ Ring.jacobson R)
    (hred : ∀ a : R, a * a ∈ Ring.jacobson R → a ∈ Ring.jacobson R) : P_96.right R := by
  intro I hI x hx r
  have hJ : Ring.jacobson Rᵐᵒᵖ ≤ I := Ring.jacobson_le_of_isMaximal I
  obtain ⟨a, rfl⟩ := op_surjective x
  obtain ⟨s, rfl⟩ := op_surjective r
  obtain ⟨b, hb⟩ := hreg a
  set e := a * b with he
  have hee : e - e * e ∈ Ring.jacobson R := by
    have : e - e * e = (a - a * b * a) * b := by rw [he]; noncomm_ring
    rw [this]; exact Ideal.mul_mem_right _ _ hb
  have hp : e * s * (1 - e) ∈ Ring.jacobson R := hred _ (by
    have : e * s * (1 - e) * (e * s * (1 - e)) = e * s * (e - e * e) * (s * (1 - e)) := by
      noncomm_ring
    rw [this]
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hee))
  have hq : (1 - e) * s * e ∈ Ring.jacobson R := hred _ (by
    have : (1 - e) * s * e * ((1 - e) * s * e) = (1 - e) * s * (e - e * e) * (s * e) := by
      noncomm_ring
    rw [this]
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hee))
  have hJ' : s * a - a * (b * s * a) ∈ Ring.jacobson R := by
    have : s * a - a * (b * s * a) = s * (a - a * b * a) + ((1 - e) * s * e - e * s * (1 - e)) * a := by
      rw [he]; noncomm_ring
    rw [this]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hb)
      (Ideal.mul_mem_right _ _ (Ideal.sub_mem _ hq hp))
  have h1 : op (s * a - a * (b * s * a)) ∈ I :=
    hJ (TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr hJ')
  have h2 : op (a * (b * s * a)) ∈ I := by
    rw [op_mul]; exact I.mul_mem_left _ hx
  have := I.add_mem h1 h2
  rwa [← op_add, sub_add_cancel, op_mul] at this

/-- **Left FPF + right quasi-duo + nil `J` + regular `R ⧸ J` ⟹ left self-injective.** -/
theorem injective_of_fpf_of_quasiDuo (hfpf : P_79.left R) (hqd : P_96.right R)
    (hnil : ∀ x ∈ Ring.jacobson R, IsNilpotent x)
    (hreg : ∀ a : R, ∃ b, a - a * b * a ∈ Ring.jacobson R) :
    Module.Injective R R := by
  have hsplit := FPFQuasiContinuous.annSplit_of_right_quasiDuo hfpf hqd
  exact FPFTopSR.injective_of_fpf hfpf
    (fun w hw => mem_jacobson_of_isEssential (idempotentsLiftModJacobson_of_nil hnil) hreg hw)
    (fun c hc => isEssential_of_isNilpotent hsplit hc (hnil c hc)) hreg
    (fun a ha => FPFTopSR.mem_jacobson_of_mul_self (Or.inr hqd) ha)

/-- A left FPF ring with nil Jacobson radical and strongly
regular `R ⧸ J` (regular: `a - a b a ∈ J`; reduced: `a a ∈ J ⟹ a ∈ J`) is left self-injective. -/
theorem injective_of_fpf_of_nil (hfpf : P_79.left R)
    (hnil : ∀ x ∈ Ring.jacobson R, IsNilpotent x)
    (hreg : ∀ a : R, ∃ b, a - a * b * a ∈ Ring.jacobson R)
    (hred : ∀ a : R, a * a ∈ Ring.jacobson R → a ∈ Ring.jacobson R) :
    Module.Injective R R :=
  injective_of_fpf_of_quasiDuo hfpf (P_96_right_of_regular_reduced hreg hred) hnil hreg

end FPFPiRegSing

end DartLean

/-! ## A full idempotent with strongly regular corner, and self-injectivity

* `FPFPiRegularCorner.exists_full_corner` (in `S`): if an orthogonal family of central
  matrix summands `fᵢ` of `S` is dense and maps `S` onto `∏ fᵢ S`, then `S` has an idempotent `e`
  with `Σ_{a<n} sₐ e tₐ = 1` whose corner `eSe` is reduced and regular.  The element `e` has
  `fᵢ e = E⁰⁰ᵢ`; `sₐ`, `tₐ` have components `E^{a0}ᵢ`, `E^{0a}ᵢ`; all identities are checked
  componentwise by density.
* `FPFPiRegularCorner.injective_of_fpf_of_bdd` (steps F + G + H): a π-regular left FPF ring whose
  Jacobson quotient has bounded index is left self-injective; `injective_of_fpf` specializes it to
  PI rings (bounded index by `FPFPiRegularNil.exists_pow_eq_zero_quotient`).  Lift `e` modulo the nil radical; the lift is full, its corner `C` is left FPF
  (`MP_8_P_79`), π-regular (`MP_7_P_46`, so `J(C)` is nil) and `C ⧸ J(C) ≅ ē S ē` is strongly
  regular, so `C` is left self-injective (`FPFPiRegSing.injective_of_fpf_of_nil`), and so is `R`
  (Morita invariance, `MP_1_P_80`).
-/



namespace DartLean

namespace FPFPiRegularCorner

open Finset FPFPiRegular FPFPiRegularPatch

section Quotient

variable {S : Type*} [Ring S] {L : Type*} {f : L → S} {n : ℕ}

/-- A dense orthogonal family of central matrix summands onto `∏ fᵢ S` gives an
idempotent `e` with `Σ_{a<n} sₐ e tₐ = 1` and reduced regular corner `eSe`. -/
theorem exists_full_corner (hf : ∀ i, IsMatrixCornerSummand (f i) n)
    (hdense : ∀ s, (∀ i, f i * s = 0) → s = 0)
    (hsurj : ∀ x : L → S, ∃ s, ∀ i, f i * s = f i * x i) :
    ∃ (e : S) (s t : ℕ → S), IsIdempotentElem e ∧ ∑ a ∈ range n, s a * e * t a = 1 ∧
      (∀ x, (e * x * e) * (e * x * e) = 0 → e * x * e = 0) ∧
      ∀ x, ∃ y, e * x * e = (e * x * e) * (e * y * e) * (e * x * e) := by
  choose ε m v w hU using fun i => exists_unitData (hf i)
  have heq : ∀ x y : S, (∀ i, f i * x = f i * y) → x = y := fun x y h =>
    sub_eq_zero.mp (hdense _ fun i => by rw [mul_sub, h i, sub_self])
  have hfm : ∀ i (x y : S), f i * (x * y) = (f i * x) * (f i * y) := fun i x y => by
    rw [show f i * x * (f i * y) = f i * (x * f i) * y by simp only [mul_assoc], (hU i).f_comm x,
      ← mul_assoc (f i) (f i), (hU i).f_idem.eq, mul_assoc]
  have hfε : ∀ i, f i * ε i = ε i := fun i => by rw [← (hU i).v0, (hU i).f_v]
  have hεf : ∀ i, ε i * f i = ε i := fun i => by rw [(hU i).f_comm, hfε]
  obtain ⟨e, he⟩ := hsurj ε
  simp_rw [hfε] at he
  choose s hs using fun a => hsurj fun i => v i a
  choose t ht using fun a => hsurj fun i => w i a
  have hs' : ∀ a i, f i * s a = v i a := fun a i => by rw [hs, (hU i).f_v]
  have ht' : ∀ a i, f i * t a = w i a := fun a i => by rw [ht, ← (hU i).f_comm, (hU i).w_f]
  -- the corner of `e` read componentwise
  have hcor : ∀ i x, f i * (e * x * e) = ε i * (f i * x) * ε i := fun i x => by
    rw [hfm, hfm, he]
  refine ⟨e, s, t, ?_, ?_, ?_, ?_⟩
  · refine heq _ _ fun i => ?_
    rw [hfm, he, (hU i).ε_idem.eq]
  · refine heq _ _ fun i => ?_
    rw [mul_sum, mul_one]
    conv_rhs => rw [← (hU i).sum]
    refine sum_congr rfl fun a _ => ?_
    rw [hfm, hfm, hs', ht', he, (hU i).v_ε]
  · intro x hx
    refine heq _ _ fun i => ?_
    rw [mul_zero, hcor]
    have hsq : (ε i * (f i * x) * ε i) * (ε i * (f i * x) * ε i) = 0 := by
      rw [← hcor, ← hfm, hx, mul_zero]
    exact (hU i).red _ ⟨2, by rw [pow_two, hsq]⟩
  · intro x
    choose y hy using fun i => (hU i).reg (f i * x)
    obtain ⟨z, hz⟩ := hsurj y
    refine ⟨z, heq _ _ fun i => ?_⟩
    have hεz : ε i * (f i * z) * ε i = ε i * y i * ε i := by
      rw [hz, ← mul_assoc, hεf]
    rw [hcor, hfm, hfm, hcor, hcor, hεz]
    exact hy i

end Quotient

section Lift

variable {R : Type u} [Ring R]

/-- **A π-regular left FPF ring whose Jacobson quotient has bounded index is left
self-injective** (used in `T_101334`). -/
theorem injective_of_fpf_of_bdd (h79 : P_79.{u}.left R) (h46 : P_46 R) {n : ℕ}
    (hn : ∀ x : R ⧸ Ring.jacobson R, IsNilpotent x → x ^ n = 0) : Module.Injective R R := by
  obtain ⟨L, f, hf, -, hdense, hsurj⟩ := exists_family_surjective_of_bdd h79 h46 hn
  obtain ⟨ē, s, t, hē, hsum, hred, hreg⟩ := exists_full_corner hf hdense hsurj
  set π := Ideal.Quotient.mk (Ring.jacobson R) with hπ
  have hker : ∀ {r : R}, π r = 0 ↔ r ∈ Ring.jacobson R := Ideal.Quotient.eq_zero_iff_mem
  -- lift `ē` to an idempotent `e`
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective ē
  obtain ⟨e, he, hex⟩ := FPFPiRegularNil.idempotentsLiftModJacobson h46 x (hker.mp (by
    rw [map_sub, map_mul, hx, hē.eq, sub_self]))
  have hπe : π e = ē := by
    rw [← hx, ← sub_eq_zero, ← map_sub]; exact hker.mpr hex
  -- `e` is full
  have hfull : TwoSidedIdeal.span {e} = ⊤ := by
    choose s' hs' using fun a => Ideal.Quotient.mk_surjective (s a)
    choose t' ht' using fun a => Ideal.Quotient.mk_surjective (t a)
    set σ := ∑ a ∈ range n, s' a * e * t' a with hσ
    have hσJ : σ - 1 ∈ Ring.jacobson R := hker.mp (by
      rw [map_sub, map_one, hσ, map_sum, sub_eq_zero, ← hsum]
      refine sum_congr rfl fun a _ => ?_
      rw [map_mul, map_mul, hs', ht', hπe])
    obtain ⟨u, hu⟩ := (mem_jacobson_iff_isUnit.mp hσJ) 1 1
    have hσu : (u : R) = σ := by rw [hu]; noncomm_ring
    rw [eq_top_iff]
    intro r _
    have hmem : σ ∈ TwoSidedIdeal.span {e} :=
      sum_mem fun a _ => TwoSidedIdeal.mul_mem_right _ _ _
        (TwoSidedIdeal.mul_mem_left _ _ _ (TwoSidedIdeal.subset_span rfl))
    have : r = (r * ↑u⁻¹) * σ := by rw [← hσu, mul_assoc, Units.inv_mul, mul_one]
    rw [this]
    exact TwoSidedIdeal.mul_mem_left _ _ _ hmem
  -- the corner `C = eRe`
  have h79C : P_79.{u}.left he.Corner := MP_8_P_79 he hfull h79
  have h46C : P_46 he.Corner := MP_7_P_46 he h46
  have hcorJ : ∀ q : he.Corner, q ∈ Ring.jacobson he.Corner ↔ π q.val = 0 := fun q =>
    (mem_corner_jacobson_iff he).trans hker.symm
  have hπq : ∀ q : he.Corner, ē * π q.val * ē = π q.val := fun q => by
    rw [← hπe, ← map_mul, ← map_mul, Corner.mul_val, Corner.val_mul]
  have hregC : ∀ a : he.Corner, ∃ b, a - a * b * a ∈ Ring.jacobson he.Corner := by
    intro a
    obtain ⟨y, hy⟩ := hreg (π a.val)
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨Corner.proj he r, (hcorJ _).mpr ?_⟩
    change π (a.val - a.val * (e * r * e) * a.val) = 0
    rw [map_sub, map_mul, map_mul, map_mul, map_mul, hr, hπe, sub_eq_zero]
    rw [hπq] at hy
    exact hy
  have hredC : ∀ a : he.Corner, a * a ∈ Ring.jacobson he.Corner → a ∈ Ring.jacobson he.Corner := by
    intro a ha
    rw [hcorJ] at ha ⊢
    change π (a.val * a.val) = 0 at ha
    rw [← hπq a]
    refine hred _ ?_
    rw [hπq, ← map_mul, ha]
  have hinjC : Module.Injective he.Corner he.Corner :=
    FPFPiRegSing.injective_of_fpf_of_nil h79C
      (fun _ hq => FPFPiRegularNil.isNilpotent_of_mem_jacobson h46C hq) hregC hredC
  exact MP_1_P_80 (IsMoritaEquivalent.symm ℤ (Corner.corner_isMoritaEquivalent he hfull)) hinjC

/-- **A π-regular PI left FPF ring is left self-injective** (`T_101334`). -/
theorem injective_of_fpf (h79 : P_79.{u}.left R) (h46 : P_46 R) (h51 : P_51 R) :
    Module.Injective R R :=
  injective_of_fpf_of_bdd h79 h46 (FPFPiRegularNil.exists_pow_eq_zero_quotient h46 h51).choose_spec

end Lift

end FPFPiRegularCorner

end DartLean
