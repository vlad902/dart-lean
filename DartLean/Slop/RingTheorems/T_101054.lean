module

public import DartLean.RingProperties.P_35.Def
public import DartLean.Slop.RingProperties.P_91.Def
public import DartLean.Slop.RingProperties.P_25.Def
public import DartLean.Slop.RingTheorems.T_278
public import DartLean.Slop.RingTheorems.T_212
public import DartLean.Slop.ChainConditions.CampsDicks


@[expose] public section

universe u

namespace DartLean

/-! # `T_101054` — reversible ∧ dual (L) ⟹ semiperfect ∧ finite uniform dimension (L) ∧
finitely cogenerated (L) ∧ essential socle (L)

**Proof.**  The argument is Hajarnavis–Norton's proof that two-sided dual rings are semiperfect
(C. R. Hajarnavis, N. C. Norton, *On dual rings and their modules*, J. Algebra 93 (1985)
253–266, Lemma 3.2, Lemma 3.3, Thm 3.4, Thm 3.8), with two-sided duality replaced by
reversibility.  Reversible (`ab = 0 ⟹ ba = 0`) makes the left and right annihilators of any set
coincide; call the common value `ann`.  Left dual (`P_91.left`) says `ann (ann L) = L` for every
left ideal `L`.

1. Every left ideal is an annihilator, hence two-sided, and `ann` is an order-reversing
   involution of the lattice of left ideals, i.e. an order isomorphism onto the dual lattice
   (`annIso`).  So `ann (⨅ Lᵢ) = ⨆ ann Lᵢ` and `ann (A ⊓ B) = ann A ⊔ ann B`.
2. *Finitely cogenerated (L).*  If `⨅ Nᵢ = 0` then `⨆ ann Nᵢ = ann 0 = R ∋ 1`, so `1` lies in a
   finite subsum and the corresponding finite intersection has annihilator `R`, hence is `0`.
   Finite uniform dimension (L) and essential socle (L) follow (`T_278`, `T_212`).
3. *Semilocal.*  A left-regular `r` has `ann (R r) = 0`, so `R r = R`; `b r = 1` gives
   `r b = 1` by reversibility.  Camps–Dicks (finite left uniform dimension + left-regular
   elements are units ⟹ `R ⧸ J` semisimple) applies.
4. *`X = ann J` is essential* (HN 3.2): `Y ⊓ X = 0` gives `ann Y + J = R`, so `ann Y` contains a
   unit `1 - j` and `Y = 0`.
5. *Idempotents lift* (HN 3.8, run on left ideals).  Let `a² - a ∈ J`.  Take (Zorn) a left
   ideal `I` maximal with `I ⊓ X ⊆ l(a)`.  Then `a ∈ ann (I ⊓ X) = ann I + J`, so `a = b + j`
   with `b I = 0`; `I ⊆ l(b) ⊆ l(b²)` and `l(b²) ⊓ X ⊆ l(a)`, so maximality gives
   `l(b) = l(b²)`, whence `R b ⊓ l(b) = 0`, and every `y ∈ R b ⊓ X` satisfies `y = y b = y a`.
   Doing the same for `1 - a` gives `c` with `y = y (1 - a)` on `R c ⊓ X`.  So
   `R b ⊓ R c ⊓ X = 0`, hence `R b ⊓ R c = 0` by 4; and `b + c ∈ 1 + J` is a unit, so
   `R b ⊕ R c = R`.  Writing `1 = e + f` along this decomposition, `e` is idempotent and
   `e ≡ a (mod J)`.

Every step
is on left ideals; the mirror `T_101054_right` follows by applying the theorem to `Rᵐᵒᵖ`.
Weaker forms do not follow from this argument: semicommutativity instead of reversibility does
not give `l(X) = r(X)`.
-/

namespace ReversibleDual

variable {R : Type u} [Ring R]

/-- The left annihilator `{x | ∀ b ∈ I, x * b = 0}` of a left ideal, as a left ideal. -/
def ann (I : Ideal R) : Ideal R where
  carrier := {x | ∀ b ∈ I, x * b = 0}
  add_mem' {x y} hx hy b hb := by simp [add_mul, hx b hb, hy b hb]
  zero_mem' b _ := zero_mul b
  smul_mem' r x hx b hb := by simp [smul_eq_mul, mul_assoc, hx b hb]

theorem mem_ann {I : Ideal R} {x : R} : x ∈ ann I ↔ ∀ b ∈ I, x * b = 0 := Iff.rfl

theorem ann_antitone {I K : Ideal R} (h : I ≤ K) : ann K ≤ ann I :=
  fun _ hx b hb => hx b (h hb)

theorem ann_top : ann (⊤ : Ideal R) = ⊥ := by
  ext x
  simp only [Submodule.mem_bot]
  exact ⟨fun hx => by simpa using hx 1 trivial, fun hx b _ => by simp [hx]⟩

theorem ann_bot : ann (⊥ : Ideal R) = ⊤ := by
  ext x
  simp only [Submodule.mem_top, iff_true]
  intro b hb
  rw [Submodule.mem_bot] at hb
  simp [hb]

theorem isUnit_one_add {j : R} (hj : j ∈ Ring.jacobson R) : IsUnit (1 + j) := by
  simpa using TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hj 1

section Hyp

variable (hrev : ∀ a b : R, a * b = 0 → b * a = 0)
include hrev

theorem mem_ann' {I : Ideal R} {x : R} : x ∈ ann I ↔ ∀ b ∈ I, b * x = 0 :=
  ⟨fun h b hb => hrev _ _ (h b hb), fun h b hb => hrev _ _ (h b hb)⟩

theorem mem_ann_span {c x : R} : x ∈ ann (Ideal.span {c}) ↔ x * c = 0 := by
  refine ⟨fun h => h c (Ideal.mem_span_singleton_self c), fun h => ?_⟩
  rw [mem_ann' hrev]
  intro d hd
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp hd
  rw [mul_assoc, hrev _ _ h, mul_zero]

/-- Under reversibility, `P_91.left` says exactly that `ann` is an involution. -/
theorem ann_ann_of_P_91 (hdual : P_91.left R) (B : Ideal R) : ann (ann B) = B := by
  have h := hdual B
  ext x
  change x ∈ (ann (ann B) : Set R) ↔ x ∈ (B : Set R)
  rw [← h]
  exact ⟨fun hx y hy => hx y fun b hb => hrev _ _ (hy b hb),
    fun hx y hy => hx y fun b hb => hrev _ _ (hy b hb)⟩

variable (hann : ∀ B : Ideal R, ann (ann B) = B)
include hann

omit hrev in
/-- Every left ideal is two-sided. -/
theorem mul_mem_right {I : Ideal R} {x : R} (hx : x ∈ I) (r : R) : x * r ∈ I := by
  rw [← hann I] at hx ⊢
  intro b hb
  rw [mul_assoc]
  exact hx _ ((ann I).smul_mem r hb)

omit hrev in
/-- `ann` is an order isomorphism from the lattice of left ideals onto its dual. -/
def annIso : Ideal R ≃o (Ideal R)ᵒᵈ where
  toFun I := OrderDual.toDual (ann I)
  invFun I := ann (OrderDual.ofDual I)
  left_inv I := hann I
  right_inv I := hann (OrderDual.ofDual I)
  map_rel_iff' {I K} := by
    change ann K ≤ ann I ↔ I ≤ K
    refine ⟨fun h => ?_, ann_antitone⟩
    have := ann_antitone h
    rwa [hann, hann] at this

omit hrev in
theorem ann_inf (A B : Ideal R) : ann (A ⊓ B) = ann A ⊔ ann B :=
  congrArg OrderDual.ofDual ((annIso hann).map_inf A B)

omit hrev in
theorem ann_iInf {ι : Sort*} (N : ι → Ideal R) : ann (⨅ i, N i) = ⨆ i, ann (N i) :=
  congrArg OrderDual.ofDual ((annIso hann).map_iInf N)

omit hrev in
/-- **Finitely cogenerated (L).** -/
theorem P_103_left : P_103.{u}.left R := by
  intro ι N hN
  have h1 : (1 : R) ∈ ⨆ i, ann (N i) := by
    rw [← ann_iInf hann, hN, ann_bot]; trivial
  obtain ⟨s, hs⟩ := Submodule.mem_iSup_iff_exists_finset.mp h1
  refine ⟨s, ?_⟩
  have hle : (⨆ i ∈ s, ann (N i)) ≤ ann (⨅ i ∈ s, N i) :=
    iSup₂_le fun i hi => ann_antitone (iInf₂_le i hi)
  have htop : ann (⨅ i ∈ s, N i) = ⊤ := (Ideal.eq_top_iff_one _).mpr (hle hs)
  rw [← hann (⨅ i ∈ s, N i), htop, ann_top]

/-- A left-regular element is a unit. -/
theorem isUnit_of_left_regular {r : R} (hr : ∀ x : R, x * r = 0 → x = 0) : IsUnit r := by
  have h0 : ann (Ideal.span {r}) = ⊥ := by
    ext x
    rw [mem_ann_span hrev, Submodule.mem_bot]
    exact ⟨hr x, fun h => by rw [h, zero_mul]⟩
  have htop : Ideal.span {r} = ⊤ := by rw [← hann (Ideal.span {r}), h0, ann_bot]
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp (htop ▸ Submodule.mem_top : (1 : R) ∈ _)
  have h1 : b * (1 - r * b) = 0 := by
    rw [mul_sub, mul_one, ← mul_assoc, hb, one_mul, sub_self]
  have h2 : (1 - r * b) * b * r = 0 := by rw [hrev _ _ h1, zero_mul]
  have h3 : r * b = 1 := by
    rw [mul_assoc, hb, mul_one, sub_eq_zero] at h2
    exact h2.symm
  exact ⟨⟨r, b, h3, hb⟩, rfl⟩

/-- **Semilocal**, via Camps–Dicks. -/
theorem p24 : P_24 R := by
  have hdim : HasFiniteUniformDimension R R := T_278 (P_103_left hann)
  have : IsSemisimpleRing (R ⧸ Ring.jacobson R) :=
    CampsDicks.isSemisimpleRing_quotient_jacobson_of_udim hdim
      fun r hr => isUnit_of_left_regular hrev hann hr
  exact inferInstanceAs (IsArtinianRing (R ⧸ Ring.jacobson R))

omit hrev in
/-- **HN 3.2**: `ann J` is an essential left ideal. -/
theorem eq_bot_of_inf_ann_jacobson {Y : Ideal R} (hY : Y ⊓ ann (Ring.jacobson R) = ⊥) :
    Y = ⊥ := by
  have h : ann (Y ⊓ ann (Ring.jacobson R)) = ⊤ := by rw [hY, ann_bot]
  rw [ann_inf hann, hann] at h
  obtain ⟨y, hy, j, hj, hyj⟩ := Submodule.mem_sup.mp (h ▸ Submodule.mem_top : (1 : R) ∈ _)
  have hu : IsUnit y := by
    have := isUnit_one_add ((Ring.jacobson R).neg_mem hj)
    rwa [show 1 + -j = y by rw [← hyj]; abel] at this
  rw [← hann Y, Ideal.eq_top_of_isUnit_mem _ hy hu, ann_top]

/-- **HN 3.8, one half**: if `a² - a ∈ J`, there is `b ≡ a (mod J)` with `y = y a` for every
`y ∈ R b ⊓ ann J`. -/
theorem exists_half {a : R} (ha : a * a - a ∈ Ring.jacobson R) :
    ∃ b, b - a ∈ Ring.jacobson R ∧
      ∀ y ∈ Ideal.span {b} ⊓ ann (Ring.jacobson R), y = y * a := by
  set J := Ring.jacobson R
  set X := ann J
  let S : Set (Ideal R) := {I | ∀ x ∈ I, x ∈ X → x * a = 0}
  obtain ⟨I, -, hI⟩ := zorn_le_nonempty₀ S (fun c hcS hc z hz => by
    refine ⟨sSup c, fun x hx hxX => ?_, fun w hw => le_sSup hw⟩
    obtain ⟨w, hw, hxw⟩ := (Submodule.mem_sSup_of_directed ⟨z, hz⟩ hc.directedOn).mp hx
    exact hcS hw x hxw hxX) ⊥ (fun x hx _ => by rw [(Submodule.mem_bot R).mp hx, zero_mul])
  have hIS : I ∈ S := hI.prop
  -- `a ∈ ann (I ⊓ X) = ann I ⊔ J`
  have haI : a ∈ ann I ⊔ J := by
    rw [← hann J, ← ann_inf hann, mem_ann' hrev]
    exact fun x hx => hIS x hx.1 hx.2
  obtain ⟨b, hb, j, hj, hbj⟩ := Submodule.mem_sup.mp haI
  have hba : b - a ∈ J := by
    rw [← hbj, show b - (b + j) = -j by abel]; exact J.neg_mem hj
  have hbb : b * b - b ∈ J := by
    have e : b * b - b = (a * a - a) + (-(a * j) - j * a + j * j + j) := by
      rw [← hbj]; noncomm_ring
    rw [e]
    refine J.add_mem ha (J.add_mem (J.add_mem (J.sub_mem (J.neg_mem (J.smul_mem a hj))
      (mul_mem_right hann hj a)) (J.smul_mem j hj)) hj)
  have hXJ : ∀ y ∈ X, ∀ k ∈ J, y * k = 0 := fun y hy k hk => hy k hk
  -- `ann (b²) ∈ S`, and it contains `I`, so it equals `I`.
  have hK : ann (Ideal.span {b * b}) ∈ S := by
    intro x hx hxX
    rw [mem_ann_span hrev] at hx
    have hab : a - b * b ∈ J := by
      rw [show a - b * b = -(b - a) - (b * b - b) by abel]
      exact J.sub_mem (J.neg_mem hba) hbb
    rw [show a = b * b + (a - b * b) by abel, mul_add, hx, hXJ x hxX _ hab, add_zero]
  have hIK : I ≤ ann (Ideal.span {b * b}) := by
    intro x hx
    rw [mem_ann_span hrev]
    have hbx : b * x = 0 := hb x hx
    exact hrev _ _ (by rw [mul_assoc, hbx, mul_zero])
  have hKI : ann (Ideal.span {b * b}) = I := (hI.eq_of_le hK hIK).symm
  refine ⟨b, hba, fun y hy => ?_⟩
  obtain ⟨hyb, hyX⟩ := hy
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hyb
  -- `s = r - r b` satisfies `s b b = 0`, hence `s b = 0`.
  have hs : (r - r * b) * (b * b) = 0 := by
    have : (r - r * b) * (b * b) = -((r * b) * (b * b - b)) := by noncomm_ring
    rw [this, hXJ _ hyX _ hbb, neg_zero]
  have hsI : r - r * b ∈ I := hKI ▸ (mem_ann_span hrev).mpr hs
  have hsb : (r - r * b) * b = 0 := hrev _ _ (hb _ hsI)
  have hyb' : r * b = r * b * b := by
    rw [sub_mul, sub_eq_zero] at hsb; exact hsb
  calc r * b = r * b * b := hyb'
    _ = r * b * a + r * b * (b - a) := by noncomm_ring
    _ = r * b * a := by rw [hXJ _ hyX _ hba, add_zero]

/-- **HN 3.8**: idempotents lift modulo `J`. -/
theorem liftRad : P25.LiftRad R := by
  rw [P25.liftRad_iff]
  intro a ha
  set J := Ring.jacobson R
  set X := ann J
  have hXJ : ∀ y ∈ X, ∀ k ∈ J, y * k = 0 := fun y hy k hk => hy k hk
  obtain ⟨b, hba, hb⟩ := exists_half hrev hann ha
  have ha' : (1 - a) * (1 - a) - (1 - a) ∈ J := by
    rw [show (1 - a) * (1 - a) - (1 - a) = a * a - a by noncomm_ring]; exact ha
  obtain ⟨c, hca, hc⟩ := exists_half hrev hann ha'
  have hinf : Ideal.span {b} ⊓ Ideal.span {c} = ⊥ := by
    refine eq_bot_of_inf_ann_jacobson hann (eq_bot_iff.mpr fun y hy => ?_)
    obtain ⟨⟨hyb, hyc⟩, hyX⟩ := hy
    have h1 := hb y ⟨hyb, hyX⟩
    have h2 := hc y ⟨hyc, hyX⟩
    have h3 : y * a = 0 := by
      rw [h2, mul_assoc, show (1 - a) * a = -(a * a - a) by noncomm_ring, mul_neg,
        hXJ y hyX _ ha, neg_zero]
    rw [Submodule.mem_bot, h1, h3]
  have hsup : Ideal.span {b} ⊔ Ideal.span {c} = ⊤ := by
    have hmem : b + c ∈ Ideal.span {b} ⊔ Ideal.span {c} :=
      Submodule.add_mem_sup (Ideal.mem_span_singleton_self b) (Ideal.mem_span_singleton_self c)
    have hu : IsUnit (b + c) := by
      have := isUnit_one_add (J.add_mem hba hca)
      rwa [show 1 + (b - a + (c - (1 - a))) = b + c by abel] at this
    exact Ideal.eq_top_of_isUnit_mem _ hmem hu
  obtain ⟨e, he, f, hf, hef⟩ :=
    Submodule.mem_sup.mp (hsup ▸ Submodule.mem_top : (1 : R) ∈ _)
  have hef0 : e * f = 0 := by
    have : e * f ∈ Ideal.span {b} ⊓ Ideal.span {c} :=
      ⟨mul_mem_right hann he f, (Ideal.span {c}).smul_mem e hf⟩
    rwa [hinf, Submodule.mem_bot] at this
  refine ⟨e, ?_, ?_⟩
  · calc e * e = e * (e + f) := by rw [mul_add, hef0, add_zero]
      _ = e := by rw [hef, mul_one]
  · obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp he
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hf
    have h1 : r * b - r * b * a ∈ J := by
      have : r * b - r * b * a = r * ((b - a) - (b - a) * a - (a * a - a)) := by noncomm_ring
      rw [this]
      exact J.smul_mem r (J.sub_mem (J.sub_mem hba (mul_mem_right hann hba a)) ha)
    have h2 : s * c * a ∈ J := by
      have : s * c * a = s * ((c - (1 - a)) * a - (a * a - a)) := by noncomm_ring
      rw [this]
      exact J.smul_mem s (J.sub_mem (mul_mem_right hann hca a) ha)
    have hfe : s * c = 1 - r * b := by rw [← hef]; abel
    have : r * b - a = (r * b - r * b * a) - s * c * a := by rw [hfe]; noncomm_ring
    rw [this]
    exact J.sub_mem h1 h2

end Hyp

end ReversibleDual

open ReversibleDual in
/-- **T_101054** (side codes `0 ∧ 2 ⟹ 0 ∧ 2 ∧ 2 ∧ 2`): a reversible left dual ring is semiperfect,
has finite left uniform dimension, is left finitely cogenerated and has essential left socle. -/
@[dart_ring_theorem]
theorem T_101054 {R : Type u} [Ring R] :
    P_35 R ∧ P_91.left R → P_25 R ∧ P_85.left R ∧ P_103.{u}.left R ∧ P_101.left R := by
  rintro ⟨h35, h91⟩
  have hrev : ∀ a b : R, a * b = 0 → b * a = 0 := h35
  have hann := ann_ann_of_P_91 hrev h91
  have h103 : P_103.{u}.left R := P_103_left hann
  exact ⟨⟨p24 hrev hann, liftRad hrev hann⟩, T_278 h103, h103, (T_212.mp h103).1⟩

/-- **T_101054, mirror** (side codes `0 ∧ 3 ⟹ 0 ∧ 3 ∧ 3 ∧ 3`), by `T_101054` at `Rᵐᵒᵖ`. -/
theorem T_101054_right {R : Type u} [Ring R] :
    P_35 R ∧ P_91.right R → P_25 R ∧ P_85.right R ∧ P_103.{u}.right R ∧ P_101.right R := by
  rintro ⟨h35, h91⟩
  obtain ⟨h25, h85, h103, h101⟩ :=
    T_101054 (R := Rᵐᵒᵖ) ⟨(SymmetricRingProperty.symmetric_iff' R P_35).mp h35, h91⟩
  exact ⟨(SymmetricRingProperty.symmetric_iff' R P_25).mpr h25, h85, h103, h101⟩

end DartLean
