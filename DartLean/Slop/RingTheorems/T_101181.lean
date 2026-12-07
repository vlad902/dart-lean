module

public import DartLean.Slop.FPF.FPFSameSideOre
public import DartLean.Slop.FPF.FPFSocleFinite
public import DartLean.Slop.RingProperties.P_96.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101181` — FPF on either side ∧ semiprime ∧ left quasi-duo ⟹ reduced

DaRT readable: "ring is finitely pseudo-Frobenius on the left or right AND ring is semiprime AND
ring is quasi-duo on the left ===> ring is reduced".

The left FPF half is proved below for left quasi-duo (`SPFPFQD.isReduced_of_P_96_left`).  The
right FPF half is the left FPF argument in `Rᵐᵒᵖ`, where left quasi-duo becomes right quasi-duo
(`SPFPFQD.isReduced_of_P_96_right`); semiprime and reduced are two-sided.

**Literature.**  We searched DaRT's publications and the held FPF literature (Faith–Page, *FPF Ring
Theory*, LMS LN 88 (1984); W. D. Burgess, *On nonsingular right FPF rings*, Comm. Algebra 12 (1984)
1729–1750; Lam–Dugas, *Quasi-duo rings and stable range descent*, JPAA 195 (2005) 243–259) and
found no statement of this rule, so `citation: []`.  The proof below uses Burgess's Pierce-stalk
machinery (Thm 1.3, already formalized in `FPFSemiprimeOre`) but not his deeper structure theory.

**The only use of quasi-duo** is through the following annihilator condition (`lemmaG_left`,
`lemmaG_right`): if `∑ sⱼ yⱼ = 1` and `z yⱼ = 0` for all `j`, then `z ∈ K` for a two-sided ideal `K`
containing no nonzero idempotent.  For left QD take `K = J(R)` (`yⱼ ∉ 𝔪` for some `j`, and `R/𝔪` is
a division ring for every maximal left ideal `𝔪`); for right QD take `K = J(Rᵐᵒᵖ)` read in `R`,
i.e. the intersection of the maximal right ideals.  So the rule holds whenever `R/J(R)` is reduced;
it is stated for the abstract `K` in `SPFPFQD.isReduced_of`.

**Proof** (`R` semiprime, left FPF, `Q = Qˡ_max(R)`).
1. *Support.*  For `v ∈ R` let `g` be the central idempotent with `l(R v R) = (1 - g) R`
   (Faith–Page 3.3B, `FPFQuot.exists_central_of_twoSided`).  Then `R (v + 1 - g)` is faithful,
   hence a generator: `1 = ∑ sⱼ yⱼ` with `l(v + 1 - g) yⱼ = 0` (`FPFSocle.exists_one_eq_sum`).
   With the annihilator condition: `w v = 0 ⟹ w g ∈ K`.
2. Let `b² = 0` and apply 1 to `v = b`: `b (b + 1 - g) = 0`, so `b yⱼ = 0` for all `j`.
3. *Stalks.*  Let `𝔪` be a maximal ideal of the centre with `b ∉ b·(central idempotents in 𝔪)`,
   i.e. `b̄ ≠ 0` in the Pierce stalk `S = Q / I_𝔪`, which is semisimple
   (`FPFSemiprimeOre.isSemisimpleRing_stalk`), hence Dedekind finite.  Since `b̄ ȳⱼ = 0`, `ȳⱼ` is
   not left invertible; regularity gives `ȳⱼ (1 - x ȳⱼ) = 0` with `1 - x ȳⱼ ≠ 0`.  Writing a
   preimage of `1 - x ȳⱼ` as `c t⁻¹` with `t` a unit of `Q` (Burgess Thm 1.3,
   `FPFSameSideOre.exists_frac`) and cutting `c` by a central idempotent of `𝔪` gives `a ∈ R` with
   `yⱼ a = 0` and `ā ≠ 0`.  By 1 (for `v = a`) `yⱼ gⱼ ∈ K` with `gⱼ ∉ 𝔪`.
4. `G = ∏ gⱼ ∉ 𝔪` and `G = ∑ sⱼ (yⱼ gⱼ) G ∈ K`, so `G = 0 ∈ 𝔪`: contradiction.  Hence every
   maximal `𝔪` contains a central idempotent `z` with `b z = b`; the `1 - z` generate the centre,
   so `b = 0`.

The proof uses the semisimplicity of the stalks of `Q`: no primeness of the stalks of `R` is
needed.
-/

namespace SPFPFQD

open MaxLeftQuotientRing FlatEpi FPFQuot FPFSemiprimeOre FPFSameSideOre

variable {B : Type u} [Ring B]

/-- The support trick: `R (v + 1 - g)` is a generator, `g` the central support of `R v R`. -/
theorem exists_gen (hsp : P_11 B) (hfpf : P_79.{u}.left B) (v : B) :
    ∃ g : B, g * g = g ∧ (∀ x, x * g = g * x) ∧ v * g = v ∧
      ∃ (n : ℕ) (s y : Fin n → B), ∑ i, s i * y i = 1 ∧
        ∀ i, ∀ w : B, w * (v + (1 - g)) = 0 → w * y i = 0 := by
  let T : Submodule B B := Submodule.span B (Set.range fun r : B => v * r)
  have hT : ∀ t ∈ T, ∀ r, t * r ∈ T := by
    intro t ht r
    induction ht using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, rfl⟩ := hx
      exact Submodule.subset_span ⟨y * r, by rw [mul_assoc]⟩
    | zero => rw [zero_mul]; exact T.zero_mem
    | add x y _ _ hx hy => rw [add_mul]; exact T.add_mem hx hy
    | smul c x _ hx => rw [smul_eq_mul, mul_assoc]; exact T.smul_mem c hx
  obtain ⟨g, hg, hgc, hTg, hgT⟩ := exists_central_of_twoSided hsp hfpf T hT
  have hvg : v * g = v := hTg v (Submodule.subset_span ⟨1, mul_one v⟩)
  let L : Ideal B := LinearMap.ker (LinearMap.mulRight B (v + (1 - g)))
  have hL : ∀ x : B, (∀ s, x * s ∈ L) → x = 0 := by
    intro x hx
    have hx' : ∀ s, x * s * (v + (1 - g)) = 0 := fun s => by
      simpa [L] using hx s
    have h1 : ∀ s, x * s * v = 0 := by
      intro s
      have e : x * s * (v + (1 - g)) * g = x * s * (v * g) + x * s * (g - g * g) := by
        noncomm_ring
      rw [hvg, hg, sub_self, mul_zero, add_zero, hx' s, zero_mul] at e
      exact e.symm
    have hxg : x * g = x := by
      have e := hx' 1
      rw [mul_one, mul_add, mul_sub, mul_one, show x * v = 0 by simpa using h1 1, zero_add,
        sub_eq_zero] at e
      exact e.symm
    have key : ∀ t ∈ T, ∀ s, x * s * t = 0 := by
      intro t ht
      induction ht using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨r, rfl⟩ := hy
        intro s
        rw [← mul_assoc, h1 s, zero_mul]
      | zero => intro s; rw [mul_zero]
      | add p q _ _ hp hq => intro s; rw [mul_add, hp, hq, add_zero]
      | smul c p _ hp =>
        intro s
        rw [smul_eq_mul, ← mul_assoc, mul_assoc x s c]
        exact hp (s * c)
    exact hgT x hxg fun t ht => by simpa using key t ht 1
  obtain ⟨n, s, y, hy, hsum⟩ := FPFSocle.exists_one_eq_sum hfpf L hL
  exact ⟨g, hg, hgc, hvg, n, s, y, hsum, fun i w hw => hy i w (by simpa [L] using hw)⟩

/-- **Core**: a semiprime left FPF ring is reduced as soon as some two-sided ideal `K` without
nonzero idempotents satisfies the annihilator condition (`∑ sⱼ yⱼ = 1`, `z yⱼ = 0` for all `j` ⟹
`z ∈ K`). -/
theorem isReduced_of (hsp : P_11 B) (hfpf : P_79.{u}.left B) (K : TwoSidedIdeal B)
    (hK0 : ∀ e ∈ K, e * e = e → e = 0)
    (hG : ∀ (n : ℕ) (s y : Fin n → B) (z : B), ∑ i, s i * y i = 1 → (∀ i, z * y i = 0) → z ∈ K) :
    IsReduced B := by
  classical
  have hns := P_73_left_of_P_79_left_of_P_11 hfpf hsp
  -- step 1: annihilators of `v` are pushed into `K` by the support of `v`
  have hS : ∀ v : B, ∃ g : B, g * g = g ∧ (∀ x, x * g = g * x) ∧ v * g = v ∧
      ∀ w, w * v = 0 → w * g ∈ K := by
    intro v
    obtain ⟨g, hg, hgc, hvg, n, s, y, hsum, hy⟩ := exists_gen hsp hfpf v
    refine ⟨g, hg, hgc, hvg, fun w hw => hG n s y _ hsum fun i => hy i _ ?_⟩
    calc w * g * (v + (1 - g)) = w * (g * v) + w * (g - g * g) := by noncomm_ring
      _ = 0 := by rw [← hgc v, ← mul_assoc, hw, zero_mul, hg, sub_self, mul_zero, add_zero]
  refine (isReduced_iff_pow_one_lt 2 one_lt_two).mpr fun b hb2 => ?_
  have hbb : b * b = 0 := by rw [← pow_two]; exact hb2
  -- step 2
  obtain ⟨gb, -, -, hbg, n, s, y, hsum, hy⟩ := exists_gen hsp hfpf b
  have hby : ∀ i, b * y i = 0 := fun i => hy i b (by
    rw [mul_add, hbb, zero_add, mul_sub, mul_one, hbg, sub_self])
  -- step 3–4: locally at every maximal ideal of the centre, `b` vanishes
  have hloc : ∀ 𝔪 : Ideal (Subring.center B), 𝔪.IsMaximal →
      ∃ z : Subring.center B, z * z = z ∧ z ∈ 𝔪 ∧ b * (z : B) = b := by
    intro 𝔪 h𝔪
    have := h𝔪.isPrime
    by_contra hcon
    have hπb : stalkπ 𝔪 (ofRing b) ≠ 0 := by
      intro h
      obtain ⟨z, hz, hzm, hq⟩ := (stalkπ_eq_zero_iff 𝔪 _).mp h
      exact hcon ⟨z, hz, hzm, ofRing_mul_ofCenter_eq_iff.mp hq⟩
    have hk : ∀ i, ∃ z : Subring.center B, z * z = z ∧ z ∉ 𝔪 ∧ y i * (z : B) ∈ K := by
      intro i
      have : IsSemisimpleRing (stalkIdeal 𝔪).ringCon.Quotient :=
        isSemisimpleRing_stalk 𝔪 hsp hfpf
      have : IsArtinianRing (stalkIdeal 𝔪).ringCon.Quotient := inferInstance
      set Y := stalkπ 𝔪 (ofRing (y i)) with hYdef
      obtain ⟨x, hx⟩ := isVonNeumannRegular_stalk 𝔪 hns Y
      have hq : Y * (1 - x * Y) = 0 := by rw [mul_sub, mul_one, ← mul_assoc, ← hx, sub_self]
      have hq0 : 1 - x * Y ≠ 0 := by
        intro h
        have h1 : x * Y = 1 := (sub_eq_zero.mp h).symm
        have h2 : Y * x = 1 := mul_eq_one_symm h1
        apply hπb
        calc stalkπ 𝔪 (ofRing b) = stalkπ 𝔪 (ofRing b) * Y * x := by rw [mul_assoc, h2, mul_one]
          _ = 0 := by rw [hYdef, ← map_mul, ← map_mul, hby i, map_zero, map_zero, zero_mul]
      obtain ⟨q, hqq⟩ := stalkπ_surjective 𝔪 (1 - x * Y)
      obtain ⟨t, c, v, hc, -, htv⟩ := exists_frac hsp hfpf q
      have hqc : q = ofRing c * v := by rw [← hc, mul_assoc, htv, mul_one]
      have hπc : stalkπ 𝔪 (ofRing c) ≠ 0 := by
        intro h0
        apply hq0
        rw [← hqq, hqc, map_mul, h0, zero_mul]
      have hyc : stalkπ 𝔪 (ofRing (y i * c)) = 0 := by
        rw [map_mul, map_mul, ← hc, map_mul, hqq, ← hYdef, ← mul_assoc, hq, zero_mul]
      obtain ⟨z, hz, hzm, hq'⟩ := (stalkπ_eq_zero_iff 𝔪 _).mp hyc
      rw [ofRing_mul_ofCenter_eq_iff] at hq'
      have hya : y i * (c * (1 - (z : B))) = 0 := by
        rw [← mul_assoc, mul_sub, mul_one, hq', sub_self]
      have hz0 : stalkπ 𝔪 (ofRing (z : B)) = 0 := stalkπ_ofCenter_of_mem 𝔪 hz hzm
      have hπa : stalkπ 𝔪 (ofRing (c * (1 - (z : B)))) ≠ 0 := by
        rwa [map_mul, map_mul, map_sub, map_sub, map_one, map_one, hz0, sub_zero, mul_one]
      obtain ⟨g, hg, hgc, hag, hw⟩ := hS (c * (1 - (z : B)))
      let gc : Subring.center B := ⟨g, Subring.mem_center_iff.mpr fun x => hgc x⟩
      have hgc2 : gc * gc = gc := Subtype.ext hg
      refine ⟨gc, hgc2, fun hm => hπa ?_, hw _ hya⟩
      rw [← hag, map_mul, map_mul, show ofRing g = ofCenter gc from rfl,
        stalkπ_ofCenter_of_mem 𝔪 hgc2 hm, mul_zero]
    choose g hg hgm hgK using hk
    let G : Subring.center B := ∏ i, g i
    have hGm : G ∉ 𝔪 := by
      intro h
      obtain ⟨i, -, hi⟩ := Ideal.IsPrime.prod_mem_iff.mp h
      exact hgm i hi
    have hGi : ∀ i, g i * G = G := by
      intro i
      simp only [G]
      rw [← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ i), ← mul_assoc, hg i]
    have hGG : G * G = G := by
      simp only [G]
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => hg i
    have hGK : (G : B) ∈ K := by
      have e : (G : B) = ∑ i, s i * (y i * (g i : B)) * G := by
        calc (G : B) = (∑ i, s i * y i) * G := by rw [hsum, one_mul]
          _ = ∑ i, s i * (y i * (g i : B)) * G := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            have : ((g i : B)) * (G : B) = G := congrArg Subtype.val (hGi i)
            rw [mul_assoc (s i) (y i), mul_assoc, mul_assoc, this]
      rw [e]
      exact sum_mem fun i _ => K.mul_mem_right _ _ (K.mul_mem_left _ _ (hgK i))
    have hG0 : (G : B) = 0 := hK0 _ hGK (congrArg Subtype.val hGG)
    exact hGm (by rw [show G = 0 from Subtype.ext hG0]; exact 𝔪.zero_mem)
  -- compactness
  let E : Set (Subring.center B) := {w | ∃ z : Subring.center B, z * z = z ∧ b * (z : B) = b ∧
    w = 1 - z}
  have hspan : Ideal.span E = ⊤ := by
    by_contra hne
    obtain ⟨𝔪, h𝔪, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨z, hz, hzm, hbz⟩ := hloc 𝔪 h𝔪
    have h1 : 1 - z ∈ 𝔪 := hle (Ideal.subset_span ⟨z, hz, hbz, rfl⟩)
    exact h𝔪.ne_top ((Ideal.eq_top_iff_one _).mpr (by simpa using 𝔪.add_mem h1 hzm))
  have key : ∀ w ∈ Ideal.span E, b * (w : B) = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨z, -, hbz, rfl⟩ := hx
      push_cast
      rw [mul_sub, mul_one, hbz, sub_self]
    | zero => simp
    | add x y _ _ hx hy => push_cast; rw [mul_add, hx, hy, add_zero]
    | smul a x _ hx =>
      rw [smul_eq_mul, Subring.coe_mul, ← mul_assoc, Subring.mem_center_iff.mp a.property b, mul_assoc,
        hx, mul_zero]
  simpa using key 1 (hspan ▸ Submodule.mem_top)

/-- An idempotent in the Jacobson radical is zero. -/
theorem eq_zero_of_mem_jacobson {A : Type*} [Ring A] {e : A} (he : e ∈ Ring.jacobson A)
    (hee : e * e = e) : e = 0 := by
  obtain ⟨u, hu⟩ := (TauCeti.Ring.isUnit_one_sub_of_mem_jacobson he).exists_left_inv
  calc e = u * (1 - e) * e := by rw [hu, one_mul]
    _ = 0 := by rw [mul_assoc, sub_mul, one_mul, hee, sub_self, mul_zero]

/-- In a left quasi-duo ring, `R/𝔪` is a division ring: `z y ∈ 𝔪`, `y ∉ 𝔪` ⟹ `z ∈ 𝔪`. -/
theorem mem_of_mul_mem_left {A : Type*} [Ring A] (h96 : ∀ I : Ideal A, I.IsMaximal → ∀ x ∈ I,
    ∀ r : A, x * r ∈ I) {I : Ideal A} (hI : I.IsMaximal) {z y : A} (hzy : z * y ∈ I)
    (hy : y ∉ I) : z ∈ I := by
  have hR : ∀ x ∈ I, ∀ r : A, x * r ∈ I := h96 I hI
  -- a left inverse modulo `I`
  have hinv : ∀ w : A, w ∉ I → ∃ b : A, 1 - b * w ∈ I := by
    intro w hw
    have htop : I ⊔ Ideal.span {w} = ⊤ :=
      hI.out.2 _ (lt_of_le_of_ne le_sup_left fun h =>
        hw (h ▸ Submodule.mem_sup_right (Ideal.mem_span_singleton_self w)))
    obtain ⟨i, hi, w', hw', hsum⟩ := Submodule.mem_sup.mp (htop ▸ Submodule.mem_top : (1 : A) ∈ _)
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp hw'
    exact ⟨b, by rw [← hsum, add_sub_cancel_right]; exact hi⟩
  obtain ⟨b, hb⟩ := hinv y hy
  have hbI : b ∉ I := fun h => hI.ne_top ((Ideal.eq_top_iff_one _).mpr (by
    simpa using I.add_mem hb (hR b h y)))
  obtain ⟨c, hc⟩ := hinv b hbI
  have hyc : y - c ∈ I := by
    have h1 : (1 - c * b) * y ∈ I := hR _ hc y
    have h2 : c * (1 - b * y) ∈ I := I.mul_mem_left c hb
    convert I.sub_mem h1 h2 using 1
    noncomm_ring
  have hyb : 1 - y * b ∈ I := by
    convert I.add_mem hc (hR _ (I.neg_mem hyc) b) using 1
    noncomm_ring
  convert I.add_mem (I.mul_mem_left z hyb) (hR _ hzy b) using 1
  noncomm_ring

/-- Mirror: `y z ∈ 𝔪`, `y ∉ 𝔪` ⟹ `z ∈ 𝔪` in a left quasi-duo ring. -/
theorem mem_of_mul_mem_right {A : Type*} [Ring A] (h96 : ∀ I : Ideal A, I.IsMaximal → ∀ x ∈ I,
    ∀ r : A, x * r ∈ I) {I : Ideal A} (hI : I.IsMaximal) {z y : A} (hyz : y * z ∈ I)
    (hy : y ∉ I) : z ∈ I := by
  have htop : I ⊔ Ideal.span {y} = ⊤ :=
    hI.out.2 _ (lt_of_le_of_ne le_sup_left fun h =>
      hy (h ▸ Submodule.mem_sup_right (Ideal.mem_span_singleton_self y)))
  obtain ⟨i, hi, w', hw', hsum⟩ := Submodule.mem_sup.mp (htop ▸ Submodule.mem_top : (1 : A) ∈ _)
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp hw'
  convert I.add_mem (h96 I hI i hi z) (I.mul_mem_left b hyz) using 1
  rw [← mul_assoc, ← add_mul, hsum, one_mul]

/-- `K = J(R)` for a left quasi-duo ring. -/
def jacK (B : Type*) [Ring B] : TwoSidedIdeal B :=
  TwoSidedIdeal.mk' (Ring.jacobson B) (Ring.jacobson B).zero_mem
    (fun hx hy => Ideal.add_mem _ hx hy) (fun hx => Submodule.neg_mem _ hx)
    (fun hy => Ideal.mul_mem_left _ _ hy) (fun hx => Ideal.mul_mem_right _ _ hx)

theorem mem_jacK {B : Type*} [Ring B] {z : B} : z ∈ jacK B ↔ z ∈ Ring.jacobson B :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ z

/-- `K = J(Rᵐᵒᵖ)`, read in `R`, for a right quasi-duo ring. -/
def jacOpK (B : Type*) [Ring B] : TwoSidedIdeal B :=
  TwoSidedIdeal.mk' {x | MulOpposite.op x ∈ Ring.jacobson Bᵐᵒᵖ} (by simp)
    (fun {x y} hx hy => by
      change MulOpposite.op (x + y) ∈ Ring.jacobson Bᵐᵒᵖ
      rw [MulOpposite.op_add]; exact Ideal.add_mem _ hx hy)
    (fun {x} hx => by
      change MulOpposite.op (-x) ∈ Ring.jacobson Bᵐᵒᵖ
      rw [MulOpposite.op_neg]; exact Submodule.neg_mem _ hx)
    (fun {x y} hy => by
      change MulOpposite.op (x * y) ∈ Ring.jacobson Bᵐᵒᵖ
      rw [MulOpposite.op_mul]
      exact Ideal.mul_mem_right (MulOpposite.op x) _ (show MulOpposite.op y ∈ _ from hy))
    (fun {x y} hx => by
      change MulOpposite.op (x * y) ∈ Ring.jacobson Bᵐᵒᵖ
      rw [MulOpposite.op_mul]
      exact Ideal.mul_mem_left _ (MulOpposite.op y) (show MulOpposite.op x ∈ _ from hx))

theorem mem_jacOpK {B : Type*} [Ring B] {z : B} :
    z ∈ jacOpK B ↔ MulOpposite.op z ∈ Ring.jacobson Bᵐᵒᵖ :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ z

theorem lemmaG_left (h96 : P_96.left B) (n : ℕ) (s y : Fin n → B) (z : B)
    (hsum : ∑ i, s i * y i = 1) (hz : ∀ i, z * y i = 0) : z ∈ jacK B := by
  rw [mem_jacK]
  rw [Ring.jacobson_eq_sInf_isMaximal]
  refine Submodule.mem_sInf.mpr fun (I : Ideal B) hI => ?_
  have hI : I.IsMaximal := hI
  by_cases h : ∃ i, y i ∉ I
  · obtain ⟨i, hi⟩ := h
    exact mem_of_mul_mem_left h96 hI (by rw [hz i]; exact I.zero_mem) hi
  · push Not at h
    exact absurd ((Ideal.eq_top_iff_one _).mpr (hsum ▸ sum_mem fun i _ => I.mul_mem_left _ (h i)))
      hI.ne_top

theorem lemmaG_right (h96 : P_96.right B) (n : ℕ) (s y : Fin n → B) (z : B)
    (hsum : ∑ i, s i * y i = 1) (hz : ∀ i, z * y i = 0) : z ∈ jacOpK B := by
  rw [mem_jacOpK]
  rw [Ring.jacobson_eq_sInf_isMaximal]
  refine Submodule.mem_sInf.mpr fun (I : Ideal Bᵐᵒᵖ) hI => ?_
  have hI : I.IsMaximal := hI
  by_cases h : ∃ i, MulOpposite.op (y i) ∉ I
  · obtain ⟨i, hi⟩ := h
    refine mem_of_mul_mem_right h96 hI ?_ hi
    rw [← MulOpposite.op_mul, hz i, MulOpposite.op_zero]
    exact I.zero_mem
  · push Not at h
    refine absurd ((Ideal.eq_top_iff_one _).mpr ?_) hI.ne_top
    have : (1 : Bᵐᵒᵖ) = ∑ i, MulOpposite.op (y i) * MulOpposite.op (s i) := by
      apply MulOpposite.unop_injective
      simp [← hsum]
    rw [this]
    exact sum_mem fun i _ => h96 I hI _ (h i) _

/-- **Left quasi-duo version** (`T_101181`). -/
theorem isReduced_of_P_96_left (hsp : P_11 B) (hfpf : P_79.{u}.left B) (h96 : P_96.left B) :
    IsReduced B :=
  isReduced_of hsp hfpf (jacK B) (fun _ he hee => eq_zero_of_mem_jacobson (mem_jacK.mp he) hee)
    (lemmaG_left h96)

/-- **Right quasi-duo version** (the right FPF half of `T_101181`, applied to `Rᵐᵒᵖ`). -/
theorem isReduced_of_P_96_right (hsp : P_11 B) (hfpf : P_79.{u}.left B) (h96 : P_96.right B) :
    IsReduced B :=
  isReduced_of hsp hfpf (jacOpK B) (fun e he hee => by
    have : MulOpposite.op e = 0 := eq_zero_of_mem_jacobson (A := Bᵐᵒᵖ) (mem_jacOpK.mp he) (by
      rw [← MulOpposite.op_mul, hee])
    simpa using this)
    (lemmaG_right h96)

end SPFPFQD

variable {R : Type u} [Ring R]

/-- **T_101181** (matching `T_101181/LOG.yaml`, `4:79 ∧ 0:11 ∧ 2:96 ⟹ 0:10`): *a semiprime left
quasi-duo ring that is FPF on the left or right is reduced*. -/
@[dart_ring_theorem]
theorem T_101181 : (P_79.left R ∨ P_79.right R) ∧ P_11 R ∧ P_96.left R → P_10 R
  | ⟨.inl h79, hsp, h96⟩ => SPFPFQD.isReduced_of_P_96_left hsp h79 h96
  | ⟨.inr h79, hsp, h96⟩ =>
    (SymmetricRingProperty.symmetric_iff' R P_10).mpr
      (SPFPFQD.isReduced_of_P_96_right (B := Rᵐᵒᵖ)
        ((SymmetricRingProperty.symmetric_iff' R P_11).mp hsp) h79
        (RingProperty.right_op_of_left R h96))

end DartLean
