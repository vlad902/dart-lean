module

public import DartLean.RingProperties.P_43.Def
public import DartLean.Slop.RingProperties.P_19.Def
public import DartLean.Slop.RingProperties.P_80.Meta
public import DartLean.Slop.RingProperties.P_95.Meta
public import DartLean.Slop.Injectivity.PInjective
public import DartLean.Slop.Annihilators.FiniteLocalRing

public import TauCeti.RingTheory.Idempotents.Corner.Basic

@[expose] public section

universe u

/-! # `T_100790` — finite ∧ left principally injective ⟹ quasi-Frobenius

**Proof.**  Let `R` be finite and left P-injective, i.e. `r(l(a)) = aR` for every `a`
(`P_95_iff`).

1. *Reduction to a basic ring.*  By Wedderburn–Artin `R / J ≅ ∏ᵢ Mₙᵢ(Dᵢ)` with every `Dᵢ` a finite
   field (Wedderburn's little theorem).  Lift `ē = (E₀₀)ᵢ` to an idempotent `e` (a power of any
   preimage is idempotent in a finite ring).  Then `e` is full (`ReR = R`: `Σ Eⱼ₀ ē E₀ⱼ = 1` modulo
   `J`) and `B = eRe` has `B / J(B) ≅ ē(R/J)ē ≅ ∏ Dᵢ` commutative, so every maximal left or right
   ideal of `B` is two-sided.  `B` is left P-injective (`MP_8_P_95`) and Morita equivalent to `R`
   (`Corner.corner_isMoritaEquivalent`), and self-injectivity is Morita invariant (`MP_1_P_80`).
2. *The basic case: counting.*  Let `B` be finite, left P-injective, with all maximal one-sided
   ideals two-sided.  For a maximal (two-sided) ideal `𝔪`, put `r(𝔪) = {y | 𝔪 y = 0}`.  If
   `0 ≠ x ∈ r(𝔪)` then `l(x) = 𝔪`, so `r(𝔪) = r(l(x)) = xB` for *every* such `x`: `r(𝔪)` is zero
   or a simple right ideal.  Its annihilator `σ(𝔪) = r(x)` is then a maximal right, hence maximal
   two-sided, ideal and `|r(𝔪)| = |B/σ(𝔪)|`, while `Bx ≅ B/𝔪` gives `|r(𝔪)| ≥ |B/𝔪|`.
   `σ` is onto: given `𝔫`, take an idempotent `e ∉ 𝔫` lying in every other maximal ideal and a
   minimal left ideal `Bk ⊆ Be`; then `𝔪 = l(k)` has `k e = k ≠ 0`, so `σ(𝔪) = 𝔫`.  Hence `σ` is
   a permutation of the finitely many maximal ideals and
   `∏ |r(𝔪)| = ∏ |B/σ(𝔪)| = ∏ |B/𝔪|`, which with `|r(𝔪)| ≥ |B/𝔪|` forces `|r(𝔪)| = |B/𝔪|`.
3. *Injectivity by counting.*  So `|Hom(T, B)| ≤ |T|` for every simple left module `T`, hence
   (left exactness of `Hom(-, B)`, induction on a composition series) `|Hom(X, B)| ≤ |X|` for every
   finite left module `X`.  For a left ideal `L`, the restriction `Hom(B, B) → Hom(L, B)` has
   kernel `Hom(B/L, B)`, so its image has at least `|B| / |B/L| = |L| ≥ |Hom(L, B)|` elements:
   it is onto, and Baer's criterion makes `B` left self-injective.  A finite ring is Noetherian,
   so `R` is quasi-Frobenius.

This is the left-handed form of the stronger statement "a finite right mininjective ring is QF";
the counting replaces Nicholson–Yousif, *Quasi-Frobenius Rings* (CUP 2003), Thms 2.15, 2.29, 1.50.
M. Harada, *Self mini-injective rings*, Osaka J. Math. 19 (1982) 587–597, Prop. 8 has the
socle-counting step for finite-dimensional algebras (conclusion: QF-2) but not this rule, so it is uncited.

Finiteness is essential: Björk's example (`RING_38`) is left and right Artinian and one-sided
P-injective but not QF.
-/

namespace DartLean

namespace FinitePInjQF

open MulOpposite

/-! ### The basic case -/

section Basic

variable {B : Type u} [Ring B]

/-- The right annihilator `r(I) = {y | I y = 0}` of a left ideal, as an additive subgroup. -/
def rAnn (I : Ideal B) : AddSubgroup B where
  carrier := {y | ∀ m ∈ I, m * y = 0}
  add_mem' ha hb m hm := by rw [mul_add, ha m hm, hb m hm, add_zero]
  zero_mem' m _ := mul_zero m
  neg_mem' ha m hm := by rw [mul_neg, ha m hm, neg_zero]

theorem mem_rAnn {I : Ideal B} {y : B} : y ∈ rAnn I ↔ ∀ m ∈ I, m * y = 0 := Iff.rfl

theorem mul_mem_rAnn {I : Ideal B} {y : B} (hy : y ∈ rAnn I) (c : B) : y * c ∈ rAnn I :=
  fun m hm => by rw [← mul_assoc, hy m hm, zero_mul]

/-- The left annihilator `l(x)` of an element, as a left ideal. -/
def lAnn (x : B) : Ideal B where
  carrier := {z | z * x = 0}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    rw [add_mul, ha, hb, add_zero]
  zero_mem' := zero_mul x
  smul_mem' c z hz := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul] at *
    rw [mul_assoc, hz, mul_zero]

theorem mem_lAnn {x z : B} : z ∈ lAnn x ↔ z * x = 0 := Iff.rfl

theorem lAnn_eq_of_mem_rAnn {I : Ideal B} (hI : I.IsMaximal) {x : B} (hx : x ∈ rAnn I)
    (hx0 : x ≠ 0) : lAnn x = I := by
  have hle : I ≤ lAnn x := fun m hm => hx m hm
  have hne : lAnn x ≠ ⊤ := fun h => hx0 (by
    have : (1 : B) ∈ lAnn x := h ▸ Submodule.mem_top
    simpa [mem_lAnn] using this)
  exact (hI.eq_of_le hne hle).symm

/-- The annihilator `σ(I) = {b | r(I) b = 0}` of the right module `r(I)`, a left ideal. -/
def sig (I : Ideal B) : Ideal B where
  carrier := {b | ∀ y ∈ rAnn I, y * b = 0}
  add_mem' {a b} ha hb y hy := by rw [mul_add, ha y hy, hb y hy, add_zero]
  zero_mem' y _ := mul_zero y
  smul_mem' c b hb y hy := by
    rw [smul_eq_mul, ← mul_assoc]
    exact hb _ (mul_mem_rAnn hy c)

theorem mem_sig {I : Ideal B} {b : B} : b ∈ sig I ↔ ∀ y ∈ rAnn I, y * b = 0 := Iff.rfl

section PInj

variable (hP : ∀ a b : B, (∀ x : B, x * a = 0 → x * b = 0) → ∃ c : B, b = a * c)
include hP

/-- `r(I) = xB` for every nonzero `x ∈ r(I)`. -/
theorem exists_eq_mul_of_mem_rAnn {I : Ideal B} (hI : I.IsMaximal) {x y : B} (hx : x ∈ rAnn I)
    (hx0 : x ≠ 0) (hy : y ∈ rAnn I) : ∃ c, y = x * c := by
  refine hP x y fun z hz => ?_
  have : z ∈ I := by rw [← lAnn_eq_of_mem_rAnn hI hx hx0]; exact hz
  exact hy z this

/-- `xB` is a simple right ideal. -/
theorem exists_eq_mul_mul {I : Ideal B} (hI : I.IsMaximal) {x : B} (hx : x ∈ rAnn I)
    {t : B} (ht : x * t ≠ 0) : ∃ c, x = x * t * c :=
  exists_eq_mul_of_mem_rAnn hP hI (mul_mem_rAnn hx t) ht hx

variable (hQr : ∀ I : Ideal Bᵐᵒᵖ, I.IsMaximal → ∀ x ∈ I, ∀ r, x * r ∈ I)
include hQr

/-- Right quasi-duo: the maximal right ideal `r(x)` is two-sided. -/
theorem mul_mul_eq_zero {I : Ideal B} (hI : I.IsMaximal) {x : B} (hx : x ∈ rAnn I) (hx0 : x ≠ 0)
    {b : B} (hb : x * b = 0) (r : B) : x * (r * b) = 0 := by
  let N : Ideal Bᵐᵒᵖ :=
    { carrier := {y | x * y.unop = 0}
      add_mem' := fun {a c} ha hc => by
        simp only [Set.mem_ofPred_eq, unop_add, mul_add] at *
        rw [ha, hc, add_zero]
      zero_mem' := by simp
      smul_mem' := fun c y hy => by
        simp only [Set.mem_ofPred_eq, smul_eq_mul, unop_mul] at *
        rw [← mul_assoc, hy, zero_mul] }
  have hmemN : ∀ z : B, op z ∈ N ↔ x * z = 0 := fun _ => Iff.rfl
  have hNmax : N.IsMaximal := by
    rw [Ideal.isMaximal_iff]
    refine ⟨fun h => hx0 (by simpa using (hmemN 1).mp h), fun J y hNJ hyN hyJ => ?_⟩
    have hy : x * y.unop ≠ 0 := hyN
    obtain ⟨c, hc⟩ := exists_eq_mul_mul hP hI hx hy
    have h1 : op (1 - y.unop * c) ∈ N := by
      rw [hmemN, mul_sub, mul_one, ← mul_assoc, ← hc, sub_self]
    have h2 : op (y.unop * c) ∈ J := by
      rw [op_mul, op_unop]
      exact J.mul_mem_left _ hyJ
    have := J.add_mem (hNJ h1) h2
    rwa [← op_add, sub_add_cancel, op_one] at this
  have := hQr N hNmax (op b) ((hmemN b).mpr hb) (op r)
  rw [← op_mul, hmemN] at this
  exact this

theorem mem_sig_iff {I : Ideal B} (hI : I.IsMaximal) {x : B} (hx : x ∈ rAnn I) (hx0 : x ≠ 0)
    {b : B} : b ∈ sig I ↔ x * b = 0 := by
  refine ⟨fun h => h x hx, fun h y hy => ?_⟩
  obtain ⟨c, rfl⟩ := exists_eq_mul_of_mem_rAnn hP hI hx hx0 hy
  rw [mul_assoc]
  exact mul_mul_eq_zero hP hQr hI hx hx0 h c

theorem sig_isMaximal {I : Ideal B} (hI : I.IsMaximal) {x : B} (hx : x ∈ rAnn I)
    (hx0 : x ≠ 0) : (sig I).IsMaximal := by
  have hmem := fun b => mem_sig_iff hP hQr hI hx hx0 (b := b)
  have hNr : ∀ a c, a ∈ sig I → a * c ∈ sig I := fun a c ha => by
    rw [hmem] at ha ⊢
    rw [← mul_assoc, ha, zero_mul]
  have hinv : ∀ a, a ∉ sig I → ∃ c, a * c - 1 ∈ sig I := fun a ha => by
    rw [hmem] at ha
    obtain ⟨c, hc⟩ := exists_eq_mul_mul hP hI hx ha
    refine ⟨c, ?_⟩
    rw [hmem, mul_sub, mul_one, ← mul_assoc, ← hc, sub_self]
  rw [Ideal.isMaximal_iff]
  have h1 : (1 : B) ∉ sig I := fun h => hx0 (by rw [hmem, mul_one] at h; exact h)
  refine ⟨h1, fun J a hNJ haN haJ => ?_⟩
  obtain ⟨b, hb⟩ := hinv a haN
  have hbN : b ∉ sig I := fun hbN => h1 (by
    have e : (1 : B) = a * b - (a * b - 1) := by abel
    rw [e]
    exact (sig I).sub_mem ((sig I).mul_mem_left _ hbN) hb)
  obtain ⟨c, hc⟩ := hinv b hbN
  have hba : b * a - 1 ∈ sig I := by
    have e : b * a - 1 = b * (-(a * (b * c - 1)) + (a * b - 1) * c) + (b * c - 1) := by
      noncomm_ring
    rw [e]
    exact (sig I).add_mem ((sig I).mul_mem_left _ ((sig I).add_mem
      ((sig I).neg_mem ((sig I).mul_mem_left _ hc)) (hNr _ _ hb))) hc
  have e : (1 : B) = b * a - (b * a - 1) := by abel
  rw [e]
  exact J.sub_mem (J.mul_mem_left _ haJ) (hNJ hba)

/-- `|r(I)| = |B / σ(I)|`. -/
theorem card_rAnn_eq {I : Ideal B} (hI : I.IsMaximal) {x : B} (hx : x ∈ rAnn I) (hx0 : x ≠ 0) :
    Nat.card (rAnn I) = (sig I).toAddSubgroup.index := by
  let f : B →+ B := AddMonoidHom.mulLeft x
  have hker : f.ker = (sig I).toAddSubgroup := by
    ext b
    rw [AddMonoidHom.mem_ker, Submodule.mem_toAddSubgroup, mem_sig_iff hP hQr hI hx hx0]
    rfl
  have hrange : f.range = rAnn I := by
    ext y
    rw [AddMonoidHom.mem_range]
    constructor
    · rintro ⟨b, rfl⟩
      exact mul_mem_rAnn hx b
    · intro hy
      obtain ⟨c, rfl⟩ := exists_eq_mul_of_mem_rAnn hP hI hx hx0 hy
      exact ⟨c, rfl⟩
  rw [← hker, AddSubgroup.index_ker, hrange]

end PInj

variable (hP : ∀ a b : B, (∀ x : B, x * a = 0 → x * b = 0) → ∃ c : B, b = a * c)
variable (hQl : ∀ I : Ideal B, I.IsMaximal → ∀ x ∈ I, ∀ r, x * r ∈ I)
variable (hQr : ∀ I : Ideal Bᵐᵒᵖ, I.IsMaximal → ∀ x ∈ I, ∀ r, x * r ∈ I)
include hQl in
/-- `Bx ≅ B / I` embeds in `r(I)`, so `|B / I| ≤ |r(I)|`. -/
theorem index_le_card_rAnn [Finite B] {I : Ideal B} (hI : I.IsMaximal) {x : B}
    (hx : x ∈ rAnn I) (hx0 : x ≠ 0) : I.toAddSubgroup.index ≤ Nat.card (rAnn I) := by
  let g : B →+ B := AddMonoidHom.mulRight x
  have hker : g.ker = I.toAddSubgroup := by
    ext b
    rw [AddMonoidHom.mem_ker, Submodule.mem_toAddSubgroup, ← lAnn_eq_of_mem_rAnn hI hx hx0]
    rfl
  have hle : g.range ≤ rAnn I := by
    rintro _ ⟨b, rfl⟩ m hm
    change m * (b * x) = 0
    rw [← mul_assoc]
    exact hx _ (hQl I hI m hm b)
  rw [← hker, AddSubgroup.index_ker]
  exact AddSubgroup.card_le_of_le hle

theorem finite_ideal [Finite B] : Finite (Ideal B) :=
  Finite.of_injective (fun I : Ideal B => (I : Set B)) SetLike.coe_injective

include hQl in
/-- An idempotent outside `𝔫` lying in every other maximal ideal. -/
theorem exists_idempotent [Finite B] {𝔫 : Ideal B} (h𝔫 : 𝔫.IsMaximal) :
    ∃ e : B, IsIdempotentElem e ∧ e ∉ 𝔫 ∧ ∀ 𝔫' : Ideal B, 𝔫'.IsMaximal → 𝔫' ≠ 𝔫 → e ∈ 𝔫' := by
  classical
  have := finite_ideal (B := B)
  have key : ∀ T : Finset (Ideal B), (∀ 𝔫' ∈ T, 𝔫'.IsMaximal ∧ 𝔫' ≠ 𝔫) →
      ∃ x : B, (∀ 𝔫' ∈ T, x ∈ 𝔫') ∧ 1 - x ∈ 𝔫 := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact fun _ => ⟨1, by simp, by simp⟩
    | insert 𝔫'' T _ ih =>
      intro hT
      obtain ⟨x, hxT, hx1⟩ := ih fun 𝔫' h => hT 𝔫' (Finset.mem_insert_of_mem h)
      obtain ⟨hmax, hne⟩ := hT 𝔫'' (Finset.mem_insert_self _ _)
      have hsup : 𝔫 ⊔ 𝔫'' = ⊤ := by
        by_contra h
        have h1 : 𝔫 = 𝔫 ⊔ 𝔫'' := h𝔫.eq_of_le h le_sup_left
        have h2 : 𝔫'' ≤ 𝔫 := h1 ▸ le_sup_right
        exact hne (hmax.eq_of_le h𝔫.ne_top h2)
      have h1 : (1 : B) ∈ 𝔫 ⊔ 𝔫'' := hsup ▸ Submodule.mem_top
      obtain ⟨c, hc, a, ha, hca⟩ := Submodule.mem_sup.mp h1
      refine ⟨a * x, fun 𝔫' h => ?_, ?_⟩
      · rcases Finset.mem_insert.mp h with rfl | h
        · exact hQl _ hmax a ha x
        · exact 𝔫'.mul_mem_left a (hxT 𝔫' h)
      · have e : 1 - a * x = (1 - a) * x + (1 - x) := by noncomm_ring
        have h1a : 1 - a = c := by rw [← hca]; abel
        rw [e, h1a]
        exact 𝔫.add_mem (hQl _ h𝔫 c hc x) hx1
  set T : Finset (Ideal B) := (Set.toFinite {𝔫' : Ideal B | 𝔫'.IsMaximal ∧ 𝔫' ≠ 𝔫}).toFinset
  obtain ⟨x, hxT, hx1⟩ := key T fun 𝔫' h => by simpa [T] using h
  obtain ⟨n, hn, hidem⟩ := FiniteLocalRing.exists_pow_isIdempotentElem x
  have hpow1 : ∀ k : ℕ, 1 - x ^ k ∈ 𝔫 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have e : 1 - x ^ (k + 1) = (1 - x ^ k) + x ^ k * (1 - x) := by rw [pow_succ]; noncomm_ring
      rw [e]
      exact 𝔫.add_mem ih (𝔫.mul_mem_left _ hx1)
  refine ⟨x ^ n, hidem, fun h => h𝔫.ne_top ((Ideal.eq_top_iff_one _).mpr (by
    have := 𝔫.add_mem (hpow1 n) h
    rwa [sub_add_cancel] at this)), fun 𝔫' h𝔫' hne => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn
  rw [pow_succ]
  exact 𝔫'.mul_mem_left _ (hxT 𝔫' (by simp [T, h𝔫', hne]))

include hP hQl hQr in
/-- `σ` is onto the maximal ideals. -/
theorem exists_sig_eq [Finite B] {𝔫 : Ideal B} (h𝔫 : 𝔫.IsMaximal) :
    ∃ I : Ideal B, I.IsMaximal ∧ rAnn I ≠ ⊥ ∧ sig I = 𝔫 := by
  have := finite_ideal (B := B)
  obtain ⟨e, he, he𝔫, heO⟩ := exists_idempotent hQl h𝔫
  have he0 : e ≠ 0 := fun h => he𝔫 (h ▸ 𝔫.zero_mem)
  let S : Set (Ideal B) := {K | K ≠ ⊥ ∧ ∀ y ∈ K, y * e = y}
  have hspan : Ideal.span {e} ∈ S := by
    refine ⟨fun h => he0 ?_, fun y hy => ?_⟩
    · have : e ∈ Ideal.span {e} := Ideal.subset_span rfl
      rw [h] at this
      simpa using this
    · obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hy
      rw [mul_assoc, he.eq]
  obtain ⟨K, ⟨hK0, hKe⟩, hKmin⟩ := WellFounded.has_min wellFounded_lt S ⟨_, hspan⟩
  obtain ⟨k, hkK, hk0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK0
  have hke : k * e = k := hKe k hkK
  have hmax : (lAnn k).IsMaximal := by
    rw [Ideal.isMaximal_iff]
    refine ⟨fun h => hk0 (by simpa [mem_lAnn] using h), fun J a hJ ha haJ => ?_⟩
    have hak : a * k ≠ 0 := ha
    have hle : Ideal.span {a * k} ≤ K := by
      rw [Ideal.span_le, Set.singleton_subset_iff]
      exact K.mul_mem_left a hkK
    have hmemS : Ideal.span {a * k} ∈ S := by
      refine ⟨fun h => hak ?_, fun y hy => ?_⟩
      · have : a * k ∈ Ideal.span {a * k} := Ideal.subset_span rfl
        rw [h] at this
        simpa using this
      · exact hKe y (hle hy)
    have heq : Ideal.span {a * k} = K := by
      by_contra hne
      exact hKmin _ hmemS (lt_of_le_of_ne hle hne)
    have : k ∈ Ideal.span {a * k} := heq ▸ hkK
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp this
    have h1 : 1 - c * a ∈ lAnn k := by
      rw [mem_lAnn, sub_mul, one_mul, mul_assoc, hc, sub_self]
    have := J.add_mem (hJ h1) (J.mul_mem_left c haJ)
    rwa [sub_add_cancel] at this
  have hkr : k ∈ rAnn (lAnn k) := fun m hm => hm
  refine ⟨lAnn k, hmax, fun h => hk0 (by rw [h] at hkr; exact hkr), ?_⟩
  have hsmax := sig_isMaximal hP hQr hmax hkr hk0
  by_contra hne
  have := heO _ hsmax hne
  rw [mem_sig] at this
  exact hk0 (by rw [← hke]; exact this k hkr)

include hP hQl hQr in
/-- **The counting step**: `|r(𝔪)| ≤ |B / 𝔪|` for every maximal left ideal `𝔪`. -/
theorem card_rAnn_le [Finite B] {I : Ideal B} (hI : I.IsMaximal) :
    Nat.card (rAnn I) ≤ I.toAddSubgroup.index := by
  classical
  have := finite_ideal (B := B)
  set F : Finset (Ideal B) := (Set.toFinite {I : Ideal B | I.IsMaximal}).toFinset with hF
  have memF : ∀ I, I ∈ F ↔ I.IsMaximal := fun I => by simp [F]
  set FD := F.filter (fun I => rAnn I ≠ ⊥)
  have hsurj : Set.SurjOn sig (FD : Set (Ideal B)) (F : Set (Ideal B)) := by
    intro 𝔫 h𝔫
    obtain ⟨J, hJ, hJ0, hJ𝔫⟩ := exists_sig_eq hP hQl hQr ((memF 𝔫).mp h𝔫)
    exact ⟨J, by simp [FD, memF, hJ, hJ0], hJ𝔫⟩
  have hcard := Finset.card_le_card_of_surjOn sig hsurj
  have hFD : FD = F := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hcard
  have hne : ∀ J ∈ F, rAnn J ≠ ⊥ := fun J hJ => by
    rw [← hFD] at hJ
    exact (Finset.mem_filter.mp hJ).2
  have hx : ∀ J ∈ F, ∃ x ∈ rAnn J, x ≠ 0 := fun J hJ => by
    by_contra h
    simp only [not_exists, not_and, not_not] at h
    exact hne J hJ ((AddSubgroup.eq_bot_iff_forall _).mpr h)
  have hmaps : Set.MapsTo sig (F : Set (Ideal B)) (F : Set (Ideal B)) := by
    intro J hJ
    obtain ⟨x, hxJ, hx0⟩ := hx J hJ
    exact (memF _).mpr (sig_isMaximal hP hQr ((memF J).mp hJ) hxJ hx0)
  have hsurj' : Set.SurjOn sig (F : Set (Ideal B)) (F : Set (Ideal B)) := hFD ▸ hsurj
  have hinj := Finset.injOn_of_surjOn_of_card_le sig hmaps hsurj' le_rfl
  have hprod : ∏ J ∈ F, Nat.card (rAnn J) = ∏ J ∈ F, J.toAddSubgroup.index :=
    Finset.prod_nbij sig (fun J hJ => hmaps hJ) hinj hsurj' fun J hJ => by
      obtain ⟨x, hxJ, hx0⟩ := hx J hJ
      exact card_rAnn_eq hP hQr ((memF J).mp hJ) hxJ hx0
  by_contra hlt
  have hlt := not_le.mp hlt
  have hpos : ∀ J ∈ F, 0 < J.toAddSubgroup.index := fun J _ =>
    Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite
  have hle : ∀ J ∈ F, J.toAddSubgroup.index ≤ Nat.card (rAnn J) := fun J hJ => by
    obtain ⟨x, hxJ, hx0⟩ := hx J hJ
    exact index_le_card_rAnn hQl ((memF J).mp hJ) hxJ hx0
  have := Finset.prod_lt_prod₀ hpos hle ⟨I, (memF I).mpr hI, hlt⟩
  omega


/-! ### From `|r(𝔪)| ≤ |B/𝔪|` to Baer's criterion -/

-- The counting hypothesis feeding Baer's criterion: `|r(𝔪)| ≤ |B/𝔪|` for every maximal left
-- ideal `𝔪` (`card_rAnn_le` in the P-injective case).
variable (hcard : ∀ I : Ideal B, I.IsMaximal → Nat.card (rAnn I) ≤ I.toAddSubgroup.index)

/-- Restriction of maps `X → B` to a submodule. -/
def restrict {X : Type*} [AddCommGroup X] [Module B X] (S : Submodule B X) :
    (X →ₗ[B] B) →+ (S →ₗ[B] B) where
  toFun f := f ∘ₗ S.subtype
  map_zero' := LinearMap.zero_comp _
  map_add' _ _ := LinearMap.add_comp _ _ _

instance finite_quot {X : Type*} [AddCommGroup X] [Module B X] [Finite X] (S : Submodule B X) :
    Finite (X ⧸ S) :=
  Finite.of_surjective _ S.mkQ_surjective

theorem finite_hom [Finite B] {Y : Type*} [AddCommGroup Y] [Module B Y] [Finite Y] :
    Finite (Y →ₗ[B] B) :=
  Finite.of_injective (fun f : Y →ₗ[B] B => (f : Y → B)) DFunLike.coe_injective

/-- The kernel of the restriction is `Hom(X / S, B)`. -/
theorem card_ker_restrict_le [Finite B] {X : Type*} [AddCommGroup X] [Module B X] [Finite X]
    (S : Submodule B X) : Nat.card (restrict S).ker ≤ Nat.card (X ⧸ S →ₗ[B] B) := by
  have := finite_hom (B := B) (Y := X ⧸ S)
  refine Nat.card_le_card_of_injective
    (fun f => S.liftQ f.val (fun s hs => LinearMap.mem_ker.mpr ?_)) ?_
  · have h := f.property
    rw [AddMonoidHom.mem_ker] at h
    have := LinearMap.congr_fun h ⟨s, hs⟩
    simpa [restrict] using this
  · intro f g hfg
    apply Subtype.ext
    ext x
    have := LinearMap.congr_fun hfg (S.mkQ x)
    simpa using this

/-- Left exactness of `Hom(-, B)`: `|Hom(X, B)| ≤ |Hom(X / S, B)| · |Hom(S, B)|`. -/
theorem card_hom_le_mul [Finite B] {X : Type*} [AddCommGroup X] [Module B X] [Finite X]
    (S : Submodule B X) :
    Nat.card (X →ₗ[B] B) ≤ Nat.card (X ⧸ S →ₗ[B] B) * Nat.card (S →ₗ[B] B) := by
  have := finite_hom (B := B) (Y := S)
  have := finite_hom (B := B) (Y := X)
  rw [← AddSubgroup.card_mul_index (restrict S).ker, AddSubgroup.index_ker]
  exact Nat.mul_le_mul (card_ker_restrict_le S) (Nat.card_le_card_of_injective _ Subtype.val_injective)

include hcard in
/-- `|Hom(S, B)| ≤ |S|` for a minimal nonzero submodule `S`. -/
theorem card_hom_simple_le [Finite B] {X : Type*} [AddCommGroup X] [Module B X] [Finite X]
    (S : Submodule B X) (hS0 : S ≠ ⊥) (hmin : ∀ S' : Submodule B X, S' ≠ ⊥ → S' ≤ S → S' = S) :
    Nat.card (S →ₗ[B] B) ≤ Nat.card S := by
  obtain ⟨s, hsS, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS0
  have hspan : ∀ t ∈ S, ∃ b : B, b • s = t := by
    have : Submodule.span B {s} = S := hmin _ (by simpa using hs0)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hsS)
    intro t ht
    rw [← this, Submodule.mem_span_singleton] at ht
    exact ht
  let I : Ideal B := LinearMap.ker (LinearMap.toSpanSingleton B X s)
  have hmemI : ∀ b, b ∈ I ↔ b • s = 0 := fun b => by simp [I]
  have hImax : I.IsMaximal := by
    rw [Ideal.isMaximal_iff]
    refine ⟨fun h => hs0 (by simpa using (hmemI 1).mp h), fun J a hIJ haI haJ => ?_⟩
    have has : a • s ≠ 0 := fun h => haI ((hmemI a).mpr h)
    have h2 : Submodule.span B {a • s} = S := hmin _ (by simpa using has)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (S.smul_mem a hsS))
    have : s ∈ Submodule.span B {a • s} := h2 ▸ hsS
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp this
    have h1 : 1 - c * a ∈ I := by
      rw [hmemI, sub_smul, one_smul, mul_smul, hc, sub_self]
    have := J.add_mem (hIJ h1) (J.mul_mem_left c haJ)
    rwa [sub_add_cancel] at this
  have h1 : Nat.card (S →ₗ[B] B) ≤ Nat.card (rAnn I) := by
    refine Nat.card_le_card_of_injective (fun f => ⟨f ⟨s, hsS⟩, fun m hm => ?_⟩) ?_
    · rw [← smul_eq_mul, ← f.map_smul]
      have : m • (⟨s, hsS⟩ : S) = 0 := Subtype.ext ((hmemI m).mp hm)
      rw [this, map_zero]
    · intro f g hfg
      have hfg' : f ⟨s, hsS⟩ = g ⟨s, hsS⟩ := congrArg Subtype.val hfg
      ext ⟨t, ht⟩
      obtain ⟨b, rfl⟩ := hspan t ht
      have e : (⟨b • s, ht⟩ : S) = b • ⟨s, hsS⟩ := rfl
      rw [e, f.map_smul, g.map_smul, hfg']
  have h2 : Nat.card S = I.toAddSubgroup.index := by
    let g : B →+ S :=
      { toFun := fun b => ⟨b • s, S.smul_mem b hsS⟩
        map_zero' := by ext; simp
        map_add' := fun a b => by ext; simp [add_smul] }
    have hker : g.ker = I.toAddSubgroup := by
      ext b
      rw [AddMonoidHom.mem_ker, Submodule.mem_toAddSubgroup, hmemI]
      exact Subtype.ext_iff
    have hrange : g.range = ⊤ := by
      rw [eq_top_iff]
      rintro ⟨t, ht⟩ -
      obtain ⟨b, rfl⟩ := hspan t ht
      exact ⟨b, rfl⟩
    rw [← hker, AddSubgroup.index_ker, hrange, AddSubgroup.card_top]
  rw [h2]
  exact h1.trans (hcard I hImax)

theorem finite_submodule {X : Type*} [AddCommGroup X] [Module B X] [Finite X] :
    Finite (Submodule B X) :=
  Finite.of_injective (fun S : Submodule B X => (S : Set X)) SetLike.coe_injective

include hcard in
/-- `|Hom(X, B)| ≤ |X|` for every finite left module `X`. -/
theorem card_hom_le [Finite B] : ∀ (n : ℕ) (X : Type u) [AddCommGroup X] [Module B X] [Finite X],
    Nat.card X = n → Nat.card (X →ₗ[B] B) ≤ Nat.card X := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro X _ _ _ hn
  have := finite_hom (B := B) (Y := X)
  by_cases hX : Subsingleton X
  · have : Subsingleton (X →ₗ[B] B) := ⟨fun f g => LinearMap.ext fun x => by
      rw [Subsingleton.elim x 0, map_zero, map_zero]⟩
    exact (Finite.card_le_one_iff_subsingleton.mpr this).trans Nat.card_pos
  rw [not_subsingleton_iff_nontrivial] at hX
  have := finite_submodule (B := B) (X := X)
  obtain ⟨S, hS0, hSmin⟩ := WellFounded.has_min wellFounded_lt {S : Submodule B X | S ≠ ⊥}
    ⟨⊤, top_ne_bot⟩
  have hmin : ∀ S' : Submodule B X, S' ≠ ⊥ → S' ≤ S → S' = S := fun S' hS' hle => by
    by_contra hne
    exact hSmin S' hS' (lt_of_le_of_ne hle hne)
  have hsplit := Submodule.card_eq_card_quotient_mul_card S
  obtain ⟨s, hsS, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS0
  have : Nontrivial S := ⟨⟨⟨s, hsS⟩, 0, fun h => hs0 (congrArg Subtype.val h)⟩⟩
  have hS1 : 1 < Nat.card S := Finite.one_lt_card_iff_nontrivial.mpr this
  have hQpos : 0 < Nat.card (X ⧸ S) := Nat.card_pos
  have hlt : Nat.card (X ⧸ S) < n := by
    rw [← hn, hsplit]
    exact lt_mul_left hQpos hS1
  have hQ := ih _ hlt (X ⧸ S) rfl
  have hSb := card_hom_simple_le hcard S hS0 hmin
  calc Nat.card (X →ₗ[B] B) ≤ Nat.card (X ⧸ S →ₗ[B] B) * Nat.card (S →ₗ[B] B) :=
        card_hom_le_mul S
    _ ≤ Nat.card (X ⧸ S) * Nat.card S := Nat.mul_le_mul hQ hSb
    _ = Nat.card X := by rw [hsplit, mul_comm]

include hcard in
/-- **Baer by counting**: a finite ring with `|r(𝔪)| ≤ |B/𝔪|` for every maximal left ideal `𝔪`
is left self-injective. -/
theorem baer [Finite B] : Module.Baer B B := by
  intro L g
  have hcardB : Nat.card (B →ₗ[B] B) = Nat.card B :=
    Nat.card_congr
      { toFun := fun f => f 1
        invFun := fun c => LinearMap.toSpanSingleton B B c
        left_inv := fun f => LinearMap.ext_ring (by simp)
        right_inv := fun c => by simp }
  have := finite_hom (B := B) (Y := L)
  have := finite_hom (B := B) (Y := B)
  have hL := card_hom_le hcard _ L rfl
  have hQ := card_hom_le hcard _ (B ⧸ L) rfl
  have hker := card_ker_restrict_le (X := B) L
  have hsplit := Submodule.card_eq_card_quotient_mul_card L
  have hcard := AddSubgroup.card_mul_index (restrict L).ker
  rw [AddSubgroup.index_ker, hcardB] at hcard
  have hK : 0 < Nat.card (restrict L).ker := Nat.card_pos
  have hrange : Nat.card L ≤ Nat.card (restrict L).range := by
    refine Nat.le_of_mul_le_mul_left ?_ hK
    calc Nat.card (restrict L).ker * Nat.card L ≤ Nat.card (B ⧸ L) * Nat.card L :=
          Nat.mul_le_mul_right _ (hker.trans hQ)
      _ = Nat.card (restrict L).ker * Nat.card (restrict L).range := by
          rw [hcard, hsplit, mul_comm]
  have htop : (restrict L).range = ⊤ :=
    (AddSubgroup.card_eq_iff_eq_top _).mp (le_antisymm (Nat.card_le_card_of_injective _ Subtype.val_injective)
      (hL.trans hrange))
  obtain ⟨f, hf⟩ : g ∈ (restrict L).range := htop ▸ AddSubgroup.mem_top g
  exact ⟨f, fun x mem => by rw [← hf]; rfl⟩

end Basic

/-! ### Reduction to the basic case -/

section Reduction

/-- If every commutator lies in `J(B)`, every maximal left ideal is two-sided. -/
theorem quasiDuo_left_of_comm {B : Type u} [Ring B]
    (h : ∀ a b : B, a * b - b * a ∈ Ring.jacobson B) :
    ∀ I : Ideal B, I.IsMaximal → ∀ x ∈ I, ∀ r, x * r ∈ I := by
  intro I hI x hx r
  have hJ : Ring.jacobson B ≤ I := Ring.jacobson_le_of_isMaximal I
  have e : x * r = r * x + (x * r - r * x) := by abel
  rw [e]
  exact I.add_mem (I.mul_mem_left r hx) (hJ (h x r))

/-- If every commutator lies in `J(B)`, every maximal right ideal is two-sided. -/
theorem quasiDuo_right_of_comm {B : Type u} [Ring B]
    (h : ∀ a b : B, a * b - b * a ∈ Ring.jacobson B) :
    ∀ I : Ideal Bᵐᵒᵖ, I.IsMaximal → ∀ x ∈ I, ∀ r, x * r ∈ I :=
  quasiDuo_left_of_comm (B := Bᵐᵒᵖ) fun a b => by
    rw [TauCeti.Ring.mem_jacobson_mulOpposite_iff, unop_sub, unop_mul, unop_mul]
    exact h b.unop a.unop

variable {R : Type u} [Ring R]

/-- **A basic full corner.**  A finite ring has a full idempotent `e` such that every commutator
of `eRe` lies in `J(eRe)`: lift `(E₀₀)ᵢ` along `R ↠ R / J ≅ ∏ Mₙᵢ(Dᵢ)`. -/
theorem exists_basic_idempotent [Finite R] : ∃ (e : R) (he : IsIdempotentElem e),
    TwoSidedIdeal.span ({e} : Set R) = ⊤ ∧
      ∀ a b : he.Corner, a * b - b * a ∈ Ring.jacobson he.Corner := by
  classical
  set J := Ring.jacobson R with hJdef
  let π : R →+* R ⧸ J := Ideal.Quotient.mk J
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  have : Finite (R ⧸ J) := Finite.of_surjective _ hπ
  obtain ⟨n, D, d, _, hd, ⟨φ⟩⟩ := IsSemisimpleRing.exists_ringEquiv_pi_matrix_divisionRing (R ⧸ J)
  let idx : ∀ i, Fin (d i) := fun i => ⟨0, Nat.pos_of_ne_zero (hd i).out⟩
  have : Finite (Π i, Matrix (Fin (d i)) (Fin (d i)) (D i)) := Finite.of_equiv _ φ.toEquiv
  have hfinD : ∀ i, Finite (D i) := fun i =>
    Finite.of_injective (fun c : D i =>
      (Pi.single i (Matrix.single (idx i) (idx i) c) : Π i, Matrix (Fin (d i)) (Fin (d i)) (D i)))
      fun a b h => by
        have := congrFun (congrFun (congrFun h i) (idx i)) (idx i)
        simpa using this
  have hcommD : ∀ i (a b : D i), a * b = b * a := fun i a b => by
    let _ := littleWedderburn (D i)
    exact mul_comm a b
  let E : Π i, Matrix (Fin (d i)) (Fin (d i)) (D i) := fun i => Matrix.single (idx i) (idx i) 1
  have hE : ∀ y : Π i, Matrix (Fin (d i)) (Fin (d i)) (D i),
      E * y * E = fun i => Matrix.single (idx i) (idx i) (y i (idx i) (idx i)) := by
    intro y
    funext i
    simp [E, Pi.mul_apply, Matrix.single_mul_mul_single]
  have hEcomm : ∀ y z : Π i, Matrix (Fin (d i)) (Fin (d i)) (D i),
      (E * y * E) * (E * z * E) = (E * z * E) * (E * y * E) := by
    intro y z
    rw [hE, hE]
    funext i
    simp [Pi.mul_apply, Matrix.single_mul_single_same, hcommD]
  have hEidem : IsIdempotentElem E := by
    funext i
    simp [E, Pi.mul_apply, Matrix.single_mul_single_same]
  obtain ⟨x, hx⟩ := hπ (φ.symm E)
  obtain ⟨m, hm, he⟩ := FiniteLocalRing.exists_pow_isIdempotentElem x
  have hφe : φ (π (x ^ m)) = E := by
    rw [map_pow, hx, map_pow, RingEquiv.apply_symm_apply]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hm
    exact hEidem.pow_succ_eq _
  refine ⟨x ^ m, he, ?_, fun a b => ?_⟩
  · -- fullness: `Σ Eⱼ₀ ē E₀ⱼ = 1` modulo `J`
    let U : (i : Fin n) → Fin (d i) → Π i, Matrix (Fin (d i)) (Fin (d i)) (D i) :=
      fun i j => Pi.single i (Matrix.single j (idx i) 1)
    let V : (i : Fin n) → Fin (d i) → Π i, Matrix (Fin (d i)) (Fin (d i)) (D i) :=
      fun i j => Pi.single i (Matrix.single (idx i) j 1)
    have hUV : ∀ i j, U i j * E * V i j = Pi.single i (Matrix.single j j 1) := by
      intro i j
      funext k
      rcases eq_or_ne k i with rfl | hk
      · simp [U, V, E, Pi.mul_apply]
      · simp [U, V, Pi.mul_apply, hk]
    have hsum : ∑ i, ∑ j, U i j * E * V i j = 1 := by
      simp_rw [hUV]
      funext k
      rw [Finset.sum_apply, Finset.sum_eq_single k]
      · rw [Finset.sum_apply]
        simp only [Pi.single_eq_same]
        rw [Matrix.sum_single_one, Pi.one_apply]
      · intro i _ hik
        rw [Finset.sum_apply]
        simp [Ne.symm hik]
      · simp
    choose u hu using fun i j => hπ (φ.symm (U i j))
    choose v hv using fun i j => hπ (φ.symm (V i j))
    set s := ∑ i, ∑ j, u i j * x ^ m * v i j with hs
    have hπs : π s = 1 := by
      apply φ.injective
      rw [map_one, ← hsum, hs, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_mul, map_mul, map_mul, hu, hv, hφe, RingEquiv.apply_symm_apply,
        RingEquiv.apply_symm_apply]
    have hsJ : s - 1 ∈ J := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      change π (s - 1) = 0
      rw [map_sub, hπs, map_one, sub_self]
    have hunit : IsUnit s := by
      have := (mem_jacobson_iff_isUnit.mp hsJ) 1 1
      simpa using this
    have hsmem : s ∈ TwoSidedIdeal.span ({x ^ m} : Set R) := by
      refine sum_mem fun i _ => sum_mem fun j _ => ?_
      exact TwoSidedIdeal.mul_mem_right _ _ _ (TwoSidedIdeal.mul_mem_left _ _ _
        (TwoSidedIdeal.subset_span rfl))
    rw [← TwoSidedIdeal.one_mem_iff]
    obtain ⟨w, hw⟩ := hunit
    have : (1 : R) = ↑w⁻¹ * s := by rw [← hw, Units.inv_mul]
    rw [this]
    exact TwoSidedIdeal.mul_mem_left _ _ _ hsmem
  · -- commutators of the corner lie in `J`
    apply corner_mem_jacobson_of_mem_jacobson he
    have hcorner : ∀ q : he.Corner, q.val = x ^ m * q.val * x ^ m := fun q => by
      obtain ⟨h1, h2⟩ := (Subsemigroup.mem_corner_iff he).mp q.property
      rw [h1, h2]
    have hq : ∀ q : he.Corner, φ (π q.val) = E * φ (π q.val) * E := fun q => by
      conv_lhs => rw [hcorner q]
      rw [map_mul, map_mul, map_mul, map_mul, hφe]
    change a.val * b.val - b.val * a.val ∈ J
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change π (a.val * b.val - b.val * a.val) = 0
    apply φ.injective
    rw [map_zero, map_sub, map_sub, map_mul, map_mul, map_mul, map_mul, hq a, hq b, hEcomm,
      sub_self]

attribute [-instance] IsIdempotentElem.Corner.instAlgebra in
/-- **Finite ∧ left P-injective ⟹ quasi-Frobenius.** -/
theorem P_19_of_finite_of_P_95 [Finite R] (hP : P_95.left R) : P_19 R := by
  obtain ⟨e, he, hfull, hcomm⟩ := exists_basic_idempotent (R := R)
  have hPB : P_95.left he.Corner := MP_8_P_95 he hfull hP
  have : Finite he.Corner := inferInstanceAs (Finite (Subsemigroup.corner e))
  have hinjB : Module.Injective he.Corner he.Corner :=
    Module.Baer.injective (baer fun I hI => card_rAnn_le ((P_95_iff _).mp hPB)
      (quasiDuo_left_of_comm hcomm) (quasiDuo_right_of_comm hcomm) hI)
  have hinjR : P_80.left R :=
    MP_1_P_80 (IsMoritaEquivalent.symm ℤ (Corner.corner_isMoritaEquivalent he hfull)) hinjB
  exact ⟨(inferInstance : IsNoetherianRing R), hinjR⟩

end Reduction

end FinitePInjQF

variable {R : Type u} [Ring R]

/-- **T_100790** (matching `T_100790/LOG.yaml`, side codes `0:43 ∧ 2:95 ⟹ 0:19`):
*finite ∧ left principally injective ⟹ quasi-Frobenius.* -/
@[dart_ring_theorem]
theorem T_100790 : P_43 R ∧ P_95.left R → P_19 R := fun ⟨h43, h95⟩ =>
  haveI : Finite R := h43
  FinitePInjQF.P_19_of_finite_of_P_95 h95

/-- **T_100790, mirror** (`0:43 ∧ 3:95 ⟹ 0:19`). -/
theorem T_100790_right : P_43 R ∧ P_95.right R → P_19 R := fun ⟨h43, h95⟩ =>
  (SymmetricRingProperty.symmetric_iff' R P_19).mpr
    (T_100790 (R := Rᵐᵒᵖ) ⟨(SymmetricRingProperty.symmetric_iff' R P_43).mp h43, h95⟩)

end DartLean
