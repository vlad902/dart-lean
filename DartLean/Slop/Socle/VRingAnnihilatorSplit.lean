module

public import DartLean.Slop.RingProperties.P_75.Def
public import DartLean.Slop.RingProperties.P_89.Def
public import DartLean.Slop.Socle.VRing
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.Continuity.Init
public import Mathlib.Tactic.ContinuousFunctionalCalculus
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset
public import DartLean.Slop.Annihilators.Singular

@[expose] public section

universe u

namespace DartLean

/-! # Left V rings with DCC on left annihilators

Throughout `R` is a left V ring (`P_75.left`) with ACC on right annihilators (`P_89.right`, which
is DCC on left annihilators).  Write `l(X) = {a | ∀ x ∈ X, a * x = 0}`.

* `dcc_exists_min` — DCC on left annihilators in "minimal element" form.
* `exists_ne_zero_mul_eq_zero` — over a left V ring, if `Q` is a proper two-sided
  ideal and `F ⊆ Q` is finite then `l(F) ≠ 0`.  Take a maximal left ideal `𝔪 ⊇ Q`, so `Q` kills
  the injective simple module `S = R/𝔪`.  If `l(F) = 0` then `r ↦ (r a)_{a ∈ F}` embeds `R` in
  `R^F`; extending `r ↦ r • [1]` to `g : R^F → S` gives `[1] = g((a)_a) = Σ a • g(eₐ) = 0`.
* `one_mem_of_leftAnn_eq_bot` — with DCC on left annihilators: a two-sided ideal `Q` with
  `l(Q) = 0` is all of `R` (choose `F₀ ⊆ Q` finite with `l(F₀)` minimal; then `l(F₀) = l(Q) = 0`,
  contradicting `exists_ne_zero_mul_eq_zero`).
* `exists_central_idempotent` — **every two-sided ideal is `l(e) = R(1 - e)` for a central
  idempotent `e`.**  `R` is semiprime (`J(R) = 0`), so for a two-sided `P`, `P ∩ l(P) = 0` and
  `l(P + l(P)) = l(P) ∩ l(l(P)) = 0`; hence `P + l(P) = R`, `1 = p + e`, and `e` works.
  (So `R` is a finite product of simple rings; this file only needs the idempotent form.)
* `exists_faithful_countable_baer` — if moreover `R` is countable, `R` has a faithful countable
  Baer module (a finite product of simple modules): choose a countable Baer `S` whose annihilator
  (a left annihilator by the previous item) is minimal; if some `t ≠ 0` killed `S`, a simple
  `R/𝔪` with `t ∉ 𝔪` would give the smaller `ann(S × R/𝔪)`.

Prime case of the structure theorem: F. Hansen, Pacific J. Math. 58 (1975), Prop. 2.2 (mirrored).
-/

namespace VRingAnnihilatorSplit

open MulOpposite

variable {R : Type u} [Ring R]

/-- **DCC on left annihilators, minimal-element form.** -/
theorem dcc_exists_min (h89 : P_89.right R) (𝓢 : Set (Set R))
    (hS : ∀ A ∈ 𝓢, ∃ X : Set R, A = {a | ∀ x ∈ X, a * x = 0}) (hne : 𝓢.Nonempty) :
    ∃ A ∈ 𝓢, ∀ B ∈ 𝓢, B ⊆ A → A ⊆ B := by
  by_contra hcon
  push Not at hcon
  choose nxt hnxt hsub hnsub using hcon
  obtain ⟨A₀, hA₀⟩ := hne
  let s : ℕ → 𝓢 := fun n => Nat.rec ⟨A₀, hA₀⟩ (fun _ A => ⟨nxt A.val A.property, hnxt A.val A.property⟩) n
  have hs : ∀ n, (s (n + 1)).val = nxt (s n).val (s n).property := fun n => rfl
  -- right annihilators of the chain, as left annihilators of `Rᵐᵒᵖ`
  let g : ℕ → Set Rᵐᵒᵖ := fun n => {a | ∀ x ∈ op '' (s n).val, a * x = 0}
  have hg : ∀ n (a : Rᵐᵒᵖ), a ∈ g n ↔ ∀ y ∈ (s n).val, y * a.unop = 0 := by
    intro n a
    simp only [g, Set.mem_ofPred_eq, Set.forall_mem_image]
    refine forall₂_congr fun y _ => ?_
    constructor
    · intro h; simpa using congrArg unop h
    · intro h; apply unop_injective; simpa using h
  obtain ⟨n, hn⟩ := h89 g (fun n => ⟨_, rfl⟩) fun n a ha => by
    rw [hg] at ha
    exact (hg (n + 1) a).mpr fun y hy => ha y (by rw [hs] at hy; exact hsub _ _ hy)
  apply hnsub (s n).val (s n).property
  rw [← hs]
  obtain ⟨X, hX⟩ := hS _ (s (n + 1)).property
  intro b hb
  rw [hX]
  intro x hx
  -- `x ∈ r(s (n+1))`, hence `x ∈ r(s n)`
  have hx' : op x ∈ g (n + 1) := by
    exact (hg (n + 1) (op x)).mpr fun y hy => by rw [hX] at hy; exact hy x hx
  exact (hg n _).mp (hn hx') b hb

/-- Over a left V ring, a finite subset of a proper two-sided ideal has a nonzero
left annihilator. -/
theorem exists_ne_zero_mul_eq_zero (hV : P_75.left R) {Q : Ideal R}
    (hQr : ∀ a ∈ Q, ∀ r : R, a * r ∈ Q) (hQ : (1 : R) ∉ Q) (F : Finset R)
    (hF : ∀ a ∈ F, a ∈ Q) : ∃ x : R, x ≠ 0 ∧ ∀ a ∈ F, x * a = 0 := by
  classical
  by_contra hcon'
  have hcon : ∀ x : R, (∀ a ∈ F, x * a = 0) → x = 0 := fun x hx => by
    by_contra h; exact hcon' ⟨x, h, hx⟩
  have hV' : ∀ (M : Type u) [AddCommGroup M] [Module R M],
      sInf {N : Submodule R M | IsCoatom N} = ⊥ := hV
  obtain ⟨𝔪, h𝔪, hQ𝔪⟩ := Ideal.exists_le_maximal Q (by
    rintro rfl; exact hQ Submodule.mem_top)
  have : IsSimpleModule R (R ⧸ 𝔪) := isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp h𝔪)
  have hB : Module.Baer R (R ⧸ 𝔪) := P75.baer_of_simple hV'
  let i : R →ₗ[R] (F → R) := LinearMap.pi fun a => LinearMap.toSpanSingleton R R a.val
  have hi : Function.Injective i := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro r hr
    refine hcon r fun a ha => ?_
    have := congrFun (LinearMap.mem_ker.mp hr) ⟨a, ha⟩
    simpa [i] using this
  obtain ⟨G, hG⟩ := hB.extension_property i hi 𝔪.mkQ
  have hkill : ∀ a ∈ F, ∀ t : R ⧸ 𝔪, a • t = 0 := by
    intro a ha t
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective 𝔪 t
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, smul_eq_mul]
    exact hQ𝔪 (hQr a (hF a ha) y)
  have h1 : 𝔪.mkQ 1 = 0 := by
    rw [← hG, LinearMap.comp_apply]
    have : i 1 = ∑ a : F, a.val • Pi.single a (1 : R) := by
      ext b
      simp [i, Finset.sum_apply, Pi.single_apply]
    rw [this, map_sum]
    exact Finset.sum_eq_zero fun a _ => by rw [map_smul]; exact hkill a.val a.property _
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h1
  exact (Ideal.IsMaximal.ne_top h𝔪) ((Ideal.eq_top_iff_one _).mpr h1)

/-- With DCC on left annihilators: a two-sided ideal with zero left annihilator contains `1`. -/
theorem one_mem_of_leftAnn_eq_bot (hV : P_75.left R) (h89 : P_89.right R) {Q : Ideal R}
    (hQr : ∀ a ∈ Q, ∀ r : R, a * r ∈ Q) (hQ0 : ∀ x : R, (∀ q ∈ Q, x * q = 0) → x = 0) :
    (1 : R) ∈ Q := by
  classical
  by_contra h1
  let 𝓢 : Set (Set R) :=
    {A | ∃ F : Finset R, (∀ a ∈ F, a ∈ Q) ∧ A = {x | ∀ a ∈ (F : Set R), x * a = 0}}
  obtain ⟨A, ⟨F, hFQ, rfl⟩, hmin⟩ := dcc_exists_min h89 𝓢
    (fun A ⟨F, _, hA⟩ => ⟨_, hA⟩) ⟨_, ∅, by simp, rfl⟩
  obtain ⟨x, hx0, hx⟩ := exists_ne_zero_mul_eq_zero hV hQr h1 F hFQ
  refine hx0 (hQ0 x fun q hq => ?_)
  have hle := hmin _ ⟨insert q F, fun a ha => ?_, rfl⟩ fun y hy a ha =>
    hy a (Finset.mem_insert_of_mem ha)
  · exact hle (fun a ha => hx a ha) q (by simp)
  · rcases Finset.mem_insert.mp ha with rfl | ha
    · exact hq
    · exact hFQ a ha

/-- A left V ring is semiprime. -/
theorem semiprime (hV : P_75.left R) (a : R) (ha : ∀ r : R, a * r * a = 0) : a = 0 :=
  Goldie.semiprime_of_jacobson_eq_bot (hV R) a ha

/-- **Every two-sided ideal is `l(e)` for a central idempotent `e`.** -/
theorem exists_central_idempotent (hV : P_75.left R) (h89 : P_89.right R) {P : Ideal R}
    (hPr : ∀ a ∈ P, ∀ r : R, a * r ∈ P) :
    ∃ e : R, IsIdempotentElem e ∧ (∀ y : R, e * y = y * e) ∧ ∀ x : R, x ∈ P ↔ x * e = 0 := by
  let L : Ideal R := leftAnnihilator (P : Set R)
  have hLr : ∀ a ∈ L, ∀ r : R, a * r ∈ L := by
    intro a ha r
    rw [mem_leftAnnihilator] at ha ⊢
    intro p hp
    rw [mul_assoc]; exact ha _ (P.smul_mem r hp)
  have hsemi := semiprime hV
  -- `P ∩ l(P) = 0`
  have hdisj : ∀ y ∈ P, y ∈ L → y = 0 := by
    intro y hyP hyL
    refine hsemi y fun r => ?_
    rw [mul_assoc]
    exact (mem_leftAnnihilator.mp hyL) _ (P.smul_mem r hyP)
  have h1 : (1 : R) ∈ P ⊔ L := by
    refine one_mem_of_leftAnn_eq_bot hV h89 (Q := P ⊔ L) ?_ ?_
    · intro a ha r
      obtain ⟨p, hp, l, hl, rfl⟩ := Submodule.mem_sup.mp ha
      rw [add_mul]
      exact Submodule.add_mem_sup (hPr p hp r) (hLr l hl r)
    · intro x hx
      have hxL : x ∈ L := mem_leftAnnihilator.mpr fun p hp =>
        hx p (Submodule.mem_sup_left hp)
      refine hsemi x fun r => ?_
      rw [mul_assoc]
      exact hx _ (Submodule.mem_sup_right (L.smul_mem r hxL))
  obtain ⟨p, hp, e, he, hpe⟩ := Submodule.mem_sup.mp h1
  have heP : ∀ q ∈ P, e * q = 0 := mem_leftAnnihilator.mp he
  have hmem : ∀ x : R, x ∈ P ↔ x * e = 0 := by
    intro x
    constructor
    · intro hx
      exact hdisj _ (hPr x hx e) (L.smul_mem x he)
    · intro hx
      have : x = x * p := by
        calc x = x * (p + e) := by rw [hpe, mul_one]
          _ = x * p := by rw [mul_add, hx, add_zero]
      rw [this]
      exact P.smul_mem x hp
  refine ⟨e, ?_, ?_, hmem⟩
  · change e * e = e
    calc e * e = e * (p + e) := by rw [mul_add, heP p hp, zero_add]
      _ = e := by rw [hpe, mul_one]
  · intro y
    have h1' : e * y = e * y * e := by
      calc e * y = e * y * (p + e) := by rw [hpe, mul_one]
        _ = e * y * e := by rw [mul_add, mul_assoc e y p, heP (y * p) (P.smul_mem y hp), zero_add]
    have h2' : y * e = e * y * e := by
      calc y * e = (p + e) * y * e := by rw [hpe, one_mul]
        _ = e * y * e := by
          rw [add_mul, add_mul, (hmem _).mp (hPr p hp y), zero_add]
    rw [h1', h2']

/-- A finite product of Baer modules is Baer. -/
theorem baer_prod {S T : Type*} [AddCommGroup S] [Module R S] [AddCommGroup T] [Module R T]
    (hS : Module.Baer R S) (hT : Module.Baer R T) : Module.Baer R (S × T) := by
  intro I g
  obtain ⟨G₁, hG₁⟩ := hS I ((LinearMap.fst R S T).comp g)
  obtain ⟨G₂, hG₂⟩ := hT I ((LinearMap.snd R S T).comp g)
  exact ⟨G₁.prod G₂, fun x hx => Prod.ext (hG₁ x hx) (hG₂ x hx)⟩

/-- **A countable left V ring with DCC on left annihilators has a faithful countable Baer
module.** -/
theorem exists_faithful_countable_baer [Countable R] (hV : P_75.left R) (h89 : P_89.right R) :
    ∃ (S : Type u) (_ : AddCommGroup S) (_ : Module R S), Countable S ∧ Module.Baer R S ∧
      ∀ t : R, (∀ s : S, t • s = 0) → t = 0 := by
  have hV' : ∀ (M : Type u) [AddCommGroup M] [Module R M],
      sInf {N : Submodule R M | IsCoatom N} = ⊥ := hV
  let 𝓢 : Set (Set R) := {A | ∃ (S : Type u) (_ : AddCommGroup S) (_ : Module R S),
    Countable S ∧ Module.Baer R S ∧ A = {t | ∀ s : S, t • s = 0}}
  have hann : ∀ A ∈ 𝓢, ∃ X : Set R, A = {a | ∀ x ∈ X, a * x = 0} := by
    rintro A ⟨S, _, _, -, -, rfl⟩
    let P : Ideal R :=
      { carrier := {t | ∀ s : S, t • s = 0}
        add_mem' := fun ha hb s => by rw [add_smul, ha s, hb s, add_zero]
        zero_mem' := fun s => zero_smul R s
        smul_mem' := fun c x hx s => by rw [smul_eq_mul, mul_smul, hx s, smul_zero] }
    obtain ⟨e, -, -, he⟩ := exists_central_idempotent hV h89 (P := P)
      fun a ha r s => by rw [mul_smul]; exact ha _
    refine ⟨{e}, Set.ext fun x => ?_⟩
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, forall_eq]
    exact he x
  have hne : 𝓢.Nonempty := ⟨_, PUnit.{u + 1}, inferInstance, inferInstance, inferInstance,
    fun I g => ⟨0, fun _ _ => Subsingleton.elim _ _⟩, rfl⟩
  obtain ⟨A, ⟨S, _, _, hSc, hSB, rfl⟩, hmin⟩ := dcc_exists_min h89 𝓢 hann hne
  refine ⟨S, inferInstance, inferInstance, hSc, hSB, fun t ht => ?_⟩
  by_contra ht0
  obtain ⟨𝔪, h𝔪, -, ht𝔪⟩ := exists_isMaximal_notMem_of_vRing hV' ⊥ (a := t)
    (by simpa using ht0)
  have : IsSimpleModule R (R ⧸ 𝔪) := isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp h𝔪)
  have hB : Module.Baer R (R ⧸ 𝔪) := P75.baer_of_simple hV'
  have : Countable (R ⧸ 𝔪) := (Submodule.mkQ_surjective 𝔪).countable
  have hle := hmin {t | ∀ s : S × (R ⧸ 𝔪), t • s = 0}
    ⟨S × (R ⧸ 𝔪), inferInstance, inferInstance, inferInstance, baer_prod hSB hB, rfl⟩
    fun r hr s => by simpa using congrArg Prod.fst (hr (s, 0))
  have := congrArg Prod.snd (hle ht (0, Submodule.Quotient.mk 1))
  simp only [Prod.smul_snd, Prod.snd_zero] at this
  rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero] at this
  exact ht𝔪 this

end VRingAnnihilatorSplit

end DartLean
